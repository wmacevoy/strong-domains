#!/usr/bin/env python3
"""
cxxtree.py -- a class's tree (gen/C.tree) as Cxx.lean's trees, and the proof that they are its
reading: gen/Reading/CProof.lean, a proof of `Reading.C.Owed` (reading.py). UNTRUSTED, as draft.py
is: what it writes is checked by the kernel and audited, and a wrong tree is refused there (it prints
as other words than Clang's, or means other than the model does). It finds; it decides nothing.

    python3 cxxtree.py gen/C.tree FILE [-o gen]

FILE is the text the class was read from, as reading.py is given it: the words a tree gives no meaning
to (a result's or a parameter's type, `const`, `noexcept`) are copied from its tokens (reading.tokens).
Every name, declaration, type, operator and statement is the tree's.

It says what it does not reach (exit 3), by the meaning table's rows (docs/PROPOSAL_meaning-table.md):
family 1 is A1, A3, A4, A5 (implicit), A8, A9, A15-A23 (unsigned), A24-A27, C1, C4, C6, C7, D1, D2, D5.
"""
import argparse
import os
import sys

import clang.cindex as ci

import cxx
import reading
import treefile

BIN = {"+": "add", "-": "sub", "*": "mul", "&": "band", "|": "bor", "^": "bxor", "/": "div", "%": "rem",
       "<<": "shl", ">>": "shr", "<": "lt", ">": "gt", "<=": "le", ">=": "ge", "==": "eq", "!=": "ne",
       "&&": "land", "||": "lor"}


# The model's primitives (Prooc.lean) that a method of family 1 may be written with, unfolded beside it.
PRIMS = "Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub"


# The meaning table's rows of a node of the tree outside family 1, as a report names what a class lacks.
ROWS = {"SignedBin": "A17", "Elem": "A13", "Count": "A31", "Size": "A11, A14", "Byte": "A12, A14", "Bswap": "A28",
        "Call": "B1", "Getter": "B1", "OtherCall": "B2", "OutCall": "B4", "TermOp": "B5", "Virtual": "B6",
        "MakeShared": "B7", "TextSize": "B8", "TextAt": "B8", "Made": "B10", "Every": "D7", "Sorted": "D6",
        "Compound": "C3", "Step": "C2", "ViewDecl": "C35", "ObjDecl": "C21", "LocalDo": "C21", "FnDo": "C21", "FieldDo": "C20",
        "WhileLoop": "C9", "ForLoop": "C10", "Break": "C11", "Continue": "C12", "Throw": "C13", "End": "C14, C15",
        "Skip": "C36", "CallStmt": "C17", "Memset": "C22, C23", "Memcpy": "C24, C25", "OutDo": "C29", "Fill": "C23",
        "Sub": "C34", "WinSet": "C27", "WinSwap": "C27", "WinPut": "C27", "Gives": "C34", "TextPush": "C33",
        "TextClear": "C33", "TextFrom": "C33", "Seq": "C31"}


class No(Exception):
    pass


def offset(decl):
    """The offset of a declaration "FILE:OFFSET"."""
    if not decl or ":" not in decl:
        raise No("a name with no declaration")
    return int(decl.rsplit(":", 1)[1])


def ty(t):
    """Cxx.Ty of a type of the tree."""
    if getattr(t, "is_bool", False):
        return "bool"
    if type(t).__name__ != "Int" or (t.signed and t.width != 32) or t.width not in (8, 16, 32, 64):
        raise No("a type outside family 1: %s" % type(t).__name__)
    return "i32" if t.signed else "u%d" % t.width


def parens(node, text):
    for _ in range(getattr(node, "parens", 0)):
        text = "(.paren %s)" % text
    return text


def expr(e):
    return parens(e, expr_(e))


def expr_(e):
    if isinstance(e, cxx.Lit):
        if e.written is None or not e.written.isdigit() or (len(e.written) > 1 and e.written[0] == "0"):
            raise No("A2, A6, A10: a number that is not a decimal literal")
        return "(.lit %d)" % int(e.written)
    if isinstance(e, cxx.Truth):
        return "(.truth %s)" % ("true" if e.value else "false")
    if isinstance(e, cxx.Name):
        if e.what not in ("local", "param", "field"):
            raise No("A8, A9, B2: a name of a value of another class or a template")
        return '(.name "%s" %d)' % (e.x, offset(e.decl))
    if isinstance(e, cxx.Conv):
        if e.cast:
            raise No("A5: a cast")
        return expr(e.e)           # a conversion C++ makes unasked: Cxx.lean makes it, from the types
    if isinstance(e, (cxx.NonZero,)):
        return expr(e.e)           # a number as a condition: Cxx.lean converts it (A26)
    if isinstance(e, cxx.Value):
        return expr(e.c)           # a condition as a number (A27)
    if isinstance(e, cxx.Paren):
        return "(.paren %s)" % expr(e.e)
    if isinstance(e, cxx.LNot):
        return "(.un .lnot %s)" % expr(e.c)
    if isinstance(e, cxx.Compl):
        return "(.un .compl %s)" % expr(e.e)
    if isinstance(e, (cxx.Bin, cxx.Cmp, cxx.Div, cxx.Shift, cxx.Logic)) and e.op in BIN:
        return "(.bin .%s %s %s)" % (BIN[e.op], expr(e.a), expr(e.b))
    raise No("%s: %s" % (ROWS.get(type(e).__name__, "A, B"), type(e).__name__))


def block(stmts):
    parts = [stmt(s) for s in stmts]
    inner = "Cxx.Stmt.skip"
    for i, text in reversed(list(enumerate(parts))):
        inner = text if i == len(parts) - 1 else "(.seq %s %s)" % (text, inner)
    return inner


def stmt(s):
    if isinstance(s, cxx.Block):
        return "(.block %s)" % block(s.stmts)
    if isinstance(s, cxx.Set) and isinstance(s.target, cxx.Name) and s.target.what in ("local", "param", "field"):
        return '(.set "%s" %d %s)' % (s.target.x, offset(s.target.decl), expr(s.value))
    if isinstance(s, cxx.Set):
        raise No("C1, A13: an assignment to an element, or to what is not a field, a parameter or a local")
    if isinstance(s, cxx.Decl):
        return '(.decl [%s] "%s" %d .%s %s)' % (", ".join('"%s"' % w for w in s.word.split()), s.x,
                                                 offset(s.decls.get("x")), ty(s.type), expr(s.value))
    if isinstance(s, cxx.Ite):
        return "(.ite %s %s %s %s)" % (expr(s.c), stmt(s.then), "true" if s.other is not None else "false",
                                       stmt(s.other) if s.other is not None else "Cxx.Stmt.skip")
    if isinstance(s, cxx.Ret):
        return "(.ret %s)" % ("(some %s)" % expr(s.value) if s.value is not None else "none")
    raise No("%s: %s" % (ROWS.get(type(s).__name__, "C"), type(s).__name__))


def head(ws):
    """Of a method's tokens from Clang: the words before its name, its name, each parameter's type's
    words, and the words between its parameters and its body."""
    at = next(i for i, w in enumerate(ws) if w.startswith("@") and ":" in w) - 1
    close = ws.index(")", at)
    groups, cur = [], []
    for w in ws[at + 3:close]:
        if w == ",":
            groups.append(cur)
            cur = []
        else:
            cur.append(w)
    if cur:
        groups.append(cur)
    return ws[:at], ws[at], [g[:-2] for g in groups], ws[close + 1:ws.index("{", close)]


def method(lean_name, words, decl, rt, params, body):
    result, name, types, quals = words
    if len(types) != len(params):
        raise No("%s: %d parameters in the tree, %d in the text" % (name, len(params), len(types)))
    ps = ", ".join('{ type := [%s], word := "%s", d := %d, t := .%s }' % (", ".join('"%s"' % w for w in tw), x, d, t)
                   for tw, (x, d, t) in zip(types, params))
    return ["def tree_%s : Cxx.Method where" % lean_name,
            "  result := [%s]" % ", ".join('"%s"' % w for w in result),
            '  name := "%s"' % name, "  d := %d" % decl, "  rt := %s" % ("none" if rt is None else "some .%s" % rt),
            "  params := [%s]" % ps, "  quals := [%s]" % ", ".join('"%s"' % w for w in quals),
            "  body := %s" % body, ""]


def proof(k, path):
    n = k.name
    lacks = []          # (what it lacks, each once, in the order met: every one, so the report says them all)
    def lack(why):
        if why not in lacks:
            lacks.append(why)
    if k.is_function:
        lack("D: a function, not a class")
    if k.generic:
        lack("D14: a class template")
    if len(k.ctors) != 1 or any(c.params for c in k.ctors) or k.inits:
        lack("D2, D3: a constructor that takes something, or not one, or an initializer list")
    if k.inv is None:
        lack("D5: no invariant")
    for f in k.fields:
        try:
            if f.count is not None or ty(f.type) == "bool":
                lack("D1: a field that is an array or a bool (family 1 has numbers alone)")
        except No as e:
            lack("D1, D15-D18: %s" % e)
    for m in k.ctors + k.methods + k.factories:       # (each body tried before Clang is asked anything: most classes stop here)
        if m.pre or m.tested or m.lengths or m.fuel or m.rec or m.world or m.lent or m.post:
            lack("D8, D9, D15, C9, C37: a method that expects something, takes a view, loops, calls itself or the world")
        try:
            stmt(m.body)
        except No as e:
            lack(str(e))
    if k.inv is not None:
        try:
            expr(k.inv)
        except No as e:
            lack(str(e))
    if lacks:
        raise No("; ".join(lacks))
    reading.configure_libclang()
    try:
        tu = ci.Index.create().parse(path, args=["-x", "c++", "-std=c++20", "-Wno-pragma-once-outside-header",
                                                 "-iquote" + os.path.dirname(path),
                                                 "-I" + os.path.join(os.path.dirname(os.path.abspath(__file__)), "model")])
    except ci.TranslationUnitLoadError:
        raise No("%s is not read by Clang here" % path)
    words = {}
    for c in tu.cursor.walk_preorder():
        if c.kind in (ci.CursorKind.CONSTRUCTOR, ci.CursorKind.CXX_METHOD) and c.is_definition() \
                and c.semantic_parent.spelling == k.qual.split("::")[-1]:
            words["new" if c.kind == ci.CursorKind.CONSTRUCTOR else c.spelling] = (reading.tokens(tu, c, path), c.location.offset)
    L = ["import Reading.%sOwed" % n, "",
         "/-! GENERATED by prover/cxxtree.py from gen/%s.tree. Do not edit. Trusted for nothing: each method" % n,
         "of %s as a tree (`tree_M`), that it prints as its tokens (`M_text`) and means what the model does" % n,
         "(`M_agrees`), checked by the kernel and audited. -/", "",
         "set_option linter.unusedSimpArgs false", "set_option maxRecDepth 4096", "",
         "namespace Reading.%s.Proof" % n, "open Reading.%s" % n, ""]
    parts = []
    each = [("new", k.ctors[0])] + [(m.name, m) for m in k.methods] + [("invariant", None)]
    for name, m in each:
        if name not in words:
            raise No("%s: Clang has no definition of it in the class" % name)
        ws, at = words[name]
        if m is not None and (m.pre or m.tested or m.lengths or m.fuel or m.rec or m.world or m.lent or m.post):
            raise No("%s expects something, takes a view, loops, calls itself or the world (D8, D9, D15, C9)" % name)
        if name == "invariant":
            body = "(.block (.ret (some %s)))" % expr(k.inv)
            L += method(name, head(ws), at, "bool", [], body)
        else:
            params = [(x, offset(m.param_decls[x]), ty(t)) for x, t in m.params] if m.params else []
            L += method(name, head(ws), offset(m.decl), None if m.result is None else ty(m.result), params, stmt(m.body))
        L += ["theorem «%s_text» : tree_%s.tokens = tokens_%s := by rfl" % (name, name, name), ""]
        model = "_root_.%s.«%s»" % (n, name)
        unfold = "tree_%s, fields, vals, %s, %s" % (name, model, PRIMS)
        if name == "new":
            L += ["theorem «new_agrees» : Cxx.construct fields tree_new = _root_.%s.new.map vals := by" % n,
                  "  cxx_agree [%s, _root_.%s.raw]" % (unfold, n), ""]
        elif name == "invariant":
            L += ["theorem «invariant_agrees» : ∀ me : _root_.%s, Cxx.call fields tree_invariant (vals me) [] = "
                  "some (vals me, some (Cxx.Val.bool (decide (_root_.%s.Inv me)))) := by" % (n, n),
                  "  intro me; cases me", "  cxx_agree [tree_invariant, fields, vals, _root_.%s.Inv]" % n,
                  "  all_goals (first | rfl | bv_omega | (split <;> simp_all <;> bv_omega))", ""]
        else:
            ps = [("p%d" % i, ty(t)) for i, (_, t) in enumerate(m.params)]
            lt = {"u8": "BitVec 8", "u16": "BitVec 16", "u32": "BitVec 32", "u64": "BitVec 64", "i32": "BitVec 32"}
            gives = "none" if m.result is None else "some (Cxx.Val.%s r.2)" % ty(m.result)
            L += ["theorem «%s_agrees» : ∀ (me : _root_.%s)%s, Cxx.call fields tree_%s (vals me) [%s] = (%s me%s).map (fun r => (vals r.1, %s)) := by"
                  % (name, n, "".join(" (%s : %s)" % (x, lt[t]) for x, t in ps), name,
                     ", ".join("Cxx.Val.%s %s" % (t, x) for x, t in ps), model, "".join(" " + x for x, _ in ps), gives),
                  "  intro me%s; cases me" % "".join(" " + x for x, _ in ps),
                  "  cxx_agree [%s]" % unfold,
                  "  all_goals (first | rfl | (split <;> simp_all <;> bv_omega) | bv_omega)", ""]
        parts.append(name)
    L += ["/-- The reading of %s, checked. -/" % n,
          "theorem owed : Reading.%s.Owed :=" % n,
          "  { %s }" % ", ".join("«%s» := ⟨tree_%s, «%s_text», «%s_agrees»⟩" % (x, x, x, x) for x in parts), "",
          "end Reading.%s.Proof" % n, ""]
    return "\n".join(L)


def main():
    ap = argparse.ArgumentParser(description="a class's tree as Cxx.lean's, and the proof that it is its reading")
    ap.add_argument("tree")
    ap.add_argument("file")
    ap.add_argument("-o", "--out", default="gen")
    a = ap.parse_args()
    k = treefile.read(open(a.tree, encoding="utf-8").read())
    try:
        text = proof(k, os.path.abspath(a.file))
    except (No, reading.No) as e:
        print("cxxtree: %s: not reached: %s" % (k.name, e))
        return 3
    out = os.path.join(a.out, "Reading", "%sProof.lean" % k.name)
    os.makedirs(os.path.dirname(out), exist_ok=True)
    open(out, "w").write(text)
    print("cxxtree: %s" % out)
    return 0


if __name__ == "__main__":
    sys.exit(main())
