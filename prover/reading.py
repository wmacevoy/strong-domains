#!/usr/bin/env python3
"""
reading.py -- what must be proved for a class's reading to be checked (docs/QUEUE.md item 63), from
Clang alone: gen/Reading/COwed.lean (module Reading.COwed: no class's own module is in Reading.). TRUSTED: it, Cxx.lean and the kernel are what "reading checked"
rests on. It imports nothing of the reader's (reader.py, cxx.py, the tree): the reader is what it checks.

    python3 reading.py FILE --class NAME [--as C] [-o gen]

FILE is the text the prover read the class from (model/C.hpp; gen/C.subject.hpp; gen/C.read.hpp). For
each constructor and method of the class it writes the method's tokens as Clang gives them, from its
result's words to its body's closing brace: a name that Clang binds to a field, a parameter or a local
followed by `@` and the offset of that declaration in FILE; a declaration's own name followed by `@`,
its offset, `:` and its type (Cxx.Ty.tag; of a method, its result's). Then `Reading.C.Owed`: for each,
some tree (a `Cxx.Method`) prints as those tokens (Cxx.Method.tokens) and means, by Cxx.lean, what the
model does (`C.m`): the fields and what it gives back alike, from every state of the fields' types.
A proof of it (gen/Reading/CProof.lean, written by cxxtree.py: untrusted) is checked by the kernel and
audited as any proof is.

It refuses (exit 3, saying why; the class's reading stays trusted) a class with anything it does not
state: a member other than a field, a constructor or a method; a field or parameter of a type outside
Cxx.Ty, or a `bool` one (family 1); more than one constructor, or one that takes something; no
`invariant()`; a method not defined in the class, or two of one name.
"""
import argparse
import os
import sys

import clang.cindex as ci

from clang_edge import configure_libclang, probe

K = ci.CursorKind
DECLS = (K.VAR_DECL, K.PARM_DECL, K.FIELD_DECL)
LEAN = {"u8": ("BitVec 8", "u8"), "u16": ("BitVec 16", "u16"), "u32": ("BitVec 32", "u32"),
        "u64": ("BitVec 64", "u64"), "i32": ("BitVec 32", "i32")}


class No(Exception):
    pass


def tag(t):
    """Cxx.Ty.tag of a Clang type, by its canonical kind and size; or what it is, which is no tag."""
    t = t.get_canonical()
    kinds = {ci.TypeKind.BOOL: "bool", ci.TypeKind.UCHAR: "u", ci.TypeKind.USHORT: "u", ci.TypeKind.UINT: "u",
             ci.TypeKind.ULONG: "u", ci.TypeKind.ULONGLONG: "u", ci.TypeKind.INT: "i", ci.TypeKind.VOID: "void"}
    k = kinds.get(t.kind)
    if k in ("u", "i"):
        k = "%s%d" % (k, t.get_size() * 8)
    return k if k in ("bool", "void", "u8", "u16", "u32", "u64", "i32") else "?" + t.spelling.replace(" ", "_")


def tokens(tu, cursor, path):
    """The cursor's tokens, each name annotated as the module's docstring says."""
    out = []
    for tok in tu.get_tokens(extent=cursor.extent):
        if tok.kind == ci.TokenKind.COMMENT:
            continue
        word = tok.spelling
        if '"' in word or "\\" in word:
            raise No("a token with a quotation mark or a backslash: %s" % word)
        out.append(word)
        if tok.kind != ci.TokenKind.IDENTIFIER:
            continue
        at = tok.cursor
        if at.kind in DECLS + (K.CXX_METHOD, K.CONSTRUCTOR) and at.location.offset == tok.location.offset \
                and at.location.file and os.path.abspath(at.location.file.name) == path:
            t = at.result_type if at.kind in (K.CXX_METHOD, K.CONSTRUCTOR) else at.type
            out.append("@%d:%s" % (at.location.offset, tag(t)))
            continue
        to = at.referenced
        if to is not None and to.kind in DECLS:
            f = os.path.abspath(to.location.file.name) if to.location.file else "?"
            out.append("@%d" % to.location.offset if f == path else "@%s:%d" % (f, to.location.offset))
    return out


def lean_string(w):
    """A word as a Lean string literal. A token has no `"` or `\\` (tokens refuses one); the path of another
    file a name is declared in may have (the Fable review of ba540b1, plausible 12: a directory named with a
    `"` ended the string, and the rest of the path was read as Lean)."""
    return '"%s"' % w.replace("\\", "\\\\").replace('"', '\\"')


def lean_list(ws):
    return "[%s]" % ", ".join(lean_string(w) for w in ws)


def statement(path, name, as_name, flags):
    """The text of gen/Reading/COwed.lean, or No."""
    configure_libclang()
    index = ci.Index.create()
    tu = index.parse(path, args=flags, options=ci.TranslationUnit.PARSE_DETAILED_PROCESSING_RECORD)
    if [d for d in tu.diagnostics if d.severity >= ci.Diagnostic.Error]:
        raise No("%s does not compile as read here" % path)
    classes = [c for c in tu.cursor.walk_preorder() if c.kind in (K.CLASS_DECL, K.STRUCT_DECL) and c.is_definition()
               and c.spelling == name and c.location.file and os.path.abspath(c.location.file.name) == path]
    if len(classes) != 1:
        raise No("%d definitions of a class %s in %s" % (len(classes), name, path))
    # The tokens are as written, not as the preprocessor makes them: a macro or a directive in the
    # class would let a tree match words that do not mean what they say (the review of 2026-12-16).
    k = classes[0]
    within = lambda c: c.location.file and os.path.abspath(c.location.file.name) == path \
        and k.extent.start.offset <= c.location.offset < k.extent.end.offset
    if any(c.kind == K.MACRO_INSTANTIATION and within(c) for c in tu.cursor.get_children()):
        raise No("a macro used in the class")
    if any(t.spelling in ("#", "%:") for t in tu.get_tokens(extent=k.extent)):    # (`%:` its digraph)
        raise No("a preprocessor directive in the class")
    fields, ctors, methods = [], [], []
    for m in classes[0].get_children():
        if m.kind == K.CXX_ACCESS_SPEC_DECL:
            continue
        if m.kind == K.FIELD_DECL:
            if m.is_bitfield():
                raise No("the field %s is a bit-field" % m.spelling)
            t = tag(m.type)
            if t not in LEAN:
                raise No("the field %s is of a type outside family 1 (%s)" % (m.spelling, t))
            fields.append((m.location.offset, t, m.spelling))
        elif m.kind == K.CONSTRUCTOR and m.is_definition():
            ctors.append(m)
        elif m.kind == K.CXX_METHOD and m.is_definition() and not m.is_static_method():
            methods.append(m)
        else:
            raise No("a member that is not a field, a constructor or a method defined in the class: %s %s" % (m.kind.name, m.spelling))
    if len(ctors) != 1 or list(ctors[0].get_arguments()):
        raise No("not one constructor of no parameters")
    names = [m.spelling for m in methods]
    if len(set(names)) != len(names) or "invariant" not in names:
        raise No("two methods of one name, or no invariant()")
    n = as_name or name
    R = "_root_." + n       # (inside namespace Reading.n, `n.x` could name Reading.n.x)
    me = lambda v: "[%s]" % ", ".join("Cxx.Val.%s %s.«%s»" % (LEAN[t][1], v, f) for _, t, f in fields)
    L = ["import Cxx", "import %sModel" % n, "",
         # (a path may hold `-/`, which would end the comment: written apart)
         "/-! GENERATED by prover/reading.py from %s, by Clang alone. Do not edit." % os.path.relpath(path).replace("-/", "- /"),
         "WHAT MUST BE PROVEN for the reading of %s to be checked: for its constructor and each method, a" % n,
         "tree (Cxx.Method) that prints as its tokens, as Clang gives them, and that means, by Cxx.lean, what",
         "its model does. Trusted with Cxx.lean (docs/QUEUE.md item 63). -/", "",
         "namespace Reading.%s" % n, "",
         "/-- The fields, as Clang declares them: each its declaration (its offset) and type. -/",
         "def fields : List (Nat × Cxx.Ty) := [%s]" % ", ".join("(%d, .%s)" % (d, t) for d, t, _ in fields), "",
         "/-- An object of the model, as values of those fields. -/",
         "def vals (me : %s) : List Cxx.Val := %s" % (R, me("me")), ""]
    owed = []
    for m in ctors + methods:
        key = "new" if m.kind == K.CONSTRUCTOR else m.spelling
        L += ["def tokens_%s : List String :=" % key, "  " + lean_list(tokens(tu, m, path)), ""]
        tree = "∃ m : Cxx.Method, m.tokens = tokens_%s ∧ " % key
        if key == "new":
            owed.append((key, tree + "Cxx.construct fields m = %s.new.map vals" % R))
            continue
        if key == "invariant":
            if list(m.get_arguments()) or tag(m.result_type) != "bool":
                raise No("invariant() takes something, or gives other than a bool")
            owed.append((key, tree + "∀ me : %s, Cxx.call fields m (vals me) [] = some (vals me, some (Cxx.Val.bool (decide (%s.Inv me))))" % (R, R)))
            continue
        ps = []
        for i, p in enumerate(m.get_arguments()):
            t = tag(p.type)
            if t not in LEAN:
                raise No("%s's parameter %s is of a type outside family 1 (%s)" % (m.spelling, p.spelling, t))
            ps.append(("p%d" % i, t))
        rt = tag(m.result_type)
        if rt != "void" and rt not in LEAN:
            raise No("%s gives a type outside family 1 (%s)" % (m.spelling, rt))
        gives = "none" if rt == "void" else "some (Cxx.Val.%s r.2)" % LEAN[rt][1]
        owed.append((key, tree + "∀ (me : %s)%s, Cxx.call fields m (vals me) [%s] = (%s.«%s» me%s).map (fun r => (vals r.1, %s))" % (
            R, "".join(" (%s : %s)" % (x, LEAN[t][0]) for x, t in ps), ", ".join("Cxx.Val.%s %s" % (LEAN[t][1], x) for x, t in ps),
            R, m.spelling, "".join(" " + x for x, _ in ps), gives)))
    L += ["/-- What is owed: each, a tree of its words that means what the model does. -/",
          "structure Owed : Prop where"] + ["  «%s» : %s" % (k, s) for k, s in owed] + ["", "end Reading.%s" % n, ""]
    return "\n".join(L)


def main():
    ap = argparse.ArgumentParser(description="what must be proved for a class's reading to be checked, from Clang alone")
    ap.add_argument("file")
    ap.add_argument("--class", dest="klass", required=True)
    ap.add_argument("--as", dest="as_name")
    ap.add_argument("-o", "--out", default="gen")
    a = ap.parse_args()
    path = os.path.abspath(a.file)
    builtin = probe([os.environ.get("CC", "cc"), "-print-resource-dir"], "-resource-dir") \
        or probe([os.environ.get("CC", "cc"), "-print-file-name=include"], "-isystem")
    flags = ["-x", "c++", "-std=c++20", "-Wno-pragma-once-outside-header", "-iquote" + os.path.dirname(path),
             "-I" + os.path.join(os.path.dirname(os.path.abspath(__file__)), "model")] + builtin
    try:
        text = statement(path, a.klass, a.as_name, flags)
    except No as e:
        print("reading: not stated: %s" % e)
        return 3
    out = os.path.join(a.out, "Reading", "%sOwed.lean" % (a.as_name or a.klass))
    os.makedirs(os.path.dirname(out), exist_ok=True)
    open(out, "w").write(text)
    print("reading: %s" % out)
    return 0


if __name__ == "__main__":
    sys.exit(main())
