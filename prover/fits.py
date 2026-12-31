#!/usr/bin/env python3
"""
fits -- what a class owes to fit a vocabulary (REQ19/DOM-5, point 5), written for Lean.

    python3 fits.py NAME S V -o gen       writes gen/NAMEOwed.lean        (from/NAME: `fits S V`)

V is a vocabulary: a set of laws with no code (from/V: `FILE vocabulary NS::V`; gen/VLaws.lean). S is a
class with laws of its own (gen/SLaws.lean). S fits V when each word of V is a word of S, of the same
name, taking and giving the same, and S's laws give V's. This writes S's ABI as V's (`NAME.abi`: each
word of V bound to S's own of that name; Lean refuses it where their types differ), and what is owed:
V's laws of it, over every state of S that keeps S's laws, and never over S's model. A domain written
over V (`over S V`) is proved once of V's laws, so it is proved of S when this is.

It reads the two trees (gen/S.tree, gen/V.tree) and nothing of S's code.
"""
import argparse
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import treefile   # noqa: E402
from cxxtypes import abi_names, lean_name, naming   # noqa: E402
from laws import operations, own_naming   # noqa: E402


def refuse(why):
    sys.exit("fits: REFUSED: %s" % why)


def exactly(a):
    """Held of the C++ itself, by Clang (REQ19/DOM-5, point 5; prover/README.md, *Why the text means at S what it means
    at V*): each word of V is, in S, the one member of that name, a public method of S's own that is not static,
    virtual or a template, with EXACTLY V's type: the same canonical type of each parameter and of the result (so
    `unsigned long` is not `unsigned long long`, whatever their widths), const or not, the same reference qualifier,
    the same `noexcept`, and no default argument. And S has no base class, where another member of that name could
    be. So an expression that calls a word has one type, whether S is V or this class."""
    import clang.cindex as ci
    from clang_edge import configure_libclang, probe
    import subject
    CK = ci.CursorKind
    configure_libclang()
    index = ci.Index.create()
    builtin = probe([os.environ.get("CC", "cc"), "-print-resource-dir"], "-resource-dir") \
        or probe([os.environ.get("CC", "cc"), "-print-file-name=include"], "-isystem")
    flags = ["-x", "c++", "-std=" + a.std] + subject.PRE_FLAGS + builtin + ["-I" + i for i in a.inc]

    def qualified(c):
        names = []
        while c is not None and c.kind != CK.TRANSLATION_UNIT:
            if c.spelling:
                names.append(c.spelling)
            c = c.semantic_parent
        return "::".join(reversed(names))

    def klass(path, name):
        try:
            tu = subject.parse(index, os.path.abspath(path), flags)
        except subject.Unsupported as e:
            refuse(str(e))
        if [d for d in tu.diagnostics if d.severity >= ci.Diagnostic.Error]:
            refuse("%s: %s does not compile where it stands" % (a.name, path))
        found = [c for c in tu.cursor.walk_preorder() if c.kind in (CK.CLASS_DECL, CK.STRUCT_DECL) and c.is_definition() and qualified(c) == name]
        if len(found) != 1:
            refuse("%s: %d definitions of the class %s in %s (one is wanted)" % (a.name, len(found), name, path))
        return found[0]

    def shape(m):
        return {"result": m.result_type.get_canonical().spelling,
                "parameters": [p.type.get_canonical().spelling for p in m.get_arguments()],
                "const": m.is_const_method(), "reference qualifier": str(m.type.get_ref_qualifier()),
                "exception specification": str(m.exception_specification_kind), "type": m.type.get_canonical().spelling}

    s, v = klass(a.s_file, a.s_cxx), klass(a.v_file, a.v_cxx)
    if any(c.kind == CK.CXX_BASE_SPECIFIER for c in s.get_children()):
        refuse("%s: %s has a base class (not yet: a member of a word's name could be there)" % (a.name, a.s))
    for w in (c for c in v.get_children() if c.kind == CK.CXX_METHOD):
        named = [c for c in s.get_children() if c.spelling == w.spelling and c.kind != CK.CXX_ACCESS_SPEC_DECL]
        if not named:
            refuse("%s: %s has no word `%s`, which %s has" % (a.name, a.s, w.spelling, a.v))
        if len(named) != 1:
            refuse("%s: %s has %d members named `%s` (an overload, a template, a using-declaration): a word of %s is the one "
                   "member of its name, or C++ could choose another where the template is used" % (a.name, a.s, len(named), w.spelling, a.v))
        m = named[0]
        if m.kind != CK.CXX_METHOD or m.is_static_method() or m.is_virtual_method() or m.access_specifier != ci.AccessSpecifier.PUBLIC:
            refuse("%s: `%s` of %s is not a public method of its own that is neither static nor virtual" % (a.name, w.spelling, a.s))
        for x, of in ((m, a.s), (w, a.v)):
            if any(k.kind.is_expression() for p in x.get_arguments() for k in p.get_children()):
                refuse("%s: `%s` of %s has a default argument (not yet)" % (a.name, w.spelling, of))
        ms, ws = shape(m), shape(w)
        for what in ws:
            if ms[what] != ws[what]:
                refuse("%s: `%s` of %s is not as %s has it, type for type in C++ (its %s: %s has %s, %s has %s)"
                       % (a.name, w.spelling, a.s, a.v, what, a.v, ws[what], a.s, ms[what]))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("name")
    ap.add_argument("s")
    ap.add_argument("v")
    ap.add_argument("-o", "--out", default="gen")
    ap.add_argument("--s-file", required=True)
    ap.add_argument("--v-file", required=True)
    ap.add_argument("--s-cxx", required=True, metavar="NS::S")
    ap.add_argument("--v-cxx", required=True, metavar="NS::V")
    ap.add_argument("-I", action="append", default=[], dest="inc")
    ap.add_argument("--std", default="c++20")
    a = ap.parse_args()
    exactly(a)
    tree = lambda n: treefile.read(open(os.path.join(a.out, "%s.tree" % n), encoding="utf-8").read())
    ks, kv = tree(a.s), tree(a.v)
    if not getattr(kv, "vocabulary", False):
        refuse("%s: %s is not a vocabulary (from/%s: `FILE vocabulary NAME`)" % (a.name, a.v, a.v))
    if getattr(ks, "vocabulary", False) or ks.is_function or ks.generic or abi_names(ks) or not ks.laws_self:
        refuse("%s: %s is not a class with laws of its own, its ABI of numbers alone (a function, a template, "
               "a vocabulary, or one lent another domain's value: not yet)" % (a.name, a.s))
    with naming(**own_naming(kv)):
        words = [o for o in operations(kv) if o[0] != "raw"]
    with naming(**own_naming(ks)):
        has = {name: (ins, out) for name, ins, out in operations(ks)}
    for name, ins, out in words:
        if name not in has:
            refuse("%s: %s has no word `%s`, which %s has" % (a.name, a.s, name, a.v))
        if has[name] != (ins, out):     # (said here in C++'s terms; Lean would refuse the binding too)
            refuse("%s: `%s` of %s is not as %s has it (%s: %s; %s: %s)" % (
                a.name, name, a.s, a.v, a.v, " → ".join(ins + [out]), a.s, " → ".join(has[name][0] + [has[name][1]])))
    s, v, n = a.s, a.v, a.name
    text = ["import %sLaws" % s, "import %sLaws" % v, "",
            "/-! GENERATED by prover/fits.py. Do not edit. WHAT MUST BE PROVEN: that %s fits the vocabulary %s: that %s's" % (s, v, s),
            "laws give %s's, each word of %s read as %s's own of that name. Over every state of %s that keeps its" % (v, v, s, s),
            "laws, and never over its model. -/", "",
            "/-- %s's ABI, as %s's: each word of %s is %s's own of that name. (An instance: for this file's proof, and" % (s, v, v, s),
            "a user of what is written over %s at %s imports this file for it, and never the proof.) -/" % (v, s),
            "instance %s.abi (%s_S : Type) [%s.ABI %s_S] : %s.ABI %s_S where" % (n, s, s, s, v, s),
            "  Inv := %s.ABI.Inv (S := %s_S)" % (s, s),
            "  decInv := fun _ => inferInstance",
            "  raw := %s.ABI.raw (S := %s_S)" % (s, s)]
    text += ["  %s := %s.ABI.%s (S := %s_S)" % (lean_name(name), s, lean_name(name), s) for name, _, _ in words]
    text += ["",
             "def %s.Owed : Prop := ∀ (%s_S : Type) [%s.ABI %s_S] [%s.Laws %s_S], @%s.Laws %s_S (%s.abi %s_S)" % (n, s, s, s, s, s, v, s, n, s), ""]
    open(os.path.join(a.out, "%sOwed.lean" % n), "w").write("\n".join(text))
    print("fits: %s: %d words of %s" % (n, len(words), v))
    return 0


if __name__ == "__main__":
    sys.exit(main())
