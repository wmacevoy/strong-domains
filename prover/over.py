#!/usr/bin/env python3
"""
over -- a function written over a vocabulary (REQ19/DOM-5, point 5), as it is read: at the vocabulary.

    python3 over.py FILE --function NS::name --over S --at NS::V -o OUT [-I dir]...

`template <class S> R name( ... S& s ... )` is a domain written over any S that keeps the laws of the
vocabulary V (from/NAME: `over S V`). It is proved once, of V's laws alone, so it is read once, where S
is V: this writes FILE again with the function's `template < class S >` taken out and each `S` in the
function the name of V's class, and nothing else changed. What prooc.py then reads is a plain function
lent a value of V, a domain whose laws are all that is known of it.

What is trusted here: that the function means at each S that fits V what its text means at V. So it
refuses what could mean otherwise: more than the one parameter, a type parameter with a default,
`S` spelled where it does not name the parameter, and, anywhere in the translation unit its file makes
(the files it includes too), another function of its name: an overload, a specialization, an explicit
instantiation, a using-declaration of the name (C++ would bind a call at a class to that one, and what
was proved is the template's text). The text written is held to compile. (C++ still binds each call in
the body by S's own declarations where it is used at an S: that S's words are V's, type for type, is
what its `fits` owes.)

    python3 over.py FILE --function NS::name --seen-from USER [-I dir]...

The same refusal of another function of its name, in the translation unit of USER, a file of a domain
that calls it at a class that fits (prove.sh: each user's own file). Nothing is written.

A user reads it at a class S that fits V (`--at` S's class, `-o` a file of that user's): the same text,
S the class. That the laws proved at V hold there is the fit's, which the user's Lean imports.
"""
import argparse
import os
import sys

import clang.cindex as ci

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from clang_edge import configure_libclang, probe   # noqa: E402

CK = ci.CursorKind


def refuse(why):
    sys.exit("over: REFUSED: %s" % why)


def qualified(c):
    names = []
    while c is not None and c.kind != CK.TRANSLATION_UNIT:
        if c.spelling:
            names.append(c.spelling)
        c = c.semantic_parent
    return "::".join(reversed(names))


def others(tu, f, name):
    """Each declaration in `tu` of a function named `name` (qualified) that is not the template `f`."""
    return [c for c in tu.cursor.walk_preorder()
            if c.kind in (CK.FUNCTION_DECL, CK.FUNCTION_TEMPLATE, CK.USING_DECLARATION)
            and qualified(c) == name and c.canonical != f.canonical]


def no_others(tu, f, name, seen_from):
    for c in others(tu, f, name):
        refuse("%s:%d: another function named %s (an overload, a specialization, an instantiation or a using-declaration of it)%s: "
               "C++ may bind a call at a class to it, and what is proved is the template's text"
               % (os.path.basename(c.location.file.name) if c.location.file else "?", c.location.line, name,
                  " in what %s sees" % os.path.basename(seen_from)))


def sweep(tu, a):
    """Of one translation unit read in the run (a domain's file, or a claims file): refused where it holds a
    function named as a function written over a vocabulary that is not that template (by Clang's name for the
    declaration, its USR, and where it is defined: an overload, a specialization, an explicit instantiation, a
    using-declaration), or a definition of a constructor, destructor or word of a vocabulary's class."""
    for spec in a.no_other:
        name, path = spec.split("@", 1)
        path = os.path.realpath(path)
        own = [c for c in tu.cursor.walk_preorder() if c.kind == CK.FUNCTION_TEMPLATE and c.is_definition() and qualified(c) == name
               and c.location.file and os.path.realpath(c.location.file.name) == path]
        usrs = {c.canonical.get_usr() for c in own}
        for c in tu.cursor.walk_preorder():
            if c.kind in (CK.FUNCTION_DECL, CK.FUNCTION_TEMPLATE, CK.USING_DECLARATION) and qualified(c) == name \
                    and (len(own) != 1 or c.canonical.get_usr() not in usrs or c.kind != CK.FUNCTION_TEMPLATE):
                refuse("%s:%d: another function named %s (an overload, a specialization, an instantiation or a using-declaration of it) "
                       "in what %s sees: C++ may bind a call at a class to it, and what is proved is the template's text"
                       % (os.path.basename(c.location.file.name) if c.location.file else "?", c.location.line, name, os.path.basename(a.sweep)))
        for c in tu.cursor.walk_preorder():
            ref = c.referenced if c.kind in (CK.DECL_REF_EXPR, CK.CALL_EXPR, CK.OVERLOADED_DECL_REF) else None
            if ref is None or ref == c or qualified(ref) != name:
                continue
            of = ci.conf.lib.clang_getSpecializedCursorTemplate(ref)
            of = ref if of is None or of.kind.is_invalid() else of
            if c.kind == CK.OVERLOADED_DECL_REF or of.canonical.get_usr() not in usrs:
                refuse("%s:%d: a call of %s that C++ does not bind to the template proved (by Clang's name of what it calls) in what %s sees"
                       % (os.path.basename(c.location.file.name) if c.location.file else "?", c.location.line, name, os.path.basename(a.sweep)))
    for v in a.no_definition:
        for c in tu.cursor.walk_preorder():
            if c.kind in (CK.CXX_METHOD, CK.CONSTRUCTOR, CK.DESTRUCTOR, CK.FUNCTION_TEMPLATE, CK.CONVERSION_FUNCTION) and c.is_definition() \
                    and c.semantic_parent is not None and c.semantic_parent.kind in (CK.CLASS_DECL, CK.STRUCT_DECL) and qualified(c.semantic_parent) == v:
                refuse("%s:%d: a definition of `%s` of the vocabulary %s, in what %s sees: a vocabulary is a set of laws with no "
                       "code, and what is written over it is proved of its laws, not of this"
                       % (os.path.basename(c.location.file.name) if c.location.file else "?", c.location.line, c.spelling, v, os.path.basename(a.sweep)))
    return 0


ARITHMETIC = None


def only_words(tu, fn, a):
    """The rule that makes a different binding at S impossible (prover/README.md, *Why the text means at S what it
    means at V*), held of the function as it is read at V (`fn`, in `tu`). A lent value of V is named only to call
    one of V's words on it; and every expression that holds such a call is of an arithmetic type or void, as is
    every argument of a call or an operator that holds one (so no lookup by an argument's type, which a class or an
    enumeration would bring, is made where it is instantiated)."""
    TK = ci.TypeKind
    arithmetic = {TK.BOOL, TK.CHAR_U, TK.UCHAR, TK.CHAR16, TK.CHAR32, TK.USHORT, TK.UINT, TK.ULONG, TK.ULONGLONG, TK.CHAR_S, TK.SCHAR,
                  TK.WCHAR, TK.SHORT, TK.INT, TK.LONG, TK.LONGLONG, TK.FLOAT, TK.DOUBLE, TK.VOID}
    lent, names, called = set(), set(), [0]
    out = os.path.realpath(fn.location.file.name)
    for m in tu.cursor.get_children():
        if m.kind == CK.MACRO_INSTANTIATION and m.location.file and os.path.realpath(m.location.file.name) == out \
                and fn.extent.start.offset <= m.extent.start.offset < fn.extent.end.offset:
            refuse("%s:%d: a macro (`%s`) in what is written over a vocabulary (not yet): the text is read as it is written"
                   % (os.path.basename(a.file), m.location.line, m.spelling))
    for p in fn.get_arguments():
        t = p.type.get_canonical()
        if t.kind in (TK.LVALUEREFERENCE, TK.RVALUEREFERENCE, TK.POINTER) or t.kind == TK.RECORD:
            pointee = t.get_pointee().get_canonical() if t.kind != TK.RECORD else t
            if pointee.kind == TK.RECORD and qualified(pointee.get_declaration()) == a.at:
                if t.kind != TK.LVALUEREFERENCE:
                    refuse("%s:%d: `%s`, a value of %s that is not lent by reference (`S&` or `const S&`)" % (a.file, p.location.line, p.spelling, a.over))
                lent.add(p.get_usr()); names.add(p.spelling)
    where = lambda c: "%s:%d" % (os.path.basename(a.file), c.location.line)

    def walk(c, up):
        """Whether the subtree of c names a lent value."""
        if c.kind == CK.LAMBDA_EXPR:
            refuse("%s: a lambda in what is written over a vocabulary (not yet)" % where(c))
        if c.kind == CK.DECL_REF_EXPR and c.referenced is not None and c.referenced.get_usr() in lent:
            chain = [u for u in up if u.kind != CK.UNEXPOSED_EXPR]
            m = chain[-1] if chain else None
            call = chain[-2] if len(chain) > 1 else None
            ok = m is not None and m.kind == CK.MEMBER_REF_EXPR and m.referenced is not None and m.referenced.kind == CK.CXX_METHOD \
                and qualified(m.referenced.semantic_parent) == a.at and call is not None and call.kind == CK.CALL_EXPR \
                and next(iter(call.get_children()), None) == m
            if not ok:
                refuse("%s: `%s`, the %s it is lent, named other than to call a word of %s on it (`%s.word( ... )`): handed on, copied, "
                       "measured, its address taken, or a member named and not called. Anything else could mean at a class that fits "
                       "what it does not mean at %s" % (where(c), c.spelling, a.over, a.at, c.spelling, a.at))
            called[0] += 1
            return True
        kids = list(c.get_children())
        named = [walk(k, up + [c]) for k in kids]
        if not any(named):
            return False
        if c.kind in (CK.UNEXPOSED_EXPR, CK.MEMBER_REF_EXPR) or not c.kind.is_expression():
            return True
        if c.type.get_canonical().kind not in arithmetic:
            refuse("%s: an expression that holds a call of a word of %s and is not of an arithmetic type or void (%s)"
                   % (where(c), a.at, c.type.spelling))
        if c.kind == CK.CALL_EXPR and not (kids and kids[0].kind == CK.MEMBER_REF_EXPR and named[0]):
            for k in c.get_arguments():
                if k.type.get_canonical().kind not in arithmetic:
                    refuse("%s: a call that is handed what a word of %s gives beside an argument that is not a number (%s): C++ "
                           "looks such a call up again where the template is used (by the argument's type)" % (where(c), a.at, k.type.spelling))
        return True
    for c in fn.get_children():
        if c.kind == CK.COMPOUND_STMT:
            walk(c, [])
            # (and it is named nowhere else: in no type, `decltype( s )`, which is no expression Clang hands over)
            spelled = sum(1 for t in c.get_tokens() if t.spelling in names)
            if spelled != called[0]:
                refuse("%s: what is lent is named %d times in the text, and %d of them call a word of %s on it: the rest (in a type, as "
                       "`decltype`, or another thing of that name) are not read" % (where(c), spelled, called[0], a.at))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("file", nargs="?", default="")
    ap.add_argument("--function")
    ap.add_argument("--over", metavar="S")
    ap.add_argument("--at", metavar="NS::V")
    ap.add_argument("--seen-from", metavar="USER")
    ap.add_argument("--sweep", metavar="UNIT", help="a translation unit read in the run: refused where it holds another function named as "
                    "one of --no-other, or a definition of a member of a class of --no-definition")
    ap.add_argument("--no-other", action="append", default=[], metavar="NS::name@FILE", help="a function written over a vocabulary, and its file")
    ap.add_argument("--no-definition", action="append", default=[], metavar="NS::V", help="a vocabulary's class")
    ap.add_argument("--plain", action="store_true", help="the unit is a claims file: its own flags follow (-D, -I), and pre( ) is as they say")
    ap.add_argument("--with", dest="with_file", metavar="HEADER", help="a header the text written includes first: where the class of --at is declared")
    ap.add_argument("-I", action="append", default=[], dest="inc")
    ap.add_argument("--std", default="c++20")
    ap.add_argument("-o", "--out")
    a, more = ap.parse_known_args()
    configure_libclang()
    index = ci.Index.create()
    builtin = probe([os.environ.get("CC", "cc"), "-print-resource-dir"], "-resource-dir") \
        or probe([os.environ.get("CC", "cc"), "-print-file-name=include"], "-isystem")
    here = os.path.abspath(a.file)
    import subject      # (here, not above: it reads the class reader in)
    flags = ["-x", "c++", "-std=" + a.std] + ([] if a.plain else subject.PRE_FLAGS) + builtin + ["-I" + i for i in a.inc] + more

    def parsed(path, options=0):
        try:        # (every file of the program's it includes held, as a class's file is: subject.parse)
            tu = subject.parse(index, path, flags + ["-I" + os.path.dirname(here)], options=options)
        except subject.Unsupported as e:
            refuse(str(e))
        errors = [d for d in tu.diagnostics if d.severity >= ci.Diagnostic.Error]
        if errors:
            refuse("%s does not compile where it stands (%s:%d: %s)" % (path, os.path.basename(errors[0].location.file.name) if errors[0].location.file else "?",
                                                                      errors[0].location.line, errors[0].spelling))
        return tu

    def the_template(tu):
        found = [c for c in tu.cursor.walk_preorder() if c.kind == CK.FUNCTION_TEMPLATE and c.is_definition()
                 and c.location.file and os.path.abspath(c.location.file.name) == here
                 and (qualified(c) == a.function or c.spelling == a.function)]
        if len(found) != 1:
            refuse("%s: %d definitions of a function template %s (one is wanted)" % (a.file, len(found), a.function))
        return found[0]

    if a.sweep:
        return sweep(parsed(os.path.abspath(a.sweep)), a)
    if a.seen_from:
        tu = parsed(os.path.abspath(a.seen_from))
        f = the_template(tu)
        no_others(tu, f, qualified(f), a.seen_from)
        return 0
    if not (a.over and a.at and a.out):
        ap.error("--over S --at NS::V -o OUT, or --seen-from USER")
    tu = parsed(here)
    f = the_template(tu)
    no_others(tu, f, qualified(f), a.file)
    params = [c for c in f.get_children() if c.kind in (CK.TEMPLATE_TYPE_PARAMETER, CK.TEMPLATE_NON_TYPE_PARAMETER, CK.TEMPLATE_TEMPLATE_PARAMETER)]
    if len(params) != 1 or params[0].kind != CK.TEMPLATE_TYPE_PARAMETER or params[0].spelling != a.over:
        refuse("%s is not a template of the one type parameter %s (`template <class %s>`)" % (a.function, a.over, a.over))
    toks = list(f.get_tokens())
    if not toks or toks[0].spelling != "template" or len(toks) < 5 or [t.spelling for t in toks[1:5]] not in (
            ["<", "class", a.over, ">"], ["<", "typename", a.over, ">"]):
        refuse("%s does not begin `template <class %s>`: a parameter with a default, or more than one" % (a.function, a.over))
    data = open(here, "rb").read()
    cuts = [(toks[0].extent.start.offset, toks[4].extent.end.offset, b"")]
    for t in toks[5:]:
        if t.spelling != a.over or t.kind != ci.TokenKind.IDENTIFIER:
            continue
        at = ci.Cursor.from_location(tu, t.location)
        ref = at.referenced if at is not None else None
        if at is None or at.kind != CK.TYPE_REF or ref is None or ref != params[0]:
            refuse("%s:%d: `%s` that does not name the template's parameter" % (a.file, t.location.line, a.over))
        # (S is named in the parameter list alone, as `S&` or `const S&`: nowhere else is a type made of it)
        inside = [p for p in f.get_children() if p.kind == CK.PARM_DECL and p.extent.start.offset <= t.extent.start.offset < p.extent.end.offset]
        if not inside or [x.spelling for x in inside[0].get_tokens()][:-1] not in ([a.over, "&"], ["const", a.over, "&"]):
            refuse("%s:%d: `%s` named other than as a parameter's type, `%s&` or `const %s&` (a local of it, a result, sizeof, "
                   "decltype, a cast, a template argument): the template does nothing with an %s but call the vocabulary's words on "
                   "the one it is lent" % (a.file, t.location.line, a.over, a.over, a.over, a.over))
        cuts.append((t.extent.start.offset, t.extent.end.offset, a.at.encode("utf-8")))
    if a.with_file:     # (before the function's namespace opens: after the last #include above it, or the file's first line)
        head = data[:toks[0].extent.start.offset]
        at_ = head.rfind(b"\n#include ")
        at_ = head.find(b"\n", at_ + 1) + 1 if at_ >= 0 else head.find(b"\n") + 1
        cuts.append((at_, at_, b'#include "%s"\n' % os.path.abspath(a.with_file).encode("utf-8")))
    out = data
    for b, e, new in sorted(cuts, reverse=True):
        out = out[:b] + new + out[e:]
    os.makedirs(os.path.dirname(os.path.abspath(a.out)), exist_ok=True)
    open(a.out, "wb").write(out)
    wtu = parsed(os.path.abspath(a.out), options=0x01)      # (0x01: each use of a macro is a cursor; held to compile: the text read is C++ as the template's was)
    there = [c for c in wtu.cursor.walk_preorder() if c.kind == CK.FUNCTION_DECL and c.is_definition() and qualified(c) == qualified(f)
             and c.location.file and os.path.realpath(c.location.file.name) == os.path.realpath(a.out)]
    if len(there) != 1:
        refuse("%s: %d definitions of %s in the text written (one is wanted)" % (a.out, len(there), a.function))
    only_words(wtu, there[0], a)
    # Where the function's name stands in the text written, and in the template's file: what a call of it binds to
    # where a user stands is the template there, and in the text that user is read with, this one (subject.py, same).
    name = f.location.offset
    moved = name + sum(len(new) - (e - b) for b, e, new in cuts if e <= name)
    import json
    if a.with_file:     # (a user's text only: the note names files by where this checkout is)
        json.dump({"at": [os.path.realpath(a.out), moved], "real": [os.path.realpath(here), name]}, open(a.out + ".of", "w"))
    print("over: %s: %s read at %s (%d places)" % (a.out, a.function, a.at, len(cuts) - 1 - bool(a.with_file)))
    return 0


if __name__ == "__main__":
    sys.exit(main())
