#!/usr/bin/env python3
"""
prooc -- a spike (2026-11-17): read a C++ class, refuse it if its boundary leaks, and write what
must be proven of it, for Lean.

It writes no C and nothing that ships.  For a class C in ordinary C++ it writes, into --out:

  CModel.lean   each method as a Lean function from the state and the arguments to the new state
                and the result, or `none` where the C++ would read or write outside an array; and
                the invariant, `Inv`, read from the class's own `bool invariant() const`
  COwed.lean    WHAT MUST BE PROVEN, as one statement, `C.Owed`: every method is safe (never `none`)
                from any state that satisfies the invariant, and leaves the invariant true.  It
                imports the model and nothing written by hand, so nothing written by hand can
                change what it says.  A proof of it is `C.Proof.owed` in CProof.lean, written by a
                person or an agent, and trusted for nothing: Audit.lean checks it (see there)
  CDiff.lean, C_diff.cpp   the model and the C++ driven by the same numbers, to compare what they print

THE BOUNDARY.  A class is a domain only if nothing outside it can reach its state, so that an
invariant proved of its methods is an invariant of the program.  The generator refuses what would
let state out: a field that is not private, a friend, a base, a pointer or a reference anywhere,
`this` as a value, the address of anything.  And what it cannot give an exact meaning: see refuse().

Usage:  python3 prover/prooc.py prover/model/Gauge.hpp -o prover/gen
"""

import argparse
import os
import sys

import clang.cindex as ci

from clang_edge import READ_AS, configure_libclang, probe, Unsupported   # noqa: E402
from cxxtypes import ABI_V4, OPTIONS, READ
import reader
import stage
import treefile
import subject
from subject import PRE_FLAGS, file_scope, named_as, no_specialization_of, spaces_of, subject_text, with_pre


def no_inside(tu, here, wanted, needs):
    """Refused (reader.inside): what is read names something under another domain's `imp`, its inside: a `needs`
    line does (a declaration of that name in the text read), or the code of the class or function read does (a
    constant, a function called, a type). Before anything else is said of the text, so that this is the reason."""
    def walk(at, mine):
        for x in at.get_children():
            if x.location.file is None or os.path.realpath(x.location.file.name) != os.path.realpath(here):
                continue
            own = mine or (x.kind in (ci.CursorKind.CLASS_DECL, ci.CursorKind.STRUCT_DECL, ci.CursorKind.FUNCTION_DECL, ci.CursorKind.CLASS_TEMPLATE,
                                      ci.CursorKind.FUNCTION_TEMPLATE)
                           and named_as(spaces_of(x), x.spelling, wanted)) \
                or (x.semantic_parent is not None and x.semantic_parent.kind in (ci.CursorKind.CLASS_DECL, ci.CursorKind.STRUCT_DECL, ci.CursorKind.CLASS_TEMPLATE)
                    and named_as(spaces_of(x.semantic_parent), x.semantic_parent.spelling, wanted))
            if x.spelling in needs and x.kind in (ci.CursorKind.VAR_DECL, ci.CursorKind.TYPEDEF_DECL, ci.CursorKind.TYPE_ALIAS_DECL, ci.CursorKind.CLASS_DECL,
                                                  ci.CursorKind.STRUCT_DECL, ci.CursorKind.FUNCTION_DECL, ci.CursorKind.ENUM_DECL):
                reader.inside(x, "a `needs` line names `%s`" % x.spelling)
            r = x.referenced if own and x.kind not in (ci.CursorKind.NAMESPACE_REF, ci.CursorKind.COMPOUND_STMT) else None
            if r is not None and r.kind != ci.CursorKind.NAMESPACE:
                reader.inside(r, "`%s`" % r.spelling, at=x)
            walk(x, own)
    walk(tu.cursor, False)


def public_constants(tu, c):
    """{its name with its namespaces: its value} of each constant of the namespace the class c is of (its domain's:
    not under `imp`, which is the inside), in what is read with it."""
    dom = reader.domain_spaces(spaces_of(c))
    out = {}
    if not dom:
        return out

    def walk(at, spaces):
        for x in at.get_children():
            if x.kind == ci.CursorKind.NAMESPACE and x.spelling != "imp":
                walk(x, spaces + (x.spelling,))
            elif x.kind == ci.CursorKind.VAR_DECL and spaces == dom and x.type.is_const_qualified():
                v = reader.outer_constant(x)
                if v is not None:
                    out["::".join(spaces + (x.spelling,))] = v
    walk(tu.cursor, ())
    return out


def main():
    ap = argparse.ArgumentParser(description="write what must be proven of a C++ class, for Lean")
    ap.add_argument("sources", nargs="+")
    ap.add_argument("--class", dest="klass", help="the one source is a file of another program: read this class of it, as it stands")
    ap.add_argument("--function", help="as --class, for a function that is not a method")
    ap.add_argument("--as", dest="as_name", help="with --class or --function: the name it is proved under, if not its own")
    ap.add_argument("--uses", action="append", default=[], metavar="FILE:CLASS",
                    help="with --class: a class its methods take as a parameter, read from its own file")
    ap.add_argument("--buffer", action="append", default=[], metavar="FILE:TYPE:DATA:LEN",
                    help="a type of the program's that is a buffer of bytes it owns: made from its length, DATA() "
                         "where its bytes are and LEN() their number (read by a person, and trusted)")
    ap.add_argument("--outside", action="append", default=[], metavar="NAME:WHAT:...",
                    help="a function outside the program, called by its contract: NAME:file:PATH, "
                         "NAME:reads|writes:PARAM:COUNT, NAME:gives:LO:HI (trusted: that it keeps it)")
    ap.add_argument("--defined", help="FILE: a source file where the class's methods are defined, outside it")
    ap.add_argument("--only", help="M1,M2,...: of a class that says no invariant, read these methods and no others "
                                    "(what is owed of them is then owed from any state)")
    ap.add_argument("--uses-option", action="append", default=[], metavar="CLASS:only:M1,M2|CLASS:defined:FILE",
                    help="what a class it uses is read with, as its own from/ file says")
    ap.add_argument("--includes", action="append", default=[], metavar="FILE",
                    help="a header of that program the class is written with, included whole before it: compiled, not read")
    ap.add_argument("--needs", action="append", default=[], metavar="FILE:NAME",
                    help="with --class: a name for a type or a number that it is written with, read from its own file")
    ap.add_argument("--closed", action="append", default=[], metavar="FILE:BASE",
                    help="with --class: a closed set it holds values of, the class BASE of FILE and every subclass of it there")
    ap.add_argument("--declares", action="append", default=[], metavar="NAME:ends|throws",
                    help="that method or constructor may end the process, or throw: what is not declared is owed never to")
    ap.add_argument("--invariant-may-be-absent", action="store_true",
                    help="a class with no `bool invariant() const` claims nothing of its state (for a class that cannot be changed)")
    ap.add_argument("--laws", action="append", default=[], metavar="CLASS",
                    help="a class it uses that is seen through its laws alone (gen/CLASSLaws.lean), never its model")
    ap.add_argument("--laws-self", action="store_true",
                    help="the class has laws: write its ABI and what it owes said of that ABI too (laws.py)")
    ap.add_argument("-o", "--out", default="prover/gen")
    ap.add_argument("--stands", help="WHY: the class is read where it stands in a program whose text is not shaped here, "
                                     "so a raw pointer in its ABI is said, not refused (REQUIREMENTS_v5 SHAPE-4)")
    ap.add_argument("--std", default="c++20")
    ap.add_argument("--steps", type=int, default=2000)
    args = ap.parse_args()

    OPTIONS["no_invariant"] = args.invariant_may_be_absent
    OPTIONS["only"] = set(args.only.split(",")) if args.only else None
    OPTIONS["defined"] = args.defined
    OPTIONS["stands"] = args.stands
    OPTIONS["includes"] = args.includes
    OPTIONS["closed"] = [tuple(c.rsplit(":", 1)) for c in args.closed]
    OPTIONS["of"] = {}
    for u in args.uses_option:
        cls, what, value = u.split(":", 2)
        if what == "needs":     # a name its own text is written with, as its own from/ file says: PATH:NAME
            OPTIONS["of"].setdefault(cls, {}).setdefault("needs", []).append(tuple(value.rsplit(":", 1)))
            continue
        OPTIONS["of"].setdefault(cls, {})[what] = set(value.split(",")) if what == "only" else value
    for o in args.outside:
        name, what, *rest = o.split(":")
        f = OPTIONS["outside"].setdefault(name, {"reads": [], "writes": [], "keeps": [], "gives": None, "file": None,
                                                 "of": None, "throws": False, "index": len(OPTIONS["outside"])})
        if what == "file":
            f["file"] = ":".join(rest)
        elif what in ("reads", "writes") and len(rest) == 2:
            f[what].append((rest[0], rest[1]))
        elif what == "keeps" and len(rest) == 1:
            f["keeps"].append(rest[0])
        elif what == "gives" and len(rest) == 2:
            f["gives"] = (rest[0], rest[1])
        elif what == "of" and len(rest) == 1:      # a method of what this field holds, not a function
            f["of"] = rest[0]
        elif what == "throws" and not rest:        # it may end by a throw, which the caller passes on
            f["throws"] = True
        else:
            raise SystemExit("prooc: --outside %s: not NAME:file:PATH, NAME:reads|writes:PARAM:COUNT, NAME:gives:LO:HI, "
                             "NAME:of:FIELD or NAME:throws" % o)
    for b in args.buffer:
        bpath, name, data, length = b.rsplit(":", 3)
        OPTIONS["buffers"][name] = (data, length)
        OPTIONS.setdefault("buffer_files", []).append((bpath, name))
    configure_libclang()
    index = ci.Index.create()
    builtin = probe([os.environ.get("CC", "cc"), "-print-resource-dir"], "-resource-dir") \
        or probe([os.environ.get("CC", "cc"), "-print-file-name=include"], "-isystem")
    wanted = args.klass or args.function
    if wanted and (len(args.sources) != 1 or (args.klass and args.function)):
        raise Unsupported("--class or --function reads one thing of one file")
    written = []
    for path in args.sources:
        flags = ["-x", "c++", "-std=" + args.std, "-Wno-pragma-once-outside-header",
                 "-iquote" + os.path.dirname(os.path.abspath(path)),     # its own directory for "...": never for <...>, as a compiler has it (a program may have a header named as the system's is: time.h)
                 "-I" + os.path.join(os.path.dirname(os.path.abspath(__file__)), "model")] + builtin
        qual = None
        if wanted:
            text, lines, qual = subject_text(index, path, wanted, args.std, builtin, function=bool(args.function),
                                             uses=[tuple(u.rsplit(":", 1)) for u in args.uses],
                                             needs=[tuple(u.rsplit(":", 1)) for u in args.needs])
            name = (args.as_name or wanted) + ".subject.hpp"
            said = "%s, %s" % (wanted, lines)
            here = os.path.abspath(os.path.join(args.out, name))
            subject.GENERATED.add(os.path.realpath(here))       # (the prover's text, not the program's: subject.parse)
            written.append((name, text))
        else:
            name = said = os.path.basename(path)
            here = os.path.abspath(path)
            text = open(path, encoding="utf-8").read()
        read = with_pre(index, here, text, flags)
        header = name
        if read is not None:        # what is read, where a method says pre(...): beside the text itself
            header = name.rsplit(".", 2 if wanted else 1)[0] + ".read.hpp"
            written.append((header, read))
            READ_AS[here] = os.path.abspath(os.path.join(args.out, header))     # (a declaration in it is said in that text)
            subject.GENERATED.add(os.path.realpath(READ_AS[here]))
        READ["text"] = (read or text).encode("utf-8")
        OPTIONS["term_file"] = here         # where subject_text wrote trusted/term.h, if it did (reader.in_term_h)
        tu = subject.parse(index, here, flags + PRE_FLAGS, unsaved_files=[(here, read or text)])     # (every file of the program's in it held:
        # the class's own file of model/, as it stands, and each header it, or `includes`, names)
        fatal = [d for d in tu.diagnostics if d.severity >= ci.Diagnostic.Error]
        if fatal:
            for d in fatal:
                print("prooc: %s" % d, file=sys.stderr)
            return 1
        if wanted:
            OPTIONS["domain"] = reader.domain_spaces(tuple(wanted.split("::")[:-1]))       # (reader.inside: what is under another's ::imp)
            no_inside(tu, here, wanted, [n for _, n in [tuple(u.rsplit(":", 1)) for u in args.needs]])
        classes = file_scope(tu.cursor, here, "function" if args.function else bool(args.klass))
        if not classes:
            raise Unsupported("%s: no class at file scope" % path)
        for c in classes:
            no_specialization_of(tu, c)
        if wanted:          # the classes it uses stand before it in the text: they are read as parameters' types
            classes = [c for c in classes if named_as(spaces_of(c), c.spelling, wanted)]
        else:               # a closed set's classes are read where a class holds a value of it, not alone
            members = reader.closed_members(classes)
            classes = [c for c in classes if c.get_usr() not in members]
        OPTIONS["as"] = args.as_name        # (the name the model gives the domain: no local may have it, reader.apart)
        for c in classes:
            k = reader.read(c)      # all that is refused is refused here: what follows writes
            # (the class asked for, by its name with or without its namespaces: `Strong::MinMax` lost its THROWS here until 2026-12-30)
            k.declared = declared(k, args.declares) if (not wanted or named_as(spaces_of(c), c.spelling, wanted)) else {}
            k.qual = qual or k.name
            if wanted and args.as_name:
                k.name = args.as_name       # the Lean names and the files; the C++ is written with k.qual
            k.seen_by_laws = list(args.laws)        # what it sees through their laws alone, and whether it has laws: in the tree
            # and of each class it sees by its model, what that one sees through their laws (prove.sh, from its from/
            # file): its definitions are given a state of each, which k's model hands them by name (cxxtypes.dom_op).
            # Written only where there is one, so a tree of before is as it was.
            given = {u: OPTIONS["of"][u]["sees"].split(",") for u in k.uses if u not in args.laws and OPTIONS["of"].get(u, {}).get("sees")}
            for u, xs in given.items():
                for x in xs:
                    if x not in args.laws:
                        raise Unsupported("%s uses %s, of its own domain, which sees %s through its laws, and does not see %s so itself: "
                                          "say `uses %s` too, before `uses %s` (its model hands %s's a state of %s)" % (k.name, u, x, x, x, u, u, x))
            if given:
                k.given = given
            # and of each class it uses, the order of the states its model's type is of, where that is not k's own
            # order of them (the review of a81a8a1, O1: `(Cellar Water_S Keg_S)` against `structure Cellar (Keg_S) (Water_S)`).
            # Written only where they differ, so a tree of before is as it was.
            orders = {}
            for u in k.uses:
                xs = [x for x in OPTIONS["of"].get(u, {}).get("sees", "").split(",") if x in args.laws]
                if xs != [x for x in args.laws if x in xs]:
                    orders[u] = xs
            if orders:
                k.part_orders = orders
            k.laws_self = args.laws_self
            # A domain's public constants are of its ABI (the owner, 2027-01-01: "that is a statement of namespace --
            # not ::imp is abi"): of a class that states laws, the constants of its namespace in what is read with it,
            # each with its value (reader.outer_constant: its own initializer, as Clang has it). A user that says
            # `uses` of it has them: in its code (reader.constant), and in its claims file (prove.sh, claims_needed).
            # Written only where there is one, so a tree of before is as it was.
            if args.laws_self and wanted and named_as(spaces_of(c), c.spelling, wanted):
                public = public_constants(tu, c)
                if public:
                    k.public_constants = public
            k.said, k.header = said, header         # what it was read from, as the model says it; what the comparison's C++ includes
            tree = treefile.write(k)
            written.append((k.name + ".tree", tree))
            k = treefile.read(tree)     # what follows writes from the tree as the file holds it (stage.py: each stage alone)
            for s in stage.STAGES:
                written += stage.written(k, s, args.steps)
    os.makedirs(args.out, exist_ok=True)       # everything is read before anything is written
    for name, text in written:
        # by a rename: the claims of a class proved beside this one, in a run of its own, read this tree
        # (prove_many.py), and see it whole, before or after
        path = os.path.join(args.out, name)
        open(path + ".part.%d" % os.getpid(), "w").write(text)
        os.replace(path + ".part.%d" % os.getpid(), path)
        print("prooc: %s/%s" % (args.out, name))
    return 0


def declared(k, said):
    """What may end the process or throw, by name, so that a declaration never says what is not so:
    each `THROWS( E, ... )` in a declaration (REQUIREMENTS_v5: there and nowhere else), and each
    NAME:ends of the class's own file of options; under STRONG_ABI=v4, NAME:throws there too, and a
    way in for code that is not proved (a `_checked` name, which tests with STRONG_CHECK) is
    declared by its name. What can and is not declared is owed never to."""
    out = {}
    for d in said:
        name, _, kind = d.rpartition(":")
        if kind == "throws" and not ABI_V4:
            raise Unsupported("declared: throws %s in a file of options: REQUIREMENTS_v5 declares a throw by "
                              "THROWS( E, ... ) in the declaration, and nowhere else" % name)
    throws = {m.name for m in k.methods + k.public + k.ctors + k.factories if getattr(m, "throws_said", None)}
    for d in list(said) + ["%s:throws" % n for n in sorted(throws)]:
        name, _, kind = d.rpartition(":")
        if kind not in ("ends", "throws"):
            raise Unsupported("declared: %s: not NAME:ends or NAME:throws" % d)
        ms = [m for m in k.public + k.methods if m.name == name] + [c for c in k.ctors + k.factories if c.name == name]
        if not ms:
            raise Unsupported("declared: %s %s, and %s has no method or constructor of that name" % (kind, name, k.name))
        if not any(getattr(m, kind, False) for m in ms):
            raise Unsupported("declared: %s %s, and nothing in it can (no %s): a declaration that says nothing is refused"
                              % (kind, name, "assert, exit or abort" if kind == "ends" else "throw"))
        out.setdefault(name, set()).add(kind)
    return out


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Unsupported as e:
        print("prooc: refused\n  %s" % e, file=sys.stderr)
        sys.exit(2)
