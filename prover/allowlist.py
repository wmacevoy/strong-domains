#!/usr/bin/env python3
"""allowlist.py: what a proof file may say, read by Lean's own parser before Lean elaborates it
(docs/QUEUE.md items 78 and 81; prover/README.md, *What a proof file may say*).

    allowlist.py --parse PROGRAM [--any-import | --of NAME,...] [--sorry] PROOF.lean...
    allowlist.py --table

PROGRAM is Parse.lean compiled (prove.sh makes it with the audit): it parses a file with Lean's own
parser, in the token table of Init and the prover's library, and prints each command's syntax tree; it
elaborates nothing but the scopes (`open`, `namespace`, `section`, `end`), which change how what follows
is parsed. Here every piece of that tree is held to the lists below, and anything not on them is
refused: a parse error; a command whose kind is not in COMMANDS; a node, anywhere, whose kind is not in
KINDS; an attribute not in ATTRIBUTES; a `set_option` not in OPTIONS; a tactic's configuration
not in CONFIG_SHAPE; a name whose last part is in NAMES; an import that is not the prover's library nor a
module another check made (its text gen/M.lean or proofs/M.lean here; with --any-import, not looked
for: a consumer's files read where its gen/ is not); with --of, a module of one of the classes named
alone (MODULE_OF: prove.sh names the class itself and those proved earlier in the same run, so that no
proof imports what was compiled from another text in an earlier run, the Fable review of 2cf947c,
finding 5). No text of the file is read here but through Lean's
parser, so no comment, string or name can hide a command from it.
Prints each refusal, `FILE:LINE: refused: why`; exit 1 if there is any, 0 if none.
`--table` prints the lists as prover/README.md shows them (test_prooc.py holds the two the same).
"""
import json
import os
import subprocess
import sys

LIBRARY = ["ProocCore", "Prooc", "Network", "NetworkFacts", "Frames", "Cxx"]      # (in the order each imports the last)
# The modules of a class C a proof may import, under --of: what prove.sh makes of C (gen/) and C's proofs.
MODULE_OF = ["Model", "Owed", "Proof", "ClaimsOwed", "ClaimsProof", "Laws", "Instance", "LawsOwed", "LawsProof", "Exchange"]

# The commands a proof file may hold, by their syntax kind, each with what it is accepted as.
COMMANDS = {
    "Lean.Parser.Module.header": "the imports (below), and nothing else: no `prelude`, no `module`",
    "Lean.Parser.Command.moduleDoc": "a comment, `/-! ... -/`",
    "Lean.Parser.Command.namespace": "a scope",
    "Lean.Parser.Command.section": "a scope",
    "Lean.Parser.Command.end": "a scope's end",
    "Lean.Parser.Command.open": "names of a namespace, unqualified (`open N` alone: no `hiding`, `renaming`, `scoped`)",
    "Lean.Parser.Command.variable": "binders the declarations that follow may take",
    "Lean.Parser.Command.include": "a variable every theorem that follows takes",
    "Lean.Parser.Command.set_option": "an option of OPTIONS",
    "Lean.Parser.Command.attribute": "an attribute of ATTRIBUTES given or taken away",
    "Lean.Parser.Command.in": "a command of these under `set_option ... in` or `open ... in`",
    "Lean.Parser.Command.declaration": "a `theorem`, `def` or `abbrev` (by KINDS: no other declaration, and no modifier but a doc comment and attributes)",
    "Lean.Parser.commandSeal__": "`seal`: a definition made irreducible; runs nothing",
    "Lean.Parser.commandUnseal__": "`unseal`: a definition made reducible again; runs nothing",
    "Lean.Parser.Command.eoi": "the file's end",
}

# Every syntax kind a proof file may hold anywhere, the commands' too: Lean's own syntax for proofs, each
# elaborated by Lean's builtin elaborators, none of which runs a program of the proof's own or reads the
# world. Any kind not here (a quotation, `run_tac`, `by_elab`, `#eval`, `sorry`, `native_decide`, `unsafe`,
# a string, `instance`, `private`, a macro, ...) is refused wherever it stands. Made from every proof of
# the prover's own and of its consumers at their pins (2026-12-18), and the forms the allow-list's tests allow.
KINDS = {
    "commands and their parts": [
        "Lean.Parser.Module.header", "Lean.Parser.Module.import",
        "Lean.Parser.Command.moduleDoc", "Lean.Parser.Command.docComment", "Lean.Parser.Command.commentBody",
        "Lean.Parser.Command.namespace", "Lean.Parser.Command.section", "Lean.Parser.Command.sectionHeader",
        "Lean.Parser.Command.end", "Lean.Parser.Command.open", "Lean.Parser.Command.openSimple",
        "Lean.Parser.Command.variable", "Lean.Parser.Command.include", "Lean.Parser.Command.set_option",
        "Lean.Parser.Command.attribute", "Lean.Parser.Command.eraseAttr", "Lean.Parser.Command.in",
        "Lean.Parser.commandSeal__", "Lean.Parser.commandUnseal__", "Lean.Parser.Command.eoi",
        "Lean.Parser.Command.declaration", "Lean.Parser.Command.declModifiers",
        "Lean.Parser.Command.theorem", "Lean.Parser.Command.definition", "Lean.Parser.Command.abbrev",
        "Lean.Parser.Command.declId", "Lean.Parser.Command.declSig", "Lean.Parser.Command.optDeclSig",
        "Lean.Parser.Command.declValSimple", "Lean.Parser.Command.declValEqns", "Lean.Parser.Command.whereStructInst",
        "Lean.Parser.Termination.suffix"],
    "attributes (each name held to ATTRIBUTES)": [
        "Lean.Parser.Term.attributes", "Lean.Parser.Term.attrInstance", "Lean.Parser.Term.attrKind",
        "Lean.Parser.Attr.simple", "Lean.Parser.Attr.simp"],
    "terms": [
        "Lean.Parser.Term.app", "Lean.Parser.Term.paren", "Lean.Parser.Term.hygienicLParen", "Lean.Parser.Term.tuple",
        "Lean.Parser.Term.typeAscription", "Lean.Parser.Term.anonymousCtor", "Lean.Parser.Term.proj",
        "Lean.Parser.Term.dotIdent", "Lean.Parser.Term.explicit", "Lean.Parser.Term.namedArgument",
        "Lean.Parser.Term.hole", "Lean.Parser.Term.syntheticHole", "Lean.Parser.Term.cdot", "Lean.cdot", "Lean.cdotTk",
        "Lean.Parser.Term.type", "Lean.Parser.Term.prop", "Lean.Parser.Term.arrow", "Lean.Parser.Term.forall",
        "Lean.Parser.Term.fun", "Lean.Parser.Term.basicFun", "Lean.Parser.Term.typeSpec",
        "Lean.Parser.Term.explicitBinder", "Lean.Parser.Term.implicitBinder", "Lean.Parser.Term.instBinder",
        "Lean.binderIdent", "Lean.explicitBinders", "Lean.bracketedExplicitBinders", "Lean.unbracketedExplicitBinders",
        "Lean.Parser.Term.let", "Lean.Parser.Term.letConfig", "Lean.Parser.Term.letDecl", "Lean.Parser.Term.letId",
        "Lean.Parser.Term.letIdDecl", "Lean.Parser.Term.show", "Lean.Parser.Term.fromTerm",
        "Lean.Parser.Term.byTactic", "Lean.Parser.Term.byTactic'", "Lean.Parser.Term.subst",
        "Lean.Parser.Term.match", "Lean.Parser.Term.matchAlt", "Lean.Parser.Term.matchAlts",
        "Lean.Parser.Term.matchAltsWhereDecls", "Lean.Parser.Term.matchDiscr", "termIfThenElse",
        "Lean.Parser.Term.structInst", "Lean.Parser.Term.structInstField", "Lean.Parser.Term.structInstFieldDef",
        "Lean.Parser.Term.structInstFields", "Lean.Parser.Term.structInstLVal", "Lean.Parser.Term.optEllipsis",
        "Lean.Parser.Term.do", "Lean.Parser.Term.doSeqIndent", "Lean.Parser.Term.doSeqItem",
        "Lean.Parser.Term.doExpr", "Lean.Parser.Term.doIdDecl", "Lean.Parser.Term.doLetArrow"],
    "notations of Init's (operators, brackets, quantifiers)": [
        "«term_=_»", "«term_≠_»", "«term_<_»", "«term_>_»", "«term_≤_»", "«term_≥_»", "«term_∧_»", "«term_∨_»",
        "«term¬_»", "«term_↔_»", "«term_∈_»", "«term_+_»", "«term_-_»", "«term-_»", "«term_*_»", "«term_/_»",
        "«term_%_»", "«term_^_»", "«term_&&&_»", "«term_|||_»", "«term_^^^_»", "«term~~~_»", "«term_<<<_»",
        "«term_>>>_»", "«term_++_»", "«term_::_»", "«term_×_»", "«term_||_»", "«term_>>=_»", "term!_",
        "«term[_]»", "«term{_}»", "«term‹_›»", "«term__[_]»", "«term__[_]'_»", "«term__[_]_?»",
        "BitVec.«term__#__»", "Lean.«term∀__,_»", "«term∃_,_»", "Lean.«binderPred∈_»"],
    "tactics": [
        "Lean.Parser.Tactic.tacticSeq", "Lean.Parser.Tactic.tacticSeq1Indented", "Lean.Parser.Tactic.paren",
        "Lean.Parser.Tactic.«tactic_<;>_»", "Lean.Parser.Tactic.«tacticNext_=>_»", "Lean.Parser.Tactic.allGoals",
        "Lean.Parser.Tactic.first", "Lean.Parser.Tactic.tacticTry_", "Lean.Parser.Tactic.tacticRepeat_",
        "Lean.Parser.Tactic.repeat'", "Lean.Parser.Tactic.tacticIterate____", "Lean.Parser.Tactic.skip",
        "Lean.Parser.Tactic.done", "Lean.Parser.Tactic.traceState",
        "Lean.Parser.Tactic.intro", "Lean.Parser.Tactic.intros", "Lean.Parser.Tactic.rintro",
        "Lean.Parser.Tactic.rintroPat.one", "Lean.Parser.Tactic.renameI", "Lean.Parser.Tactic.revert",
        "Lean.Parser.Tactic.clear", "Lean.Parser.Tactic.generalize", "Lean.Parser.Tactic.generalizeArg",
        "Lean.Parser.Tactic.exact", "Lean.Parser.Tactic.apply", "Lean.Parser.Tactic.refine",
        "Lean.Parser.Tactic.assumption", "Lean.Parser.Tactic.tacticRfl", "Lean.Parser.Tactic.tacticTrivial",
        "Lean.Parser.Tactic.constructor", "Lean.Parser.Tactic.left", "Lean.Parser.Tactic.right",
        "Lean.Parser.Tactic.tacticExfalso", "Lean.Parser.Tactic.congr", "Lean.Elab.Tactic.Ext.ext",
        "Lean.Parser.Tactic.change", "Lean.Parser.Tactic.show", "Lean.Parser.Tactic.tacticHave__",
        "Lean.Parser.Tactic.tacticLet__", "Lean.Parser.Tactic.replace",
        "Lean.Parser.Tactic.cases", "Lean.Parser.Tactic.induction", "Lean.Parser.Tactic.elimTarget",
        "Lean.Parser.Tactic.inductionAlt", "Lean.Parser.Tactic.inductionAltLHS", "Lean.Parser.Tactic.inductionAlts",
        "Lean.Parser.Tactic.match", "Lean.Parser.Tactic.injection", "«tacticBy_cases_:_»", "Lean.Parser.Tactic.split",
        "Lean.Parser.Tactic.obtain", "Lean.Parser.Tactic.rcases", "Lean.Parser.Tactic.rcasesPat.clear",
        "Lean.Parser.Tactic.rcasesPat.ignore", "Lean.Parser.Tactic.rcasesPat.one", "Lean.Parser.Tactic.rcasesPat.tuple",
        "Lean.Parser.Tactic.rcasesPatLo", "Lean.Parser.Tactic.rcasesPatMed",
        "Lean.Parser.Tactic.subst", "Lean.Parser.Tactic.substVars", "Lean.Parser.Tactic.unfold",
        "Lean.Parser.Tactic.rwSeq", "Lean.Parser.Tactic.rwRule", "Lean.Parser.Tactic.rwRuleSeq", "Lean.Parser.Tactic.rwaAt",
        "Lean.Parser.Tactic.simp", "Lean.Parser.Tactic.simpAll", "Lean.Parser.Tactic.dsimp", "Lean.Parser.Tactic.simpa",
        "Lean.Parser.Tactic.simpaArgsRest", "Lean.Parser.Tactic.simpArgs", "Lean.Parser.Tactic.simpLemma",
        "Lean.Parser.Tactic.simpPre", "Lean.Parser.Tactic.discharger", "token.disch",
        "Lean.Parser.Tactic.location", "Lean.Parser.Tactic.locationHyp", "Lean.Parser.Tactic.locationType",
        "Lean.Parser.Tactic.locationWildcard", "token.«⊢»", "token.«→»",
        "Lean.Parser.Tactic.omega", "Lean.Parser.Tactic.tacticBv_omega", "Lean.Parser.Tactic.decide",
        "Lean.Parser.Tactic.grind", "Lean.Parser.Tactic.grindParam", "Lean.Parser.Tactic.grindLemma",
        "Lean.Parser.Attr.grindFwd", "Lean.Parser.Attr.grindMod",
        "Lean.Parser.Tactic.optConfig", "Lean.Parser.Tactic.configItem", "Lean.Parser.Tactic.valConfigItem"],
    "what the parser makes of any of these (lists, groups, numbers, a name's part, an ambiguity elaboration settles)": [
        "null", "group", "choice", "num", "fieldIdx", "hygieneInfo", "patternIgnore"],
}
ATTRIBUTES = {"simp", "reducible", "irreducible"}
OPTIONS = {"maxHeartbeats", "maxRecDepth", "linter.unusedSimpArgs", "linter.unusedVariables"}
# What a tactic's configuration may name (`simp (config := { contextual := true })`): `decide +native`
# and `(config := { native := true })` hand the kernel's check to compiled code.
# A tactic's configuration: `(config := { contextual := true })` (or `false`) written out, a field on
# the list given a literal, and nothing else (`+contextual`'s kind is not in KINDS). Not a name for the whole
# configuration (`(config := c)`, a def of the proof's own that may say `native := true`), nor `{ c with ... }`.
CONFIG = {"contextual"}
CONFIG_VALUES = {"true", "false"}
# (config := { F := V }) as Lean's parser prints it, F and V aside: kind and text, piece by piece
CONFIG_SHAPE = [("atom", "("), ("ident", "config"), ("atom", ":="), ("node", "Lean.Parser.Term.structInst"), ("atom", "{"),
                ("node", "null"), ("node", "Lean.Parser.Term.structInstFields"), ("node", "null"),
                ("node", "Lean.Parser.Term.structInstField"), ("node", "Lean.Parser.Term.structInstLVal"), ("ident", "F"),
                ("node", "null"), ("node", "null"), ("node", "null"), ("node", "null"),
                ("node", "Lean.Parser.Term.structInstFieldDef"), ("atom", ":="), ("node", "null"), ("ident", "V"),
                ("node", "Lean.Parser.Term.optEllipsis"), ("node", "null"), ("node", "null"), ("atom", "}"), ("atom", ")")]
# Names that hand the kernel's check to compiled code, or assume what is not proved: refused as the last
# part of any name. The audit refuses each after Lean, but Lean runs before it: `Lean.ofReduceBool` has
# the kernel run a compiled program as it checks (the fresh review of QUEUE items 89 to 95, 2026-12-18).
NAMES = {"sorryAx", "ofReduceBool", "ofReduceNat", "reduceBool", "reduceNat", "trustCompiler"}

ACCEPTED = {k for kinds in KINDS.values() for k in kinds}


def parsed(program, path):
    """The pieces Parse.lean prints of `path`, each a list [what, line, text, depth]."""
    r = subprocess.run([program, path] + LIBRARY, capture_output=True, text=True)
    if r.returncode != 0:
        raise SystemExit("allowlist: cannot start: %s %s: %s" % (program, path, r.stderr[-300:]))
    return [json.loads(l) for l in r.stdout.split("\n") if l]


def under(pieces, i):
    """The pieces of the node at i: those after it deeper than it, to its command's end."""
    out = []
    for p in pieces[i + 1:]:
        if p[0] not in ("node", "atom", "ident") or p[3] <= pieces[i][3]:
            break
        out.append(p)
    return out


# --sorry (lean.sh --draft: draft.py's tries and check.sh, never prove.sh): a statement left as `sorry`, which
# Lean then accepts with sorryAx under it; the audit refuses sorryAx in what prove.sh checks, and a draft gives no verdict.
SORRY = {"Lean.Parser.Tactic.tacticSorry", "Lean.Parser.Term.sorry"}


def check(pieces, any_import, exists, sorry=False):
    """The refusals of one proof file, as (line, why), from what Parse.lean printed of it."""
    found = []
    for i, (what, line, text, depth) in enumerate(pieces):
        if what == "error":
            found.append((line, "Lean's parser does not read it as Lean would: %s" % text))
        elif what == "command" and text not in COMMANDS:
            found.append((line, "`%s`: a command a proof may not hold (COMMANDS)" % text))
        elif what == "node" and text not in ACCEPTED and not (sorry and text in SORRY):
            found.append((line, "`%s`: syntax a proof may not hold (KINDS)" % text))
        elif what == "ident" and text.split(".")[-1] in NAMES:
            found.append((line, "`%s`: a name that hands the kernel's check to compiled code, or assumes (NAMES)" % text))
        if what != "node":
            continue
        inside = under(pieces, i)
        names = [p[2] for p in inside if p[0] == "ident"]
        if text in ("Lean.Parser.Attr.simple", "Lean.Parser.Command.eraseAttr") and (len(names) != 1 or names[0] not in ATTRIBUTES):
            found.append((line, "an attribute not on the list (%s): %s" % (", ".join(sorted(ATTRIBUTES)), " ".join(names))))
        elif text == "Lean.Parser.Command.set_option":
            value = [p for p in inside if p[0] != "ident" and p[2] != "set_option"]
            if len(names) != 1 or names[0] not in OPTIONS or not all(p[2] in ("null", "num", "true", "false") or p[2].isdigit() for p in value):
                found.append((line, "a set_option not on the list (%s): %s" % (", ".join(sorted(OPTIONS)), " ".join(p[2] for p in inside))))
        elif text == "Lean.Parser.Tactic.valConfigItem":
            shape = [(p[0], p[2]) for p in inside]
            fv = [p[2] for p in inside if p[0] == "ident"][1:]
            if len(fv) != 2 or fv[0] not in CONFIG or fv[1] not in CONFIG_VALUES or \
                    [(k, "F" if (k, t) == ("ident", fv[0]) else "V" if (k, t) == ("ident", fv[1]) else t) for k, t in shape] != CONFIG_SHAPE:
                found.append((line, "a tactic's configuration not in its listed form, (config := { %s := true or false }): %s"
                              % (" or ".join(sorted(CONFIG)), " ".join(p[2] for p in inside))))
        elif text == "Lean.Parser.Module.header":
            for p in inside:
                if p[0] == "atom" and p[2] != "import":
                    found.append((p[1], "`%s`: a header a proof may not have" % p[2]))
                if p[0] == "ident" and not any_import and p[2] not in LIBRARY and not exists(p[2]):
                    found.append((p[1], "import %s: not the prover's library, nor a module another check made (gen/ or proofs/ here)" % p[2]))
    return sorted(set(found))


def table():
    """The lists, as prover/README.md shows them."""
    out = ["| Command (its syntax kind) | Accepted as |", "| --- | --- |"]
    out += ["| `%s` | %s |" % (k, v) for k, v in COMMANDS.items()]
    out += ["", "| Syntax kinds, anywhere in the file | |", "| --- | --- |"]
    out += ["| %s | %s |" % (g, ", ".join("`%s`" % k for k in kinds)) for g, kinds in KINDS.items()]
    out += ["", "| Of a piece | Only |", "| --- | --- |",
            "| an attribute's name | %s |" % ", ".join("`%s`" % a for a in sorted(ATTRIBUTES)),
            "| a `set_option`'s name (its value a number, `true` or `false`) | %s |" % ", ".join("`%s`" % a for a in sorted(OPTIONS)),
            "| a tactic's configuration | %s |" % ", ".join("`(config := { %s := true })`, or `false`" % a for a in sorted(CONFIG)),
            "| an import | the prover's library (%s), or a module another check made (gen/M.lean, proofs/M.lean); under `--of` (prove.sh), one of the classes named alone: the class and those proved before it in the run |" % ", ".join(LIBRARY),
            "| a name: any, but none whose last part is one of these | %s |" % ", ".join("`%s`" % a for a in sorted(NAMES))]
    return "\n".join(out) + "\n"


def main(argv):
    if argv == ["--table"]:
        sys.stdout.write(table())
        return 0
    program, any_import, files, of, sorry = None, False, [], None, False
    i = 0
    while i < len(argv):
        if argv[i] == "--parse":
            program = argv[i + 1]
            i += 2
        elif argv[i] == "--any-import":
            any_import, i = True, i + 1
        elif argv[i] == "--sorry":
            sorry, i = True, i + 1
        elif argv[i] == "--of":
            of, i = [n for n in argv[i + 1].split(",") if n], i + 2
        else:
            files.append(argv[i])
            i += 1
    if not program or not files:
        print("allowlist: cannot start: give --parse PROGRAM (Parse.lean compiled) and the proof files", file=sys.stderr)
        return 2

    # Lean's own modules (Init, Lean, Std, Lake, ...): a file of proofs/ or gen/ named as one is not what Lean
    # imports by the name (the review of QUEUE 104, 6: an empty proofs/Lean.lean let `import Lean` pass)
    # (LEAN_SYSROOT: Lean's own directory, `lean --print-prefix`, as prove.sh gives it; without it, no import
    # but the library's is accepted)
    sysroot = os.environ.get("LEAN_SYSROOT")
    leans = os.path.join(sysroot, "lib", "lean") if sysroot else None

    def exists(m):
        root = m.split(".")[0]
        if leans is None or not os.path.isdir(leans) or os.path.exists(os.path.join(leans, root + ".olean")) \
                or os.path.isdir(os.path.join(leans, root)):
            return False
        if of is not None and not any(m == n + s for n in of for s in MODULE_OF):
            return False
        rel = m.replace(".", "/") + ".lean"
        return os.path.isfile(os.path.join("gen", rel)) or os.path.isfile(os.path.join("proofs", rel))

    bad = 0
    for path in files:
        try:
            open(path, "rb").read().decode("utf-8")
        except (OSError, UnicodeDecodeError) as e:
            print("%s:1: refused: %s" % (path, "not UTF-8" if isinstance(e, UnicodeDecodeError) else "cannot be read"))
            bad += 1
            continue
        for n, why in check(parsed(program, path), any_import, exists, sorry):
            print("%s:%d: refused: %s" % (path, n, why))
            bad += 1
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
