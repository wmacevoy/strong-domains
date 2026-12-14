#!/usr/bin/env python3
"""
laws.py -- a domain's laws (issue #7, step 2; queue item 46).

A domain with laws (a line "laws" in its from/ file) is seen by its users through them alone:
its ABI over a state `S` no user sees, and what it owes and claims, said of that ABI. The writers
name a domain by one function (cxxtypes.dom_op, dom_type): its model's, or, where OPTIONS["laws"]
says, its ABI's. So the laws are written by the same writers as what is owed, from the same tree,
and nothing here reads Lean back to rewrite it.

prooc.py, given --laws-self, writes with what is owed (emit, below):
  D.abi              D's ABI in neutral words, one line an operation: what a user's key is made of
  DLaws.owed.part    `D.ABI S`, and the head of `D.Laws S` with what D owes, said of `S`
  DInstance.lean     the model as an `ABI`: the real thing, plugged in once
claims.py, given --laws-self, writes DLaws.claims.part: D's claims, said of `S`.

    python3 laws.py --domain D [-o gen]     after both: DLaws.lean, DLawsOwed.lean, DLawsProof.lean

DLawsOwed.lean says that D's model keeps D's laws; DLawsProof.lean proves it from D's own proofs,
each law being one of D's own statements read of the model. It is generated, and checked by Lean and
audited as any proof is.
"""
import argparse
import os
import re
import sys

from cxxtypes import OPTIONS, given_args, lean_name, result_type

NEUTRAL = {"Unit": "void", "Prooc.Bytes": "window u8[]"}


def neutral(t):
    """A Lean type, in the ABI's neutral words: `u32`, `window u8[]`, ... and `throws`."""
    t = t.strip()
    while t.startswith("(") and t.endswith(")"):
        t = t[1:-1].strip()
    if t.startswith("Prooc.Outcome"):
        return neutral(t[len("Prooc.Outcome"):]) + " throws"
    m = re.fullmatch(r"BitVec (\d+)", t)
    if m:
        return "u%s" % m.group(1)
    if " × " in t:
        return "(%s)" % ", ".join(neutral(x) for x in t.split(" × "))
    return NEUTRAL.get(t, t)


def state(k):
    """The state, as the ABI's operations name it: `S`; of a class template, `(S T)`."""
    return "(S %s)" % k.generic[0] if k.generic else "S"


def head(k):
    """What each operation of a class template is of, before its arguments: every type T whose values
    compare, and every value of its parameters, as the model's binders (k.tb) say. Else nothing."""
    if not k.generic:
        return ""
    t = k.generic[0]
    return "{%s : Type} → [LE %s] → [DecidableLE %s] → [Inhabited %s] → " % (t, t, t, t) + "".join("(%s : %s) → " % (v, t) for v in k.generic[1])


def operations(k):
    """Each operation of k's ABI, as its model has it: (name, the Lean type of each argument, the
    state as `state(k)`, and of what it gives back), constructors first. A function's `raw`, its
    storage, is one too: what a call of a function is handed as its state. What one expects of its
    caller (`NAME_pre`, a Prop) is one: its user owes it, and so must be able to say it."""
    S = state(k)
    ops = [("raw", [], S)]      # (storage before a constructor has run: what a container's own raw holds of a part)
    for c in k.ctors or ([] if k.only else [None]):
        params = [t.lean() for _, t in (c.params if c else [])]
        if c is not None and c.pre:
            ops.append((c.name + "_pre", params, "Prop"))
        ops.append((c.name if c else "new", params, "Option (Prooc.Outcome %s)" % S if c is not None and c.throws else "Option %s" % S))
    for c in k.factories:
        ops.append(("checked", [t.lean() for _, t in c.params], "Option (Prooc.Outcome %s)" % S))
    for m in k.public:
        world = ["Nat → BitVec 64"] if getattr(m, "world", False) else []
        ins = [S] + world + [t.lean() for _, t in m.params]
        if m.pre:
            ops.append((m.name + "_pre", ins, "Prop"))
        ops.append((m.name, (["Nat"] if m.fuel else []) + ins, "Option (%s × %s)" % (S, result_type(m))))
    return ops


def refuse_unless_alone(k):
    """What the laws cannot say yet: of a domain whose ABI takes another domain's values (its laws
    would name that one's state). One that uses another inside, as a local or a part, has laws: its
    ABI is over its own state alone, and its model, plugged in, is over the other's model."""
    from cxxtypes import ClassT
    for m in list(k.public) + [c for c in k.ctors if c is not None] + list(k.factories):
        if any(isinstance(t, ClassT) for _, t in m.params) or isinstance(getattr(m, "result", None), ClassT):
            raise SystemExit("laws: REFUSED: %s: its ABI takes or gives another domain's value (`%s`): its laws would name that one's state (not yet)" % (k.name, m.name))


def emit(k, owed_fields):
    """D.abi, DLaws.owed.part and DInstance.lean, as [(file name, text)]. `owed_fields`: owed.py's,
    called here with D seen by its laws (OPTIONS["laws"] = {D: "S"})."""
    refuse_unless_alone(k)
    d = k.name
    ops = operations(k)
    kind = "Type → Type" if k.generic else "Type"     # (of a class template, a state of each type)
    abi = ["# %s's ABI, in neutral words (GENERATED by prover/laws.py). A user is keyed on this and on" % d,
           "# %sLaws.lean, never on %s's code (queue item 49)." % (d, d)]
    S = state(k)
    for name, ins, out in ops:
        if name == "raw":
            continue
        args = ", ".join(neutral(t) for t in ins if t not in (S, "Nat"))
        gives = "bool" if out == "Prop" else out[len("Option "):]      # (NAME_pre: whether what it expects is so)
        gives = d if gives == S else "%s throws" % d if gives == "(Prooc.Outcome %s)" % S else neutral(gives.replace("(%s × " % S, "(", 1))
        abi.append("%s.%s(%s) -> %s" % (d, name, args, gives))
    saved, seen = OPTIONS.get("laws", {}), OPTIONS.get("seen", {})
    OPTIONS["laws"], OPTIONS["seen"] = {d: "S"}, {}     # (its laws are of its ABI alone: what it uses inside is not there)
    try:
        fields = owed_fields(k)
    finally:
        OPTIONS["laws"], OPTIONS["seen"] = saved, seen
    part = ["import Prooc", "",
            "/-! GENERATED by prover/laws.py, with what is owed (prover/owed.py) and claimed (prover/claims.py). Do not edit.",
            "%s's LAWS: its ABI as operations on a state no user sees (`S`), and what it owes and claims, said" % d,
            "of that ABI alone. A user's proof imports this, and never %s's model; that the model keeps these" % d,
            "is proved once (%sLawsProof). -/" % d, "",
            "namespace %s" % d, "",
            "/-- %s's ABI over a state `S`: the invariant, and each constructor and method, as its model has it. -/" % d,
            "class ABI (S : %s) where" % kind,
            "  Inv : %s%s → Prop" % (head(k), S),
            "  /-- Whether the invariant holds can be asked: a container's invariant includes it. -/",
            "  decInv : %s(s : %s) → Decidable (Inv%s s)" % (head(k), S, "".join(" " + v for v in k.generic[1]) if k.generic else "")]
    for name, ins, out in ops:
        part.append("  %s : %s%s%s" % (lean_name(name), head(k), "".join("%s → " % t for t in ins), out))
    if k.is_function:       # a call of a function is handed its storage (`raw`): what its constructor makes
        fields += ["  /-- A function's storage is what its constructor makes: what each call of it is handed. -/",
                   "  new_raw : (%s.ABI.new (S := S)) = some (%s.ABI.raw (S := S))" % (d, d)]
    part += ["", "attribute [instance] ABI.decInv", "",
             "/-- What %s owes, and what it claims: of every `S` with these operations. -/" % d,
             "class Laws (S : %s) [ABI S] : Prop where" % kind] + fields
    used = list(seen.get(d, []))       # what it sees through their laws: its model, plugged in, is over their models
    inst = ["import %sModel" % d, "import %sLaws" % d] + ["import %sInstance" % u for u in used] + ["",
            "/-! GENERATED by prover/laws.py. Do not edit. %s's model, as %s's ABI: the real thing, plugged in once. -/" % (d, d), "",
            "instance : %s.ABI %s where" % (d, d),
            "  Inv := %s.Inv%s" % (d, given_args(d)), "  decInv := fun _ => inferInstance"] + [
            "  %s := %s.%s%s" % (lean_name(name), d, lean_name(name), given_args(d)) for name, _, _ in ops]
    return [(d + ".abi", "\n".join(abi) + "\n"), (d + "Laws.owed.part", "\n".join(part) + "\n"),
            (d + "Instance.lean", "\n".join(inst) + "\n")]


def field_names(text):
    return re.findall(r"^  (\w+) : ", text, re.M)


def domain(d, out):
    """DLaws.lean from its two parts; DLawsOwed.lean; DLawsProof.lean, each law one of D's statements."""
    g = lambda f: os.path.join(out, f)
    owed = open(g("%sLaws.owed.part" % d)).read()
    claims = open(g("%sLaws.claims.part" % d)).read() if os.path.exists(g("%sLaws.claims.part" % d)) else ""
    names, claimed = field_names(owed.split("class Laws", 1)[1]), field_names(claims)
    if set(names) & set(claimed):
        sys.exit("laws: REFUSED: %s: a claim and an owed statement of one name" % d)
    open(g("%sLaws.lean" % d), "w").write(owed + claims + "\nend %s\n" % d)
    open(g("%sLawsOwed.lean" % d), "w").write("\n".join([
        "import %sInstance" % d, "",
        "/-! GENERATED by prover/laws.py. Do not edit. WHAT MUST BE PROVEN: that %s's model keeps %s's laws. -/" % (d, d), "",
        "def %sLaws.Owed : Prop := %s.Laws %s" % (d, d, d), ""]))
    # What D sees through their laws (its Owed is of every state of each that keeps them): here, each
    # one's model, which keeps its laws (ULawsProof).
    given = re.search(r"^structure %s\.Owed\.Given ([^\n]*) : Prop where$" % re.escape(d), open(g("%sOwed.lean" % d)).read(), re.M)
    us = re.findall(r"\((\w+)_S : [^)]+\)", given.group(1)) if given else []
    P = ["import %sLawsOwed" % d, "import %sProof" % d] + (["import %sClaimsProof" % d] if claimed else []) + [
         "import %sLawsProof" % u for u in us] + ["",
         "/-! GENERATED by prover/laws.py. Each law is one of %s's own statements, read of its model: proved" % d,
         "there, and so here. Trusted for nothing: checked by Lean and audited. -/", ""] + [
         "instance : %s.Laws %s := %sLaws.Proof.owed" % (u, u, u) for u in us] + (["" ] if us else []) + [
         "theorem %sLaws.Proof.owed : %sLaws.Owed where" % (d, d)]
    at = lambda proof: "(%s %s)" % (proof, " ".join(us)) if us else proof
    # (new_raw, a function's, is so of its model by definition: its constructor makes `raw` and nothing else)
    P += ["  %s := %s" % (n, "rfl" if n == "new_raw" else "%s.%s" % (at("%s.Proof.owed" % d), n)) for n in names]
    P += ["  %s := %s.%s" % (n, at("%sClaims.Proof.owed" % d), n) for n in claimed]
    open(g("%sLawsProof.lean" % d), "w").write("\n".join(P) + "\n")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--domain", required=True)
    ap.add_argument("-o", "--out", default="gen")
    a = ap.parse_args()
    domain(a.domain, a.out)
    return 0


if __name__ == "__main__":
    sys.exit(main())
