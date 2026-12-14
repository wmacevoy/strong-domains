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
    for g, f in k.gives.items():        # a lent view of its bytes, by a const method: the array, as it is
        field = next(x for x in k.fields if x.name == f)
        ops.append((g, [S], "Vector (BitVec %d) %d" % (field.type.width, field.count)))
    for m in k.public:
        world = ["Nat → BitVec 64"] if getattr(m, "world", False) else []
        ins = [S] + world + [t.lean() for _, t in m.params]
        if m.pre:
            ops.append((m.name + "_pre", ins, "Prop"))
        ops.append((m.name, (["Nat"] if m.fuel else []) + ins, "Option (%s × %s)" % (S, result_type(m))))
    return ops


def pre_laws(k, fields):
    """What each operation expects of its caller (`NAME_pre`), said by D's ABI: a law
    `NAME_pre_is : ∀ ..., NAME_pre ... ↔ condition`, so that a user can show it has kept it. The
    condition is the one D's code says, written of `S`: a getter it calls (a const method that takes
    nothing and is `return value;` alone, reader.getter_value) as what that getter gives. One that
    reads D's state any other way cannot be said by the ABI: refused, to be written with D's own
    methods. `fields`: what is owed (owed.py), whose NAME_safe gives each one's binders. [(name,
    the law's lines, the getters it names)]"""
    from model import Writer
    d, out = k.name, []
    owed = "\n".join(fields)
    for m, w in [(c, Writer(k, in_ctor=True)) for c in k.ctors if c is not None and c.pre] + \
                [(m, Writer(k, method=m, plain=True)) for m in k.public if m.pre]:
        name = m.name
        safe = re.search(r"^  %s_safe : ∀ (.*?), ((?:\(%s\.ABI\.Inv \(S := S\)\) me → )?)(\(%s\.ABI\.%s_pre \(S := S\)\)[^→]*?) → "
                         % (re.escape(name), re.escape(d), re.escape(d), re.escape(name)), owed, re.M)
        if safe is None:
            raise SystemExit("laws: %s: no %s_safe to say %s_pre by (the generator's fault)" % (d, name, name))
        binders, inv, applied = safe.group(1), safe.group(2), safe.group(3).strip()
        got = []
        w.said_by = lambda g: got.append(g) or "g_%s" % g
        cond = " ∧ ".join(w.cond(c)[0] for c in m.pre)
        if re.search(r"\bme\.", cond):
            raise SystemExit("laws: REFUSED: %s: what `%s` expects (%s) reads its state, which no user sees: say it with "
                             "%s's own methods, a getter (`pre( n <= level() )`)" % (d, name, cond, d))
        got = list(dict.fromkeys(got))
        for g in reversed(got):
            cond = "∃ g_%s, (%s.ABI.%s (S := S)) me = some (me, g_%s) ∧ %s" % (g, d, lean_name(g), g, cond)
        out.append((name, ["  /-- What `%s` expects of its caller, said by %s's ABI: what a user shows to call it. -/" % (name, d),
                           "  %s_pre_is : ∀ %s, %s(%s ↔ %s)" % (name, binders, inv, applied, cond)], got))
    return out


def post_laws(k, fields):
    """What each method that changes D's state does to what its getters give, said by D's ABI: a
    law `after_M_G` for each such method M and each getter G (a const method that takes nothing and
    is `return value;` alone), that after M, G gives its value with M's assignments put in, each
    field read written as what a getter of the state before gives. So a user whose invariant spans
    what a part's getter gives can show it kept, from the laws alone (Station's `tray.held()` after
    `tray.add( DRIP )`). Of a method that is a sequence of `field = value;` alone, each value one
    that cannot fail; else nothing, as of a getter whose value after reads a field no getter gives
    alone. The law's binders and hypotheses are those of M_inv (owed.py). [the law's lines]"""
    from cxx import Block, Name, Set, Skip
    from model import Writer
    from reader import can_fail, getter_value
    d, owed, out = k.name, "\n".join(fields), []
    getters = [(g.name, getter_value(g)) for g in k.public]
    getters = [(g, v) for g, v in getters if v is not None]
    if not getters:
        return out
    plain = {}      # (a field, by the getter that gives it alone)
    for g, v in getters:
        text = Writer(k, plain=True).expr(v)
        while text.startswith("(") and text.endswith(")"):
            text = text[1:-1]
        if re.fullmatch(r"me\.\w+", text):
            plain.setdefault(text[len("me."):], g)
    for m in k.public:
        body = [s for s in m.body.stmts if not isinstance(s, Skip)] if isinstance(m.body, Block) else None
        if m.const or m.throws or m.ends or getattr(m, "world", False) or m.fuel or not body:
            continue
        if not all(isinstance(s, Set) and isinstance(s.target, Name) and s.target.what == "field"
                   and not can_fail(s.value, True) for s in body):
            continue
        inv = re.search(r"^  %s_inv : ∀ (.*?), (.*) → \(%s\.ABI\.Inv \(S := S\)\) me'$"
                        % (re.escape(m.name), re.escape(d)), owed, re.M)
        if inv is None:
            continue
        w = Writer(k, method=m, plain=True)
        new = {}
        put = lambda text: re.sub(r"\bme\.(\w+)\b", lambda x: new.get(x.group(1), x.group(0)), text)
        for s in body:      # (in order: a value reads what the assignments before it left)
            new[lean_name(s.target.x)] = "(%s)" % put(w.expr(s.value))
        for g, v in getters:
            after = put(Writer(k, plain=True).expr(v))
            if any(f not in plain for f in re.findall(r"\bme\.(\w+)\b", after)):
                continue
            used = []
            after = re.sub(r"\bme\.(\w+)\b", lambda x: used.append(plain[x.group(1)]) or "g_%s" % plain[x.group(1)], after)
            said = "(%s.ABI.%s (S := S)) me' = some (me', %s)" % (d, lean_name(g), after)
            for u in reversed(list(dict.fromkeys(used))):
                said = "∃ g_%s, (%s.ABI.%s (S := S)) me = some (me, g_%s) ∧ %s" % (u, d, lean_name(u), u, said)
            out += ["  /-- What `%s` gives after `%s`, said by %s's ABI. -/" % (g, m.name, d),
                    "  after_%s_%s : ∀ %s, %s → %s" % (m.name, g, inv.group(1), inv.group(2), said)]
    return out


def inv_law(k):
    """D's invariant said by its ABI, where it reads only arrays D lends (a const method that gives
    where one begins, `data()`): `Inv_is`, each such array read as what that method lends. So a user
    that copies the bytes can know what the invariant says of them. Else nothing."""
    from model import Writer
    if k.inv is None or not k.gives:
        return []
    text = Writer(k, plain=True).inv_cond(k.inv)[0]
    for g, f in k.gives.items():
        text = re.sub(r"\bme\.%s\b" % re.escape(lean_name(f)), "(%s.ABI.%s (S := S) me)" % (k.name, lean_name(g)), text)
    if re.search(r"\bme\.", text):
        return []
    return ["  /-- %s's invariant, said by what it lends: what a user that copies those bytes knows of them. -/" % k.name,
            "  Inv_is : ∀ (me : S), ((%s.ABI.Inv (S := S)) me ↔ %s)" % (k.name, text)]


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
        if out.startswith("Vector "):       # (a lent view: its bytes, for the call that asked)
            abi.append("%s.%s() -> lent u8[%s]" % (d, name, out.split()[-1]))
            continue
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
    pres = pre_laws(k, fields)
    fields += inv_law(k)
    for _, lines, _ in pres:
        fields += lines
    fields += post_laws(k, fields)
    if k.is_function:       # a call of a function is handed its storage (`raw`): what its constructor makes
        fields += ["  /-- A function's storage is what its constructor makes: what each call of it is handed. -/",
                   "  new_raw : (%s.ABI.new (S := S)) = some (%s.ABI.raw (S := S))" % (d, d)]
    part += ["", "attribute [instance] ABI.decInv", "",
             "/-- What %s owes, and what it claims: of every `S` with these operations. -/" % d,
             "class Laws (S : %s) [ABI S] : Prop where" % kind] + fields
    used = list(seen.get(d, []))       # what it sees through their laws: its model, plugged in, is over their models
    inst = ["import %sModel" % d, "import %sLaws" % d] + ["import %sInstance" % u for u in used] + ["",
            "/-! GENERATED by prover/laws.py. Do not edit. %s's model, as %s's ABI: the real thing, plugged in once. -/" % (d, d), "",
            "instance %s.modelABI : %s.ABI %s where" % (d, d, d),
            "  Inv := %s.Inv%s" % (d, given_args(d)), "  decInv := fun _ => inferInstance"] + [
            "  %s := %s" % (lean_name(name), "fun me => me.%s" % lean_name(k.gives[name]) if name in k.gives
                            else "%s.%s%s" % (d, lean_name(name), given_args(d))) for name, _, _ in ops]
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
    def law(n):
        if n == "new_raw":
            return "rfl"
        if n == "Inv_is":       # (inv_law: the invariant, each array read as what lends it: so by definition)
            return "fun _ => Iff.rfl"
        if n.startswith("after_"):      # (post_laws: the method and the getters, unfolded)
            text = re.search(r"^  %s : (.*)$" % n, owed, re.M).group(1)
            ops = list(dict.fromkeys(re.findall(r"%s\.ABI\.(\S+) \(S := S\)\)" % re.escape(d), text)))
            ops = [o for o in ops if o != "Inv"]
            return "by intros; simp only [%s] at *; simp_all [%s] <;> (subst_vars; simp_all)" % (
                ", ".join("%s.ABI.%s" % (d, o) for o in ops), ", ".join("%s.%s" % (d, o) for o in ops))
        if n.endswith("_pre_is"):       # (pre_laws: D's own condition, by unfolding the model and each getter it names)
            text = re.search(r"^  %s : (.*)$" % n, owed, re.M).group(1)
            getters = re.findall(r"%s\.ABI\.(\S+) \(S := S\)\) me = some" % re.escape(d), text)
            ops = [n[:-len("_is")]] + getters
            return "by intros; first | exact Iff.rfl | (simp only [%s]; simp [%s])" % (
                ", ".join("%s.ABI.%s" % (d, o) for o in ops), ", ".join("%s.%s" % (d, o) for o in ops))
        return "%s.%s" % (at("%s.Proof.owed" % d), n)
    P += ["  %s := %s" % (n, law(n)) for n in names]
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
