#!/usr/bin/env python3
"""
laws.py -- a domain's laws (issue #7, step 2; queue item 46).

A domain with laws (a line "laws" in its from/ file) is seen by its users through them alone:
its ABI over a state `S` no user sees, and what it owes and claims, said of that ABI. The writers
name a domain by one function (cxxtypes.dom_op, dom_type): its model's, or, where cxxtypes.NAMING
says, its ABI's. So the laws are written by the same writers as what is owed, from the same tree,
and nothing here reads Lean back to rewrite it.

prooc.py, given --laws-self, writes with what is owed (emit, below):
  D.abi              D's ABI in neutral words, one line an operation: what a user's key is made of
  DInstance.lean     the model as an `ABI`: the real thing, plugged in once
claims.py, given --laws-self, writes DLaws.claims.part: D's claims, said of `S`, as JSON (each one's
name, what it says, and its statement), so that nothing here reads Lean back (docs/QUEUE.md item 62).

    python3 laws.py --domain D [--claims FILE] [-o gen]
        after both: DLaws.lean, DLawsOwed.lean, DLawsProof.lean, from D's tree (gen/D.tree); and,
        given --claims (D's claims file, which must be there), its claims from gen/DLaws.claims.part.
        Without --claims D has none, whatever part an earlier claims file left in gen/.

DLawsOwed.lean says that D's model keeps D's laws; DLawsProof.lean proves it from D's own proofs,
each law being one of D's own statements read of the model. It is generated, and checked by Lean and
audited as any proof is.
"""
import argparse
import json
import os
import re
import sys

from cxxtypes import abi_names, given_args, laws_binders, lean_name, naming, result_type, seen_by_laws, state_kind, tree_naming
import treefile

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
    if t.endswith("_S"):        # (a value of another domain, lent: by that domain's name)
        return "lent %s" % t[:-2]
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
    methods. `fields`: what is owed (owed.Fields), whose NAME_safe gives each one's binders, of a
    method that is one call (no fuel), of no class template, given only the invariant and what it
    expects. [(name, the law's lines, the getters it names)]"""
    from model import Writer
    d, out = k.name, []
    for m, w in [(c, Writer(k, in_ctor=True)) for c in k.ctors if c is not None and c.pre] + \
                [(m, Writer(k, method=m, plain=True)) for m in k.public if m.pre]:
        name = m.name
        safe = fields.said.get("%s_safe" % name)
        inv = "(%s.ABI.Inv (S := S)) me" % d
        if safe is None or safe.binders is None or safe.pre is None or safe.hyps not in ([safe.pre], [inv, safe.pre]) \
                or not safe.pre.startswith("(%s.ABI.%s_pre (S := S))" % (d, name)):
            raise SystemExit("laws: %s: no %s_safe to say %s_pre by (the generator's fault)" % (d, name, name))
        binders, inv, applied = safe.binders.strip(), "%s → " % inv if safe.hyps[0] == inv else "", safe.pre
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
    alone. The law's binders and hypotheses are those of M_inv (owed.py). [(name, the law's lines,
    the operations it names, in order)]"""
    from cxx import Block, Name, Set, Skip
    from model import Writer
    from reader import can_fail, getter_value
    d, out = k.name, []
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
        owed = fields.said.get("%s_inv" % m.name)       # (of a class template's, its invariant is of its parameters: none)
        if owed is None or owed.goal != "(%s.ABI.Inv (S := S)) me'" % d:
            continue
        inv = (owed.binders.strip(), " → ".join(owed.hyps))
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
            for u in reversed(list(dict.fromkeys(used))):     # (each getter it names, in order, before the one it says)
                said = "∃ g_%s, (%s.ABI.%s (S := S)) me = some (me, g_%s) ∧ %s" % (u, d, lean_name(u), u, said)
            used = list(dict.fromkeys(used))
            ops = list(dict.fromkeys(([lean_name(m.name + "_pre")] if m.pre else []) + [lean_name(m.name)] +
                                     [lean_name(u) for u in used] + [lean_name(g)]))
            out.append(("after_%s_%s" % (m.name, g),
                        ["  /-- What `%s` gives after `%s`, said by %s's ABI. -/" % (g, m.name, d),
                         "  after_%s_%s : ∀ %s, %s → %s" % (m.name, g, inv[0], inv[1], said)], ops))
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
    """What the laws cannot say yet. A domain whose ABI is lent another domain's value to read (a
    `const U&` of a public method) has laws: its ABI is over its own state and a state of U, and its
    laws speak of that value by U's own ABI, of every state of U (who keeps U's laws is the user's to
    hold: it sees U through them). Refused: a value of another domain given (a result) or taken by a
    constructor; one of a domain it does not see through its laws (a member of its own domain: its
    laws would name that one's model); and a class template so lent."""
    from cxxtypes import ClassT
    for m in list(k.public) + [c for c in k.ctors if c is not None] + list(k.factories):
        if isinstance(getattr(m, "result", None), ClassT) or (m not in k.public and any(isinstance(t, ClassT) for _, t in m.params)):
            raise SystemExit("laws: REFUSED: %s: its ABI gives another domain's value, or a constructor takes one (`%s`): a value given for good is not read yet" % (k.name, m.name))
    def dom(q):     # (the domain a C++ name is of: its namespaces, up to an `imp`; prove.sh's domain_of)
        spaces = q.split("::")[:-1]
        return "::".join(spaces[:spaces.index("imp")] if "imp" in spaces else spaces)
    for u in abi_names(k):
        if u not in k.seen_by_laws and dom(k.qual) and dom(k.uses[u].qual) == dom(k.qual):
            raise SystemExit("laws: REFUSED: %s: its ABI is lent a value of %s, a member of its own domain: its laws would name that one's model (not yet)" % (k.name, u))
        if u not in k.seen_by_laws:     # (prove.sh says the same of any use of it, after the class is read: said here first)
            raise SystemExit("laws: REFUSED: %s: it uses %s, of another domain, which states no laws: nothing of %s may be seen from outside it (and its ABI is lent a value of %s)" % (k.name, u, u, u))
        if k.generic:
            raise SystemExit("laws: REFUSED: %s: a class template whose ABI is lent a value of %s (not yet)" % (k.name, u))


def own_naming(k):
    """naming()'s arguments for k's own laws: k by the state `S`, and each domain its ABI is lent a
    value of by a state of its own (`U_S`); what k uses inside is not there."""
    return dict(tree_naming(k, by_laws=False), laws=dict({u: "%s_S" % u for u in abi_names(k)}, **{k.name: "S"}), seen={}, over={})


def law_fields(k, owed_fields):
    """D's laws: the fields of `D.Laws S`, as lines, and each one's name and how DLawsProof proves it,
    in order: None, as D's own statement of that name (DProof); else the proof. `owed_fields`: owed.py's."""
    d = k.name
    # (its laws are of its ABI alone: what it uses inside is not there)
    with naming(**own_naming(k)):
        fields = owed_fields(k)
    laws = [(n, None) for n in fields.said]
    pres = pre_laws(k, fields)
    inv = inv_law(k)
    laws += [("Inv_is", "fun _ => Iff.rfl")] if inv else []     # (the invariant, each array read as what lends it: so by definition)
    fields += inv
    for name, lines, got in pres:      # (D's own condition, by unfolding the model and each getter it names)
        fields += lines
        ops = [name + "_pre"] + [lean_name(g) for g in got]
        laws.append((name + "_pre_is", "by intros; first | exact Iff.rfl | (simp only [%s]; simp [%s])" % (
            ", ".join("%s.ABI.%s" % (d, o) for o in ops), ", ".join("%s.%s" % (d, o) for o in ops))))
    for name, lines, ops in post_laws(k, fields):      # (the method and the getters, unfolded)
        fields += lines
        laws.append((name, "by intros; simp only [%s] at *; simp_all [%s] <;> (subst_vars; simp_all)" % (
            ", ".join("%s.ABI.%s" % (d, o) for o in ops), ", ".join("%s.%s" % (d, o) for o in ops))))
    if k.is_function:       # a call of a function is handed its storage (`raw`): what its constructor makes
        fields += ["  /-- A function's storage is what its constructor makes: what each call of it is handed. -/",
                   "  new_raw : (%s.ABI.new (S := S)) = some (%s.ABI.raw (S := S))" % (d, d)]
        laws.append(("new_raw", "rfl"))      # (so of its model by definition: its constructor makes `raw` and nothing else)
    return list(fields), laws


def emit(k, owed_fields):
    """D.abi and DInstance.lean, as [(file name, text)]. `owed_fields`: owed.py's,
    called here with D seen by its laws (cxxtypes.naming, laws = {D: "S"}). Called inside the
    comparison's naming (prooc.py), as the rest is written of D's model."""
    refuse_unless_alone(k)
    d = k.name
    lent = abi_names(k)     # the domains its ABI is lent values of: its ABI and laws are over a state of each
    with naming(**own_naming(k)):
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
    fields, _ = law_fields(k, owed_fields)
    part = ["import Prooc"] + ["import %sLaws" % u for u in lent] + ["",
            "/-! GENERATED by prover/laws.py, with what is owed (prover/owed.py) and claimed (prover/claims.py). Do not edit.",
            "%s's LAWS: its ABI as operations on a state no user sees (`S`), and what it owes and claims, said" % d,
            "of that ABI alone. A user's proof imports this, and never %s's model; that the model keeps these" % d,
            "is proved once (%sLawsProof). -/" % d, "",
            "namespace %s" % d, "",
            "/-- %s's ABI over a state `S`: the invariant, and each constructor and method, as its model has it. -/" % d,
            # (a state of each domain it is lent values of: found from S, so an operation is named by S alone)
            "class ABI (S : %s)%s where" % (kind, "".join(" (%s_S : outParam Type)" % u for u in lent)),
            "  Inv : %s%s → Prop" % (head(k), S),
            "  /-- Whether the invariant holds can be asked: a container's invariant includes it. -/",
            "  decInv : %s(s : %s) → Decidable (Inv%s s)" % (head(k), S, "".join(" " + v for v in k.generic[1]) if k.generic else "")]
    for name, ins, out in ops:
        part.append("  %s : %s%s%s" % (lean_name(name), head(k), "".join("%s → " % t for t in ins), out))
    part += ["", "attribute [instance] ABI.decInv", "",
             "/-- What %s owes, and what it claims: of every `S` with these operations. -/" % d,
             "class Laws (S : %s)%s [ABI S%s] : Prop where" % (kind, "".join(" (%s_S : Type)" % u for u in lent) + "".join(" [%s.ABI %s_S]" % (u, u) for u in lent),
                                                               "".join(" %s_S" % u for u in lent))] + fields
    used = list(k.seen_by_laws)       # what it sees through their laws: its model, plugged in, is over their models
    inst = ["import %sModel" % d, "import %sLaws" % d] + ["import %sInstance" % u for u in used] + ["",
            "/-! GENERATED by prover/laws.py. Do not edit. %s's model, as %s's ABI: the real thing, plugged in once. -/" % (d, d), "",
            "instance %s.modelABI : %s.ABI %s%s where" % (d, d, d, "".join(" " + u for u in lent)),
            "  Inv := %s.Inv%s" % (d, given_args(d)), "  decInv := fun _ => inferInstance"] + [
            "  %s := %s" % (lean_name(name), "fun me => me.%s" % lean_name(k.gives[name]) if name in k.gives
                            else "%s.%s%s" % (d, lean_name(name), given_args(d))) for name, _, _ in operations(k)]
    if any("Network." in line for line in part):      # (a term in its ABI: the law file names Network.Term, QUEUE 137)
        part.insert(1, "import Network")
    return [(d + ".abi", "\n".join(abi) + "\n"), (d + "Instance.lean", "\n".join(inst) + "\n")], "\n".join(part) + "\n"


def domain(d, out, claims=None):
    """DLaws.lean from what it is made of; DLawsOwed.lean; DLawsProof.lean, each law one of D's
    statements. What D's laws are, it reads from D's tree (gen/D.tree), as emit wrote them from it;
    D's claims, from what claims.py wrote of them (gen/DLaws.claims.part), when `claims`, D's claims
    file, is given: whether D has claims is its source's to say, not what gen/ happens to hold."""
    from owed import owed_fields
    g = lambda f: os.path.join(out, f)
    k = treefile.read(open(g("%s.tree" % d), encoding="utf-8").read())
    with naming(**tree_naming(k, by_laws=False)):      # (as prooc.py writes them: laws.emit)
        part = emit(k, owed_fields)[1]
        _, laws = law_fields(k, owed_fields)
        ops = operations(k)
    claimed = None
    if claims is not None:
        if not os.path.exists(claims):
            sys.exit("laws: REFUSED: %s: no claims file %s" % (d, claims))
        if not os.path.exists(g("%sLaws.claims.part" % d)):
            sys.exit("laws: REFUSED: %s: %s has not been read (no %sLaws.claims.part: claims.py writes it)" % (d, claims, d))
        claimed = json.load(open(g("%sLaws.claims.part" % d), encoding="utf-8"))
    lent = abi_names(k)
    lent_s = "".join(" %s_S" % u for u in lent)     # (the states its ABI is over beside its own, as it is applied)
    names = [n for n, _ in laws]
    if set(names) & {c["name"] for c in claimed or []}:
        sys.exit("laws: REFUSED: %s: a claim and an owed statement of one name" % d)
    claims = "" if claimed is None else "\n".join(x for c in claimed for x in ("  /-- claimed: %s. -/" % c["what"], "  %s : %s" % (c["name"], c["text"]))) + "\n"
    vocabulary = getattr(k, "vocabulary", False)
    if vocabulary:      # (it has no model: said so where the text above says its model keeps these)
        part = part.replace("A user's proof imports this, and never %s's model; that the model keeps these\nis proved once (%sLawsProof)." % (d, d),
                            "%s is a VOCABULARY: it has no code and no model. A domain written over it is proved of these alone,\n"
                            "and each class that fits proves them of itself (prover/fits.py)." % d)
    open(g("%sLaws.lean" % d), "w").write(part + claims + "\nend %s\n" % d)
    # (said for prove.sh, which reads no Lean: the ABI's two, each operation, each law, each claim)
    print("laws: %s: %d laws and operations" % (d, 2 + len(ops) + len(laws) + len(claimed or [])))
    if vocabulary:
        # A vocabulary (REQ19/DOM-5, point 5): nothing is owed of it, there being no model to keep its laws. Its
        # ABI in neutral words is written here, as prooc.py writes a class's.
        with naming(**tree_naming(k, by_laws=False)):
            open(g("%s.abi" % d), "w").write(emit(k, owed_fields)[0][0][1])
        return
    # What D sees through their laws (its Owed is of every state of each that keeps them, owed.emit_owed).
    with naming(**tree_naming(k, by_laws=True)):
        us = seen_by_laws(k.uses, k.name)
        over = given_args(d)        # (each such state handed on: ` (U_S := U_S)`)
        from cxxtypes import over_states
        abis = " ".join("(%s_S : %s) [%s.ABI %s_S%s]" % (u, state_kind(u), u, u, over_states(u)) for u in us)
        keeping = laws_binders(us)
    at = lambda proof: "(%s %s)" % (proof, " ".join("%s_S" % u for u in us)) if us else proof
    proofs = ["%s := %s" % (n, proof or "%s.%s" % (at("%s.Proof.owed" % d), n)) for n, proof in laws]
    proofs += ["%s := %s.%s" % (c["name"], at("%sClaims.Proof.owed" % d), c["name"]) for c in claimed or []]
    if us:
        # D uses other domains, each seen through its laws alone: that D's model keeps D's laws is owed, and proved,
        # of every state of each that keeps its laws, as all else of D is, and never of that domain's model (until
        # 2026-12-30 it was said of their models, DInstance, and proved by their own proofs: the one place a proof
        # of D's took what is inside another domain; CLAUDE.md, *The unit is the domain*). DInstance, D's model over
        # their models, is what the comparison runs, and no proof imports it.
        open(g("%sLawsOwed.lean" % d), "w").write("\n".join([
            "import %sModel" % d, "import %sLaws" % d, "",
            "/-! GENERATED by prover/laws.py. Do not edit. WHAT MUST BE PROVEN: that %s's model keeps %s's laws, over every" % (d, d),
            "state of %s that keeps that domain's laws: what %s sees of it, and never its model. -/" % (" and of ".join(us), d), "",
            "/-- %s's model as %s's ABI, over a state of each domain it uses. -/" % (d, d),
            "@[reducible] def %sLaws.over %s : %s.ABI %s%s where" % (d, abis, d, d, lent_s),
            "  Inv := %s.Inv%s" % (d, over), "  decInv := fun _ => inferInstance"] + [
            "  %s := %s" % (lean_name(name), "fun me => me.%s" % lean_name(k.gives[name]) if name in k.gives
                            else "%s.%s%s" % (d, lean_name(name), over)) for name, _, _ in ops] + ["",
            "def %sLaws.Owed : Prop := ∀ %s, @%s.Laws %s%s%s (%sLaws.over %s)" % (d, keeping, d, d, lent_s, " inferInstance" * len(lent), d, " ".join("%s_S" % u for u in us)), ""]))
        P = ["import %sLawsOwed" % d, "import %sProof" % d] + (["import %sClaimsProof" % d] if claimed else []) + ["",
             "/-! GENERATED by prover/laws.py. Each law is one of %s's own statements, read of its model: proved" % d,
             "there, and so here. Trusted for nothing: checked by Lean and audited. -/", "",
             "theorem %sLaws.Proof.owed : %sLaws.Owed := fun %s =>" % (d, d, " ".join("%s_S _ _" % u for u in us)),
             "  letI : %s.ABI %s%s := %sLaws.over %s; {" % (d, d, lent_s, d, " ".join("%s_S" % u for u in us)),
             ",\n".join("  " + p for p in proofs) + " }"]
        open(g("%sLawsProof.lean" % d), "w").write("\n".join(P) + "\n")
        return
    open(g("%sLawsOwed.lean" % d), "w").write("\n".join([
        "import %sInstance" % d, "",
        "/-! GENERATED by prover/laws.py. Do not edit. WHAT MUST BE PROVEN: that %s's model keeps %s's laws. -/" % (d, d), "",
        "def %sLaws.Owed : Prop := %s.Laws %s" % (d, d, d), ""]))
    P = ["import %sLawsOwed" % d, "import %sProof" % d] + (["import %sClaimsProof" % d] if claimed else []) + ["",
         "/-! GENERATED by prover/laws.py. Each law is one of %s's own statements, read of its model: proved" % d,
         "there, and so here. Trusted for nothing: checked by Lean and audited. -/", "",
         "theorem %sLaws.Proof.owed : %sLaws.Owed where" % (d, d)]
    P += ["  " + p for p in proofs]
    open(g("%sLawsProof.lean" % d), "w").write("\n".join(P) + "\n")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--domain", required=True)
    ap.add_argument("--claims", metavar="FILE", help="the domain's claims file: its claims are among its laws")
    ap.add_argument("-o", "--out", default="gen")
    a = ap.parse_args()
    domain(a.domain, a.out, a.claims)
    return 0


if __name__ == "__main__":
    sys.exit(main())
