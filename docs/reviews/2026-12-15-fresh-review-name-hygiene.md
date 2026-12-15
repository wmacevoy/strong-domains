# Fresh review of the name hygiene, branch `prover-name-hygiene` at 9904063 (base af61ae0), 2026-12-15

A review by Claude Opus 5.5, a fresh agent given the branch and the two reviews before it, not the
author's reasoning; recorded here by the author. Verdict **HOLD**, on its finding 1.

After it, by the author: **1** fixed, seen red first (test_prooc.py `names: global`, PROVED at 9904063,
refused now): the reader reads a number by name only if the claim itself declares it, checked by USR
(`claims_reader.declare` records each, `number` refuses any other). **2**: the hunt now reads names
from outside the claim (`q::NAME`, each claim of them refused); it still makes no CallDo, AllBytes,
AllOf, CLAIM_OF_EVERY or carried condition naming a body local (Key has none of those), recorded as
its reach. **3** recorded, not changed.

---

The review, as written:

1. **CONFIRMED (soundness): a name declared outside the claim is read by its spelling, so it is bound
to the claim's own name.** In `claims_reader.number`, a `DECL_REF_EXPR` to any `VAR_DECL` that is not
an object becomes `Name(e.spelling, "var")`, including a namespace-scope global, a static member, and
`q::x` or `::x` (Clang's spelling drops the qualifier). `claims.py` writes it as
`self.kept.get(e.x, lean(e.x))`, so in Lean it binds to a loop variable or kept result of the same
spelling. `declare()` sees only names declared in the claim. The claim
`namespace q { const uint64_t x = 0; } CLAIM( glob ) { for ( uint64_t x : all<uint64_t>() ) { HOLDS( x == q::x || x < 1000 || x > 18446744073709550000ull ); } }`
was generated as `glob_loop1 : ∀ (x : BitVec 64), ((((x = x) ∨ (x < 1000#64)) ∨ (x > 18446744073709550000#64)) ∧ True)`;
with `intro x; simp`, `prove.sh Key` said PROVED (run small passed too). In plain C++ at x = 5000 the
HOLDS gives 0. Same root, read not run: `q::z` where a kept `z` is in scope becomes the kept `z'N`;
bounds `all<uint64_t>( q::x, q::x )` inside an outer `x` loop would constrain the outer variable. An
unshadowed global is left unbound and auto-bound as `∀`, failing closed. Fix: refuse a `VAR_DECL`
that is not a loop variable or kept result of this claim, by USR; `exchange_claims.py` already works
this way (USR to a fresh `«·N»`). Add a red case of `q::x`.

2. **CONFIRMED (the hunt cannot reach finding 1):** `hunt_names.py` draws names only from `POOL`,
declared inside the claim. It never makes a global, a qualified name or a static member; a `CallDo`
(lent sequences, its `said` in `around`), `AllBytes`, `AllOf`, a `CLAIM_OF_EVERY`, or a carried
condition naming a body-local. Its own run passes: 240 claims, 55 refused, 185 shown false.

3. **NIT (fails closed):** the new instance check refuses two objects of different template instances
with one spelling, even in sibling blocks where C++ is fine; worth a sentence in the README's refusals.

Checked and found closed: fresh names `stem'N` (the `r2` capture and `k1`/`k11`); fuel fresh in a
`Do`; `asked` binders carried as data; `declare()` refuses shadowing of loop variables, kept results,
objects, `AllOf` variables and generic parameters; `WORDS` adds Lean's words, True/False/some/none/
Prooc/BitVec and the set's domains; model.py's temporaries `«'…»`; `test_prooc.py names` and
`hunt_names.py` pass; the regenerated gen/ diffs are renames only. The whole suite was not run.

verdict: HOLD
