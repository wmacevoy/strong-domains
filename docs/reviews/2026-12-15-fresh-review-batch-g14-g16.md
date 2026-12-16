# Fresh review of the prover batch G14 to G16, branch `prover-batch-g14-g16` at 0ee8235 (2026-12-15)

A review by Claude Opus 5.5 (a fresh agent, given the diff, the gaps and the earlier reviews, not the
author's reasoning), recorded here by the author. Its verdict: **HOLD**, on its finding 1. So the
branch is pushed, not merged: a merge waits on a second review or the owner.

After it, by the author, each seen red first (`test_prooc.py`, `claims_scope_cases`: the generator
before the fix writes the false statements, after it the true ones; no Lean): **1** fixed, a kept
result's Lean name is `x'N` (a `'` no C++ name has) and is read only in the rest of the chain it is
kept in; **2** (on origin/main before this batch) fixed, what follows a loop is said as of the loops
around it, not of that loop's bounds (`claims.after`); the statements of every class's claims that
had a statement after a loop were written again by the judge. Not done: its "set_option autoImplicit
false in every generated Owed" (which would make any unbound name an error, here and in the named
constants of queue item 56's (b)); recommended as the next chore, since it is what let both findings
fail open. **3** (a second `Strong::wipe` declared elsewhere) and **4** (one codec, one wrapper, a K4
only) are recorded, not changed; **5**: the README says that only run small checks zero bytes.

---

The review, as written:

1. CONFIRMED (new in this change, soundness): a kept result's name leaks out of its scope, and a false
claim is PROVED. `claims.py` keeps `self.kept` for the whole claim, with no scoping; a loop's body is
split into its own statement, so a later sibling loop that reads a C++ name `x` gets the Lean name kept
for an earlier `x`; the "fresh" name (`x3`) can also collide with a C++ identifier. Shown: a claim false
in C++ at x = 5000 PROVED (`shadowed_loop3` stated of `x3`, not `x`). Fix: scope `kept`; names C++ cannot
spell; a red case of this shape.

2. CONFIRMED (already on origin/main, not this change, as serious): a sibling loop's bounds leak into the
next loop's statement as hypotheses on an auto-bound variable, making it vacuous (`claims.py` `loop`,
`return self.chain(rest, ...)` inside the `try`, before `self.around` is restored). Shown: `leaked_loop2 :
∀ x, 1#64 ≤ a → a ≤ 0#64 → ...`, PROVED for a false claim; the identical statement on origin/main. Fix:
chain `rest` after restoring; emit `set_option autoImplicit false` in every generated Owed.

3. PLAUSIBLE: what is read as `Strong::wipe` is always the prelude's copy; an adopter header could declare
a more specialized overload the program calls while the model reads memset-0. Guards: a check that the
prelude's body and trusted/wipe.h are the same; a rule refusing any other declaration of `Strong::wipe`.

4. NIT: "one codec, one wrapper, ever" is a written K4 only; `Frames<C> a( c ), b( c );` compiles. The
lent reference, the deleted `const C&&` and `ended_` are correct as read and run; a refused step stays
"no step"; a link refused forever is safe under the model, which states no liveness.

5. NIT: `leaves_nothing`'s Lean meaning (the same for every invariant state) is weaker than run small's
(every byte 0); a field the invariant fixes and the destructor leaves passes Lean and fails run small
(fails closed). The README could say only run small checks zero bytes.

6. Checked and sound: destructor bypasses all refused (plain store, memset, `;`, nested call, a default
argument, `wipe( tag[0] )`, a static member, a const field); nested-block shadowing of a kept name
refused; a kept type mismatch refused; the trusted part grows only by wipe.h, 25 lines.

verdict: HOLD
