# Second fresh review of the name hygiene, branch `prover-name-hygiene` at f232163 (base af61ae0), 2026-12-15

A review by Claude Opus 5.5, a fresh agent given the branch and the three reviews before it, not the
author's reasoning; recorded here by the author. Verdict **HOLD**, on its finding 1, which was on the
base already (reader.py, which the branch had not touched).

After it, by the author: **1** fixed, seen red first (test_prooc.py `names: a static local in a method`,
PROVED at f232163, refused now): the class reader refuses a local declared static, extern or
thread_local, and the claims reader a static, extern or thread_local declaration. **3** the message
now says a number must be declared where it is read, and that what a loop's body ends by saying is
read at the loop. **2** and **4** recorded, not changed (each fails closed, as the review says).

---

The review, as written:

1. **CONFIRMED, soundness; on the base, in reader.py.** The class reader treats a function-local
`static` as an ordinary local made new on each call; its check refuses only variables at file scope.
With `Key::mix` as `{ static uint64_t s = 0; uint64_t y = x ^ hi ^ lo ^ s; s = 0; if ( x == 5000 ) { s = 1; } return y; }`
the model is `let mut s : BitVec 64 := 0#64 … return (me, y)`. The claim
`for ( uint64_t x : all<uint64_t>() ) { Key k( 0, 0 ); uint64_t a = k.mix( x ); HOLDS( k.mix( 0 ) == 1 || x < 1000 || x > 18446744073709550000ull || a == 0 ); }`
was generated as `static_local_loop1 : ∀ (x : BitVec 64), (∃ k'1, Key.new (0#64) (0#64) = some k'1 ∧ (∃ k'2 a'3, Key.mix k'1 (x) = some (k'2, a'3) ∧ ((∃ r'4, Key.mix k'2 (0#64) = some (k'2, r'4) ∧ ((((r'4 = 1#64) ∨ (x < 1000#64)) ∨ (x > 18446744073709550000#64)) ∨ (a'3 = 0#64))) ∧ True)))`;
with `simp [Key.new, Key.mix]; exact ⟨_, _, ⟨rfl, rfl⟩, Or.inl (Or.inl (Or.inl (by decide)))⟩`,
`prove.sh Key` passed every stage (model and C++ agree on 2001 lines; run small, 528 HOLDS) and said
PROVED. Compiled as plain C++ at x = 5000 the HOLDS is 0. Fix: refuse a VAR_DECL with static or thread
storage in the method reader, as static members are refused; a red case of this shape.

2. **CONFIRMED, NIT (fails closed).** In a CLAIM_OF_EVERY the generic type parameter has two Lean
names: the `every` prefix binds `lean(T)`, `claims_reader.instance` records the raw spelling; with
`typename Nat` an object's type is Lean's global `Nat`, a type error. Renaming the value parameters
(`B`→`C`, `some`, `end`) is refused by the instance check, perhaps a refusal that should not be one.

3. **CONFIRMED, NIT.** A carried condition naming a variable kept inside the loop body is refused with
a wrong message ("not declared in the claim"): `carried` is read before the body declares it. Refusing
it is right (it could never be proved before this branch); only the message is wrong.

4. **PLAUSIBLE, NIT.** cxxtypes.py's comment says every other name model.py makes begins with a `'`, but
`«x'»` and `«lent0'»` end with one; a local named `lent0` would give the same Lean name for both. Each
is bound and read at once; no capture found.

Checked and found closed: every name the claims writer makes is `stem'N`, never spelled as C++; a
number read by name must be declared by the claim (by USR), and shadowing is refused, so every C++
spelling left in a statement is bound by its own binder or unbound; an unbound name becomes an implicit
`∀`, stronger, failing closed (kept results read in a later loop, bounds read from a kept result, a lent
call's statement as a hypothesis of later loops); `WORDS` covers what a statement names unqualified;
exchange_claims.py's `«·N»` cannot be spelled in C++. `test_prooc.py names:` and `hunt_names.py` pass.
The hunt writes claims about Key only, so it cannot reach the class reader (finding 1), CLAIM_OF_EVERY,
the laws pass, exchange claims, lent calls, byte loops, domain loops or carried conditions. The claims
side is closed as a class as far as found.

verdict: HOLD
