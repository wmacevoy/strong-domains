Recorded by the coordinator, who did not write the change; the review's own text follows unedited. Verdict HOLD: the branch is not merged, and the re-proving after the loop-bounds fix (gosh, goshlib, the samples) waits on its findings 1 and 2.

---

# Fresh review of the fixes to findings 1 and 2, branch `prover-batch-g14-g16` at b725c45 (base origin/main f0c8d42), 2026-12-15

A review by Claude Opus 5.5, a fresh agent. I read the code (`prover/claims.py`, `claims_reader.py`, the batch diff
under `prover/`), not the author's account. Every case below was run in a scratch copy of `prover/`: `READ_ONLY=claims`
to see the generated `gen/KeyClaimsOwed.lean`, and then for each "PROVED" case the whole `prove.sh Key` (Lean 4.36.0,
under a 2 GB scope): run small passed, Lean compiled the proof, the audit passed, leanchecker passed, and the last line
read `PROVED Key, as claims/Key.claims.cpp says it`. Each claim was then shown false by compiling and running its
HOLDS in plain C++ at one value. The proofs I wrote are two to four lines (`simp [Key.new, Key.mix]`, `bv_omega`).
I did not run the whole suite (`tools/check.sh`). I did run `ONLY=scope test_prooc.py`, the author's red cases, and they pass.

What the fixes do: (1) a kept result's Lean name is now `fresh(lean(x) + "'")`, for example `x'3`, and `self.kept` is
restored after the rest of the chain it was kept in. (2) `Owed.after` puts `self.around` back to the loops around this
one before it writes what follows a loop, on both paths of `loop`.

## Findings

1. **CONFIRMED (soundness; on main before this batch, and not closed by fix 1's "names C++ cannot spell"): a fresh
Lean name still collides with a C++ name, and a false claim is PROVED.** Fix 1 adds the `'` only to kept names. Every
other fresh name is still `stem + n` with no mark: `r`, `v`, `other`, objects' names, `back`. And `fuel` in a `Do` is
not fresh at all. Loop variables, and a claim of every instance's parameters, are written as their C++ spelling
(`lean(s.x)`). Two ways it was shown:
   - (a) **A loop variable captured by an `∃`.** The claim was
     `for ( uint64_t r2 : all<uint64_t>() ) { Key k( 1, 0 ); HOLDS( k.mix( 0 ) == r2 || r2 < 1000 || r2 > 18446744073709550000ull ); }`.
     It was generated as `captured_loop1 : ∀ (r2 : BitVec 64), (∃ k1, … ∧ ((∃ r2, Key.mix k1 (0#64) = some (k1, r2) ∧ (((r2 = r2) ∨ …`.
     The const call's result `r2` shadows the loop's `r2`, so the HOLDS is `r2 = r2`. **PROVED**. In C++ at
     r2 = 5000 the claim is false (mix = 1).
   - (b) **Two objects given one Lean name.** Fresh names join a stem and a number with no separator. Object `k1`
     made at n = 1 is `k11`, and object `k` made at n = 11 is also `k11`. Nine `HOLDS( k1.mix( 0 ) == 3 )` move the
     counter to that point. Then `HOLDS( k1.mix( x ) == k.mix( x ) || x < 1000 || x > … )` is generated as
     `mix k11 x = mix k11 x`, both of the inner `k11`. **PROVED**. In C++ at x = 5000 it is false (5003 vs 5005).

   The same capture can reach a `CallDo`'s `said`. That text goes into `around` as a hypothesis of later loops, so a
   loop variable spelled like a name in it would be constrained by it. This one I read and did not run. Fix: make
   every fresh name unspellable in C++, not only kept ones, and keep the number apart from the stem: `stem'N` for all,
   or `stem'_N`. Or rename every C++-spelled binder (loop variables, generic parameters) into the same marked space.
   Add a red case of (a) and one of (b).

2. **CONFIRMED (soundness; on main before this batch; the finding 2 family, not closed by `after`): in nested loops, an
outer loop's bounds are applied to an inner loop variable of the same name, and a false claim is PROVED.**
`inner = binders + [(x, …)]` and `within = self.around + within` give, for
`for ( uint64_t x : all<uint64_t>( 0, 0 ) ) { HOLDS( x == 0 ); for ( uint64_t x : all<uint64_t>() ) { Key k( x, 0 ); HOLDS( k.mix( 0 ) == 1 || x < 1000 || x > … ); } }`,
the statement `nested_shadow_loop2 : ∀ (x : BitVec 64) (x : BitVec 64), 0#64 ≤ x → x ≤ 0#64 → …`. Lean reads every
`x` after the binders as the inner one, so the outer bounds fix the inner x to 0. **PROVED**. In C++ at inner
x = 5000 it is false (mix = 5001). C++ accepts the shadowing, and `-Wall -Wextra -Werror` does not refuse it
(`-Wshadow` is not in either). Run small passes, because it takes only the edge values. Fix: refuse a loop variable
that shadows any enclosing name in claims_reader, or give each loop variable a fresh marked Lean name. Either also
closes 1(a).

3. **NIT (fail-closed, a wrong reading): a kept name shadowed by a nested loop variable reads as the kept one.**
For `uint64_t x = k.mix( 0 ); for ( uint64_t x : all<uint64_t>() ) { HOLDS( x == 3 || … ); }`, `number` takes
`self.kept.get("x")` before the loop's own `x`, giving `shadow_kept_loop1 : ∀ (x …) (k4 : Key), … → ((x'3 = 3#64) ∨ …`.
In a loop's statement `x'3` is unbound, so Lean binds it by autoImplicit as `∀ {x'3}`; I checked that an unbound name
in a field of a `structure … : Prop` becomes a `∀ {…}` of that field. The statement is then stronger than meant, and
false here, so it fails closed. The fix in 2 (refuse shadowing, or bind loop variables in `kept`'s map) closes this
too.

4. **NIT (the opposite error, fail-closed): a kept result read inside a later loop is unbound in that loop's
statement.** A loop's statement binds only its own binders and the `at` names. For
`uint64_t z = j.mix( 0 ); for ( uint64_t g : all<uint64_t>( 10, 11 ) ) { HOLDS( j.mix( g ) != z || g == 0 ); }` the
statement says `r14 ≠ z'12` with `z'12` auto-bound to every value. A claim that is true in C++ is then unprovable.
This is not unsound: ∀ z, S(z) implies S(z₀). Carried conditions that name a body-local kept name are the same kind
of thing: outside the body they read the plain C++ name, unbound or bound to an outer variable of that name. I found
no case where that proves something false, because the obligation at entry and the hypothesis are written in the same
binding context.

5. **Checked and closed: finding 1 as found.** Kept names no longer leak across sibling loops, nested loops, loop
bodies, or what follows a loop. `kept` is restored in a `finally` after the rest of the chain. The grammar has no
branches or bare blocks: `kind()` refuses any other statement, and `?:` is only an expression. `x'N` collides with
nothing. No C++ name has a `'`. Object, `r`, `v` and `other` names have none. A Lean keyword's kept name is `end''N`,
and its object name `end'N`. The counter is per claim and only goes up. Several kept results, and a kept result
re-kept in an inner body, were read correctly.

6. **Checked and closed: finding 2 as found, for every sequential form.** One `READ_ONLY` claim put together:
   - sibling loops inside a loop body;
   - a loop after objects are made;
   - a loop after a kept result;
   - a top-level loop after a loop with bounds;
   - a loop as the last statement;
   - a HOLDS after a loop.

   Each loop's statement had only its own bounds and those of the loops around it (`seq_forms_loop2`…`loop7`).
   Nothing that should still hold was dropped. `after` puts back `outer`, which is the loops around this one plus any
   `CallDo` result still in scope. The only bounds leak left is the name-shadowing one in 2.

7. **Checked, nothing new and unsound in the rest of the batch's `claims.py`/`claims_reader.py` diff.** That covers
`LeavesNothing` (fresh `other`, bound by its own `∀`), the kept reader (type check by spelling, so `const T` is
refused), and `owed.py`'s `destructor_safe`. To question C ("can any other path still emit an unbound name"): yes.
These do, and each fails closed:
   - kept names read in a later loop's statement (4);
   - carried conditions that name body locals (4);
   - a `CallDo`'s `said`, which names the call's Ask results and object state names, put as a hypothesis into a later
     loop's statement.

   Each becomes a `∀` over the whole field, and that is unsound only when the term should not be there at all, as in
   finding 2. The unsound paths are wrong bindings (captures, 1 and 2), not unbound names. So `set_option
   autoImplicit false` (the author's next chore) would turn 3 and 4 into errors, but would **not** catch 1 or 2: there
   every name is bound, to the wrong thing. I did not re-review the reader's destructor/wipe rules beyond what the
   earlier review did.

The two confirmed holes predate this batch. They are found here because question A asks for every name that collides
with a C++ identifier, and question B asks for every nested-loop form. They are as serious as the earlier review's
findings: each proves a claim that is false at a value run small does not take.

verdict: HOLD
