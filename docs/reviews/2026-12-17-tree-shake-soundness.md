# Soundness review of the tree shake, 2026-12-17

- **Reviewer:** Claude Fable, independent: given `docs/PROPOSAL_tree-shake.md` and the code, not the
  principal's conclusions. Asked by the principal at the owner's suggestion ("have a fable review the
  idea for soundness … extrapolation is good cause to run it by your friends").
- **Date:** 2026-12-17.
- **What it ran:** nothing through the prover; it read the proposal and `prover/claims_reader.py`,
  and computed the examples by hand or by plain arithmetic.
- **Reviewed:** `origin/main` at `3194070`, and the branch `prover-claims-casts` at `9ba982d`.
- **What became of it:** the amendments it implies are proposed, awaiting the owner, in
  `docs/PROPOSAL_tree-shake.md`, "Proposed after review (awaiting the owner)".

The review follows, verbatim.

---

## Review: `docs/PROPOSAL_tree-shake.md` as an audit method

**Verdict.** The static no-drop check is sound for what it claims. The witness set, as decided (verdicts in C++), is not sufficient: a C++-only auditor can be shown an all-green witness set over a reader that misreads the witnessed construct. Nothing was run through the prover; I read the proposal, `claims_reader.py` on `origin/main` and `origin/prover-claims-casts`, and computed the examples below.

### Weaknesses, by consequence

**1. "Fails" is checked as a verdict, not at the named point, so the flagship witness passes a wrong reader.** (Computed.)
- Seam 3 asks for "`¬ Owed` proved, and the C++ false at the named `HOLDS`". Lean's counterexample need not be the C++ one.
- Mutant: every narrowing cast read as truncation to 16 bits. For `static_cast<uint8_t>( value ) != 77 || value < 1000`, the owed statement is true at 1101 but false at 65613, so `¬ Owed` is proved; C++ is false at 1101; the cast-less twin is PROVED. Witness green, reader wrong.
- A 7-bit mutant also passes, and is false at 1101 too, so even checking Lean at the named point is not enough for that one.
- `∀` statements are false for almost any reason, so "fails" carries about one bit.
- Change: pin values, not verdicts. Use singleton ranges, `for ( uint32_t v : all<uint32_t>( 1101, 1101 ) ) HOLDS( static_cast<uint8_t>( v ) != 77 )` expected fails and its `== 77` twin expected holds, at many seeded and boundary points (1229 gives 205 and kills the 7-bit mutant).

**2. The decided form contradicts itself on item 69's second shake.** (Computed.)
- `uint8_t → uint16_t` is called "flipping", but the `uint16_t` claim also fails over `all<uint32_t>()`, at 65613.
- It flips pointwise at 1101, not as a verdict. "Witnesses in C++" quietly replaced the body's pointwise agreement with a one-bit verdict; a reader treating every cast as 8 bits passes both twins.
- Change: restore pointwise agreement (item 1's form) as the oracle; keep `∀` witnesses as readable exemplars only.

**3. Only "fails" witnesses bear on soundness, and the "holds" side is circular.** (Reasoned.)
- A false PROVED means the owed statement is weaker than the C++. "Holds → PROVED" tests the opposite direction (not too strong), which is completeness.
- Over a large domain, the C++ truth of a "holds" witness rests on the author's reading plus the PROVED of the generator under audit. An author who shares the reader's misconception writes "holds", gets PROVED, and edge samples agree.
- Authors will also keep the witnesses the prover proves; LEFT is not a defined outcome.
- Change: every witness, both sides, runs whole in C++ (singleton or small range; 2^32 is seconds), so no expected verdict comes from the prover or the author; LEFT counts as red.

**4. "Every accepted node can flip a verdict" is neither necessary nor sufficient.** (Reasoned; code read.)
- Not sufficient: it is existential over contexts, and soundness is universal. A reader right in the witnessed context and wrong elsewhere satisfies it.
- The reader is context-dependent by design: on the fix branch `compare` peels widening conversions and re-widths literals by the other side (`at_least`); `value` drops same-width conversions; arithmetic is refused under 32 bits; `carried` turns a loop's trailing `HOLDS` conjuncts into the next round's hypotheses by position and by whether they name the loop variable.
- One witness each for literal, cast, compare, loop and `HOLDS` says nothing about a cast under a comparison against a literal that needs more bits, or a `HOLDS` whose meaning changes when a statement follows it.
- Not necessary: identity steps, which the proposal handles.
- Change: add per-claim translation validation on every consumer claim: each number-valued subterm of each `HOLDS`, evaluated in C++ and by `decide` on the owed term at seeded middle values. Boolean agreement on a PROVED claim is only random testing of the C++.

**5. Coverage (seam 6) counts rows the reader's authors wrote.** (Read.)
- The meaning table is hand-made; a reader branch with no row is silent. A node can also be "consumed" (place recorded) and its value ignored; the static check trusts the reader's self-report.
- Change: derive coverage from the reader: branch coverage of `claims_reader.py` under the witnesses, and for each consumer claim, the branches it took that no witness took.

**6. What the six seams leave out.** (Read and reasoned.)
- `claims.py` (tree to Lean) and `ProocCore.lean`/`Prooc.lean`: witnesses test them only jointly with the reader.
- The class model behind `Ask`: a claim's meaning runs through the trusted class reading.
- That the proved theorem is exactly `¬ Owed` of that file.
- That the witnesses ran against the same reader bytes as the consumer's proof (the bundle should carry the reader's hash).
- The auditor's own C++ (promotion, literal types), which is where the play's ideas clustered.
- One unpinned compiler on one platform as judge: an LP64 literal's type, and `width` from `get_size`.

**7. Where no witness reaches the K4.** (Reasoned.)
- True statements over 64-bit domains: no counterexample exists and no exhaustive run is possible.
- Undefined or implementation-defined behaviour the sanitizers miss.
- A `HOLDS` never reached at run time (a throw or an end before it) counts as "holds".
- Vacuity: a misread bound or carried hypothesis makes every "holds" green; only a "fails" twin in that same context catches it.

### What is strong

- The static no-drop rule over nodes is universal, runs on the real claim, needs no Lean, and would have refused item 69. It is the part that generalises.
- Point 1 (nodes, not tokens) and the identity list checked by type equality are right.
- The proposal's original oracle (statement and C++ agreeing pointwise at seeded middle values) is better than what was decided; the cheap "run small at middle values" catches item 69 at 1 in 256 per sample.
- Kernel plus axiom audit as the trust layer is sound: no proof needs reading.
- An unwitnessed list, by name, is honest.

### One-sentence change

Keep the static check; make witnesses value-pinning on fully run domains, generated by the hundred; add subterm-level agreement on every real claim; and say plainly that the set is a regression suite for the K4, with adversarial play (which found item 69) as the search no witness set replaces.
