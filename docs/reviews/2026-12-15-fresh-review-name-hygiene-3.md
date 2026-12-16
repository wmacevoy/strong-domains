# Third fresh review of the name hygiene, branch `prover-name-hygiene` at 05286fe (base af61ae0), 2026-12-15

A review by Claude Opus 5.5, a fresh agent given the branch and the four reviews before it, not the
author's reasoning; recorded here by the author, shortened where marked. Verdict **HOLD**, on its
finding 1, which was on the base already (reader.py).

After it, by the author: **1** fixed, seen red first (test_prooc.py `names: a namespace's variable read
in a method`, PROVED at 05286fe, refused now): the class reader reads a name as a local or a parameter
only if it is one of a function (`reader.own_local`), at each of the three places it read one (an
expression, an assignment, an address taken). **2** fixed: a constant of a class a class takes is matched
by its declaration's USR, not by its class's spelling. **3** recorded as the hunt's reach. **4** recorded.

---

The review, as written (shortened):

1. **CONFIRMED, soundness, in reader.py (on the base): the class reader reads a namespace-scope global
as a method local of the same spelling, and a false claim is PROVED.** In `BodyReader.expr`, a
DECL_REF_EXPR to a VAR_DECL is refused only when its parent is the translation unit; a namespace parent
passes and becomes `Name("g", "local")`, and `assign` goes the same way, so `q::g = 1` writes the local
`g`. Setup: `sample/made/glob.h` holds `namespace q { inline uint64_t g = 0; }`, `from/Key` gains
`includes made/glob.h`, and `Key::mix` is `{ uint64_t g = 0; uint64_t y = x ^ hi ^ lo ^ q::g ^ g; q::g = 0; if ( x == 5000 ) { q::g = 1; } return y; }`.
The model: `let mut g := 0#64; let mut y := (((x ^^^ me.hi) ^^^ me.lo) ^^^ g) ^^^ g; g := 0#64; if (x = 5000#64) then g := 1#64`.
The claim `for ( uint64_t x : all<uint64_t>() ) { Key k( 0, 0 ); uint64_t a = k.mix( x ); HOLDS( k.mix( 0 ) == 1 || x < 1000 || x > 18446744073709550000ull || a == 0 ); }`,
proved by `intro x; simp [Key.new, Key.mix]; exact ⟨_, _, ⟨rfl, rfl⟩, Or.inl (Or.inl (Or.inl (by decide)))⟩`:
`prove.sh Key` passed every stage (model and C++ agree on 2001 lines; run small, 528 HOLDS) and said
PROVED. As plain C++ at x = 5000 the HOLDS is 0. A static data member of another struct should pass the
same way (read, not run). Fix: refuse any VAR_DECL whose parent is not this function or method, also at
the address-of check; a red case.

2. **PLAUSIBLE (read): `constant()` matches `ref.semantic_parent.spelling in self.k.uses` by spelling
alone**; a const `other::Bounds::N` would be read as `N` of the used class `Bounds`. Match by USR.

3. **Not reached by hunt_names.py, and it matters:** the hunt writes claims against the fixed Key, so it
cannot reach the class reader; nor CallDo, AllBytes, AllOf, CLAIM_OF_EVERY, carried conditions, the
laws pass or exchange claims. It would need a second axis: mutated class bodies with names reaching in
from outside (`includes`, `needs`, nested and namespace scopes, static members).

4. **NIT:** cxxtypes' comment lists `«'lentN»`, but `«NAME'»` is still made too; no capture found.

Checked and found closed: claims side (USR-checked names, shadowing refused, static/extern/thread_local
refused in claims and method locals, fresh `stem'N`, `asked` binders as data, fresh fuel, `WORDS` with
the set's domains); `test_prooc.py names:` and `hunt_names.py` pass. No unsound path left in
claims_reader.py or claims.py.

verdict: HOLD
