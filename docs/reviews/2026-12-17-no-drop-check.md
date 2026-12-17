# Fresh review of the no-drop check (QUEUE item 70), 2026-12-17

- **Reviewer:** Claude Opus, fresh: given the commit (`c0e8d0b`, branch `prover-shake-static`), the code
  and the proposal, not the writer's conclusions; asked "can a node the claims reader parses still have
  no effect on the owed statement?".
- **What it ran:** the reader read only (`READ_ONLY=claims`) on claims added to Key, Mark and bounded_of
  in its own copy of the prover; the C++ compiled and run (g++ 14, -O0 and -O2). No Lean.
- **What became of it:** both findings fixed as classes in the same batch, each with a red case seen read
  on `c0e8d0b` (prover/FINDINGS.md, 2026-12-17; test_prooc.py `NO_DROP`).

## Findings (summarized from its report)

1. **A cast to a reference type read as a value conversion.** `(T&) x` and
   `std::add_lvalue_reference<T>::type( x )` reinterpret x's bytes; Clang gives the cast's type without
   the `&`, so `conversion()`, `value()`, `cond()` and the steps read it as `(T) x`. `HOLDS( (bool&) b )`
   over `all<uint32_t>( 1, 300 )` owed `b ≠ 0#32`, identical to `(bool) b`'s; the C++ gives 0 at 256
   and 44 at 300. `(uint64_t&) b == b` owed `b = b`; the C++ reads 8 bytes of a 4-byte object. Too
   generous: the `made(...)` of a cast in `cond`/`value`, and the step "widened to compare".
   Not affected: `(const uint64_t&) b` (a converted temporary), `reinterpret_cast` (refused).
2. **Attributes before a declared name passed as "part of a type".** `__attribute__(( cleanup( free ) ))
   Mark m( b );`, `[[gnu::cleanup( free )]]`, and both before a loop's variable, were read with the
   statement of the claim without them; the C++ aborts at the end of round 0. Lower impact (the cleanup
   runs after the scope's HOLDS).

Correctly refused, as it found: `Mark m = Mark( b )`, `Mark m = ( Mark( b ) )`, `(Mark) b`,
`static_cast<Mark>( b )`, `Mark m = b`; GNU `?:`, statement expressions, the generic path. No false
refusal of the check's own. Of the reader, older than the check: `uint32_t x{ m.at( 11 ) }` and a loop
over `const uint32_t&` refused before it runs; a literal from a macro (`UINT8_MAX`, `UINT32_C( 10 )`) and
the octal `010` stop with a Python traceback (ValueError, StopIteration) rather than a refusal (none was
misread). Not checked: whether run small would have caught finding 1.

Verdict, as given: the reader could still accept parsed C++ the owed statement ignores (both classes
above); "same type", "same bits" and the other attachments: no fault found.
