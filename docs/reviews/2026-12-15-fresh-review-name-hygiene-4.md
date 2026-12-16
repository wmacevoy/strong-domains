# Fourth fresh review of the name hygiene, branch `prover-name-hygiene` at 3d7351b (base af61ae0), 2026-12-15

A review by Claude Opus 5.5, a fresh agent given the branch and the reviews before it, not the author's
reasoning; recorded here by the author, shortened. Verdict **HOLD**, on its finding 1, on the base already.

After it, by the author: **1** fixed, seen red first (test_prooc.py `names: another function of the
spelling of one outside`, PROVED at 3d7351b, refused now): subject.py records the USR of the function
a contract is of, as it finds it in the contract's file, and reader.outside_call refuses a call of any
other function of that spelling. **2** recorded, not changed (it decides only whether a method throws).
Not changed either: a method outside (`outside NAME of FIELD`) is still matched by its spelling on the
field the contract names; an overload of it on that field's class would be taken for it.

---

1. **CONFIRMED, soundness (on the base, in reader.py).** A function outside the program is matched by
spelling alone (`ref.spelling in OPTIONS["outside"]`), never by the contract's `file` or its USR, so
another function of the same spelling is given the trusted contract. `sample/outside/q.h`:
`namespace q { inline int take_in( unsigned char* out, uint64_t n ) { (void)out; (void)n; static uint64_t c = 0; c++; return c > 100000 ? 100 : 1; } }`;
from/Twice gains `includes outside/q.h`; `gather` calls `int a = q::take_in( first, 16 );`. The existing
TwiceProof.lean goes through: `PROVED Twice: 10 statements; model and C++ agree on 2001 lines`, invariant
`me.got ≤ 32#64`, the model taking the answer in `-1..n` as `gives -1 n` says. As plain C++, 100001 calls
of `gather()` give `got=100 invariant=0`. Run small did not catch it (only after 100000 calls). Fix:
accept a call only of the declaration in the contract's file, by USR; also at reader.py:3088 (whether a
method throws). A red case.

2. **PLAUSIBLE, NIT.** reader.py ~3093 picks a used class by `ref.semantic_parent.spelling` and the
method by spelling; it decides only whether a method throws; no path to a proof found.

Checked and found closed: `own_local`; static locals refused; a variable declared again in an inner
block refused ("declared twice in one method", run); `constant()` by USR; `own_field` only through
`this`; the model's temporaries `«'…»`; the claims side by USR with shadowing refused; `test_prooc.py
names:` passes. Closed for variables, constants and fields; not for functions (finding 1).

verdict: HOLD
