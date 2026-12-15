# Fifth fresh review of the name hygiene, branch `prover-name-hygiene` at 4af92b9 (base af61ae0), 2026-12-15

A review by Claude Opus 5.5, a fresh agent given the branch and the reviews before it, not the author's
reasoning; recorded here by the author, shortened. Verdict **HOLD**, on its finding 1, on the base
already. Not fixed: by the principal's word, no sixth round; the owner decides what comes next. (a42aaf0,
after 4af92b9, already refuses a method outside called of other than this object's own field, and one
with overloads: its finding 3.)

1. **CONFIRMED, soundness (on the base, in reader.py): a local object of a used class is matched by its
spelling,** so a different variable of that spelling is read as the local. `other_call` looks the object
up as `self.objects[base[0].spelling]`, never checking that the name refers to that declaration or its
type; `local_do` (`self.made`), the ClassT argument in `own_call` (`self.objects.get(o.spelling)`) and
the lookup near reader.py:2142 match the same way. Setup: `sample/local/gq.h` holds
`namespace q { struct B { uint64_t c = 0; uint32_t greatest() noexcept { c++; return c <= 100000 ? 0xFFFFFFFFu : 0u; } }; inline B bounds; }`;
`from/larger` gains `includes local/gq.h`; `larger` becomes
`{ Bounds bounds; bounds.add( a ); bounds.add( b ); uint32_t d = 1; if ( q::bounds.greatest() < bounds.greatest() ) d = 0; return bounds.greatest() / d; }`.
The model reads `q::bounds` as the local: `if (decide ((← Bounds.ABI.greatest bounds).2 < (← Bounds.ABI.greatest bounds).2)) then d := 0#32`.
With `simp [larger.call, ht1, ht2, ht3, hg8, Prooc.div]` in `call_safe`, `prove.sh larger` said
`PROVED larger: 3 statements; model and C++ agree on 2001 lines`. As plain C++, 100002 calls of
`larger( 3, 5 )` die of SIGFPE (division by zero): `call_safe` is false. Fix: accept an object's name
only if `c.referenced` is that very local's declaration (by USR, or the cursor in `ObjDecl`), at every
`self.objects`, `self.made`, `self.views` and `self.raw` lookup; a red case.

2. **PLAUSIBLE, same root:** `view_of` (~917), `term_set`'s target (~1210) and `cipher_call`'s body
(~1240) accept any VAR_DECL by spelling, without `own_local`; `own_call` checks `self.views`/`self.raw`
by spelling (~872).

3. **PLAUSIBLE:** `outside NAME of FIELD` matched by spelling on the field (fixed in a42aaf0).

4. **NIT:** `used_function` checks arguments by width only, not signedness.

Checked and found closed: `own_local` at its three places; static, extern, thread_local locals refused;
`constant()` by USR; `outside_call` with no `of` by USR; `calls_itself` and `own_call` by USR/parent;
globals in the subject's file refused by `file_scope` (run); the claims side.

verdict: HOLD
