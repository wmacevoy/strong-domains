# A fresh review of the refuse-by-default lists (QUEUE item 104), 2026-12-18

An independent Claude Opus agent was given the goal (each layer refuses by default; what is accepted
is a short list a reviewer reads whole) and the three lists (`prover/accepted.py`, `prover/allowlist.py`
with `prover/Parse.lean`, `claims_reader.NO_DROP`). It was asked to find any input accepted outside
the lists, and any listed item read wrongly, each with a demonstration. It worked at `4cb6df1`
(branch `prover-refuse-default`) in a worktree of its own. Its findings follow, condensed; the fix of
each is named after it.

## False PROVED, each shown (PROVED by prove.sh, and false as g++ 14 builds it)

1. **An attribute on a declaration was not refused**: only one in a body (`reader.no_drop`). A method
   `[[gnu::const, gnu::noinline]] uint32_t lastNow() const` read by a body that changes `last` in
   between: PROVED (Dial, invariant `last <= 100`). At `-O2`, GCC reuses the first call's value, and the
   invariant broke after 40000002 calls. `[[noreturn]]` and `[[gnu::aligned(16)]]` were accepted the
   same way. *Fixed:* in every file read, `[[maybe_unused]]` is the only attribute accepted, and
   `alignas` only as `alignas( N )`, N a number (`accepted.ATTRIBUTES`).
2. **A comment between `[` and `[` hid an attribute** from `attribute_at`, because a comment is a token
   to libclang. `[ /* a note */ [gnu::assume( n < 40000u )]];`, which Clang 18 ignores: PROVED. With
   g++ at `-O1`, the invariant broke after 40400 calls. *Fixed:* both checks skip comments.
3. **`##` built a compiler macro's name that no token list sees**: `a##b##c##d##e` of `_ _ GNUC _ _`
   in a class of `model/`, giving PROVED with Clang's `__GNUC__` (4) where g++'s is 14. And model/
   classes had no check of the system macros they use. *Fixed:* no `#` or `##` in a `#define`; a
   system header's macro not on SYSTEM_MACROS is refused in every file read.
4. **Any file under the prover's `model/` or `trusted/` counted as the prover's own** (equal to itself
   by its bytes), and skipped every list. A new `model/Sneak.hpp` choosing by `#ifdef __clang__`,
   included by Gauge: PROVED. *Fixed:* `claims_reader.TRUSTED_FILES` names the prover's own files, with
   a test that they are the headers there.

## Read wrongly, no false PROVED

5. **A tactic's configuration was checked by its names**, so `def contextual : DecideConfig :=
   { native := true }` and then `(config := contextual)` passed. Lean ran native code (sealed), and the
   audit's axiom list would have refused it. *Fixed:* only `(config := { contextual := true or false })`,
   matched piece by piece (`allowlist.CONFIG_SHAPE`).
6. **An import passed if any file of its name was in `proofs/`**, so an empty `proofs/Lean.lean` let
   `import Lean` pass, and Lean loaded its own `Lean`. *Fixed:* a module named like one of Lean's own
   (by `lean --print-prefix`) is never a proof's.
7. **A `\` followed by spaces at a line's end is a splice too**, and it was not caught. *Fixed.*
8. **`"\012"` was read as `\0` then `12`**, but it is one octal escape. *Fixed.*
9. (Suspected) the same hole as 1 on a class or field: closed by 1's fix.
10. `contract_assert`, `import` and `module` were missing from the refused identifiers. *Fixed.*
11. The tag characters and variation selectors were missing from the hidden characters. *Fixed*, with
    U+00AD, U+034F and U+180E.

Over-refusal: `capped.sh --writes` ran its program by the path it was given. Through a link under
`/var/tmp`, which the seal empties, the program was not found there. *Fixed:* the program is run by
its resolved directory.
