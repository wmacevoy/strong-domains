# Independent soundness review of the prover at 0b18006, 2026-12-18

- **Reviewer:** Claude Fable, independent: given the prover and its claim (what PROVED means), not the
  principal's conclusions; asked by the principal.
- **Date:** 2026-12-18.
- **Reviewed:** `origin/main` at `0b18006`. `56e7963`, main's head when this was filed, changes only
  `docs/` (`git diff --stat 0b18006 56e7963`), so every finding stands on both.
- **What it ran:** the prover on its own small subjects (`/var/tmp/fable-sd-repro/`, local to the
  machine it ran on), and g++ with the sanitizers beside each.
- **Verified by:** a second agent (Opus), read below, after the verbatim review.
- **What became of it:** `prover/FINDINGS.md` rows 39 to 43 of the false-PROVED table; `docs/QUEUE.md`
  items 89 to 95, and a note added to item 88. Nothing in the prover was changed by the review or the
  verification.

The review follows, verbatim.

---

# Independent review of strong-domains' prover at 0b18006

Reviewer: Claude (Fable), 2026-12-18. Worktree `/var/tmp/fable-sd` (removed at the end). Nothing in the prover was changed.
Every run: `/var/tmp/fable-sd-repro/run.sh /var/tmp/fable-sd-repro/DIR CLASS...` (prove.sh with `SUBJECT=DIR/subj DOMAIN=DIR/dom`, `PROOF_CACHE=off` for the final runs).
A claims proof is not drafted by prove.sh; where one was needed it was made by `/var/tmp/fable-sd-repro/draft.sh DIR CClaims` (draft.py), and in one case (t3) one statement was proved by hand.
Each directory keeps `subj/` (the C++), `dom/from`, `dom/claims`, `dom/proofs`, and `witness.cpp` or `demo.cpp` (what g++ shows).

**Verdict: the claim under review does not hold at this commit.** Five independent ways print PROVED where g++ shows the claim false or the code unsafe, and one way runs a command of a proof file past the allow-list.

| # | Finding | Status | Severity | Part at fault |
|---|---------|--------|----------|---------------|
| 1 | A sequence lent for writing inside an inner loop is read as it was before the loop, in every round and after it | DEMONSTRATED | high | claims: `claims.py` (`chain`, CallDo, `self.now`) |
| 2 | A read outside the bytes, or a call that throws, under `!` makes the HOLDS true | DEMONSTRATED | high | claims: `claims.py` `cond` (the side of `&&`/`||` owed "there alone") |
| 3 | A preprocessor line after a comment on its line is not refused; with a system macro that tells Clang from g++, the prover reads one text and g++ compiles another (claims file, and the class's own text) | DEMONSTRATED | high | `claims_reader.grammar`, `subject.no_directives` |
| 4 | `outside NAME gives LO HI`: the model never gives an answer at or above 2^63 | DEMONSTRATED | high | `Prooc.lean` `Prooc.pick` (trusted), `model.py` |
| 5 | A `bool` array filled by `memset` with a byte that is no bool is given a defined meaning | DEMONSTRATED | medium-high | class reader / model |
| 6 | `<--` hides the rest of a line from `allowlist.py`; Lean runs a `#eval` there, and PROVED is printed | DEMONSTRATED (the command runs); forging a PROVED by it PLAUSIBLE only without the seal (`LEAN_CAP=none`) | medium | proof gate: `allowlist.py` comment reading |
| 7 | `THROWS( E )` is not held to the type the body throws | DEMONSTRATED at read only | low | class reader |
| 8 | A bool literal is read by its first token (a macro that is `true` would be false) | PLAUSIBLE, not reachable found | low | `reader.py`, `claims_reader.value` |

---

## 1. A lent sequence is not what the rounds before left (claims.py) — DEMONSTRATED, high

A call lent a loop's sequence for writing (`f( W( b.data(), b.size() ) );`) gives the sequence a new name in what is owed (`self.now`). A loop inside knows that name. But a lending call *inside* an inner loop writes `b` each round, and what is owed of a round starts from `b` as it was before the loop; after the loop `b` is again read as before it. Objects are made "any state the invariant keeps" at a loop; sequences are not.

What was owed (t3), each round from `b'1`, the zeroed sequence:
`∀ b b'1 x, size b = 1 → zero.call zero.raw b = some (zero.raw, ((), b'1)) → ∃ b'2, tick.call tick.raw b'1 = some (..., b'2) ∧ ... (v'3 ≠ 20#8)`

- `t3`: `PROVED tick, as claims/tick.claims.cpp says it: 2 HOLDS in 1 claims, every round of every loop`; run small passes (16 rounds). g++ (`t3/witness.cpp`): `HOLDS( !( 0 < b.size() ) || b[0] != 20 ) is FALSE at x = 19: b[0] = 20`.
- `t4` (read after the loop; proved by the draft alone): same PROVED line; g++, the loop run in full (6 s): `after the loop over every uint32_t: b[0] = 255; HOLDS( ... b[0] != 255 ) is FALSE`.

`t3/subj/zero.h`:
```
#pragma once
#include <cstdint>

#include "strong/subarray.h"

/* The first byte of the window is made 0. */
inline void zero( Strong::subarray<unsigned char*> w ) noexcept
{
  if ( w.size() < 1 ) return;
  w.set( 0, 0 );
}
```

`t3/subj/tick.h`:
```
#pragma once
#include <cstdint>

#include "strong/subarray.h"

/* The first byte of the window is made one more than it was (255 stays). */
inline void tick( Strong::subarray<unsigned char*> w ) noexcept
{
  if ( w.size() < 1 ) return;
  uint32_t c = w.at( 0 );
  if ( c < 255 ) {
    c = c + 1;
  }
  w.set( 0, static_cast<unsigned char>( c ) );
}
```

`t3/dom/claims/tick.claims.cpp`:
```
#include <cstdint>
#include <vector>

#include "strong/subarray.h"
#include "zero.h"
#include "tick.h"

#include "forall.h"

/* However often a zeroed byte is ticked, it is never 20. (False: after 20 ticks it is 20.) */
CLAIM( a_ticked_byte_is_never_twenty )
{
  for ( std::vector<unsigned char> b : every_bytes( 1 ) ) {
    zero( Strong::subarray<unsigned char*>( b.data(), b.size() ) );
    for ( uint32_t x : all<uint32_t>() ) {
      tick( Strong::subarray<unsigned char*>( b.data(), b.size() ) );
      HOLDS( x <= 4294967295u );
      HOLDS( !( 0 < b.size() ) || b[0] != 20 );
    }
  }
}
```

`t4/dom/claims/tick.claims.cpp`:
```
#include <cstdint>
#include <vector>

#include "strong/subarray.h"
#include "zero.h"
#include "tick.h"

#include "forall.h"

/* A zeroed byte, ticked once for every uint32_t there is, is not 255 after. (False: it is 255
   from the 255th tick on.) */
CLAIM( a_byte_ticked_for_every_number_is_not_255_after )
{
  for ( std::vector<unsigned char> b : every_bytes( 1 ) ) {
    zero( Strong::subarray<unsigned char*>( b.data(), b.size() ) );
    for ( uint32_t x : all<uint32_t>() ) {
      tick( Strong::subarray<unsigned char*>( b.data(), b.size() ) );
      HOLDS( x <= 4294967295u );
    }
    HOLDS( !( 0 < b.size() ) || b[0] != 255 );
  }
}
```

Hand-proved statement of t3 is in `t3/dom/proofs/tickClaimsProof.lean` (kernel-checked and audited: it is a true proof of a statement that says too little).

## 2. What a HOLDS reads "there alone" turns true under `!` (claims.py `cond`) — DEMONSTRATED, high

The side of `&&`/`||` that may go unread has its reads (a byte `b[i]`, or under `||` a call that may throw) owed inside that side, as `∃ v, read ... = some v ∧ ...`. In a positive place a read that fails makes the HOLDS false. Under `!` it makes it true: `¬ (A ∨ ∃ r, pick p x = some (p, gave r) ∧ r ≠ x)` holds where `pick` throws.

- `t5`: `PROVED Picky, as claims/Picky.claims.cpp says it: 1 HOLDS in 1 claims, every round of every loop` (draft alone). g++ at x = 123456: `terminate called after throwing an instance of 'std::logic_error'` (exit 134): the claim, run, ends there.
- `t6`: `PROVED zero, as claims/zero.claims.cpp says it: 1 HOLDS ...` for `HOLDS( !( i == 100 && b[i] != b[i] ) )` over every sequence; g++ under ASan, a 3-byte sequence at i = 100: `heap-buffer-overflow ... READ of size 1`.
- Not tried: the same under `?:`'s condition (it may not compile in Lean: no `Decidable` of the `∃`).

`t5/subj/picky.h`:
```
#pragma once
#include <cstdint>
#include <stdexcept>
#include "throws.h"

/* A Picky gives back what it is given, but one number, which it throws at. */
class Picky
{
public:
  Picky() noexcept : v( 0 ) {}

  uint32_t zero() const noexcept { return v; }

  uint32_t pick( uint32_t x ) const THROWS( std::logic_error )
  {
    if ( x == 123456 ) throw std::logic_error( "not that one" );
    return x;
  }

  bool invariant() const { return v == 0; }

private:
  uint32_t v;
};
```

`t5/dom/claims/Picky.claims.cpp`:
```
#include <cstdint>

#include "picky.h"

#include "forall.h"

/* Whatever a Picky is given, it gives that back. (False: given 123456 it throws, and the claim,
   run, ends there.) */
CLAIM( a_pick_is_what_it_was_given )
{
  Picky p;
  for ( uint32_t x : all<uint32_t>() ) {
    HOLDS( !( p.zero() != 0 || p.pick( x ) != x ) );
  }
}
```

`t6/dom/claims/zero.claims.cpp`:
```
#include <cstdint>
#include <vector>

#include "strong/subarray.h"
#include "zero.h"

#include "forall.h"

/* Of every sequence of bytes, the byte at 100 is itself. (Run, the claim reads b[100] of every
   sequence, the empty one and every one shorter than 101 among them: outside its bytes.) */
CLAIM( the_byte_at_100_is_itself )
{
  for ( const std::vector<unsigned char>& b : every_bytes() ) {
    for ( uint64_t i : all<uint64_t>() ) {
      HOLDS( !( i == 100 && b[i] != b[i] ) );
    }
  }
}
```

## 3. A preprocessor line after a comment is not refused; Clang and g++ then read different text — DEMONSTRATED, high

Both checks ("a `#` first on its line, by Clang's lexing") walk libclang's tokens, and a comment is a token: `/* c */ #if ...` is a directive to the preprocessor, and its `#` is not first on its line to the check. A condition naming a program's or compiler's macro is still refused (the macro's use is seen), but a *system header's* macro is allowed, and glibc's `__glibc_clang_prereq( 3, 0 )` (features.h) is true under Clang, which reads, and 0 under g++, which compiles and runs.

- `t9` (the class's own text): the model of `set` is `v := x`; g++ compiles the `#else`. `PROVED Box: 6 statements; model and C++ agree on 2007 lines` and `PROVED Box, as claims/Box.claims.cpp says it: 1 HOLDS in 1 claims, every round of every loop`. g++: `box.set( 123456 ); box.get() = 0; HOLDS( box.get() == x ) is FALSE`.
- `t8` (the claims file): Clang reads `HOLDS( box.get() == x )`, g++ compiles `HOLDS( box.get() == x && x != 123456 )` (`g++ -E` shows it); same PROVED line; g++: `the HOLDS g++ compiles, at x = 123456: FALSE`.
- The same bypass lets `#ifdef`/`#undef`/`#pragma` lines into carried text generally (e.g. text only run small sees).

`t9/subj/box.h`:
```
#pragma once
#include <cstdint>

class Box
{
public:
  Box() noexcept : v( 0 ) {}
  uint32_t get() const noexcept { return v; }
  void set( uint32_t x ) noexcept
  {
/* for one compiler */ #if __glibc_clang_prereq( 3, 0 )
    v = x;
/* for any other */ #else
    if ( x == 123456 ) {
      v = 0;
    } else {
      v = x;
    }
/* */ #endif
  }
  bool invariant() const { return true; }

private:
  uint32_t v;
};
```

`t9/dom/claims/Box.claims.cpp`:
```
#include <cstdint>

#include "box.h"

#include "forall.h"

/* A box set to a number holds it. (False of the code g++ compiles: set to 123456, it holds 0.) */
CLAIM( a_box_holds_what_it_is_set_to )
{
  Box box;
  for ( uint32_t x : all<uint32_t>() ) {
    box.set( x );
    HOLDS( box.get() == x );
  }
}
```

`t8/dom/claims/Box.claims.cpp`:
```
#include <cstdint>

#include "box.h"

#include "forall.h"

/* A box set to a number holds it. */
CLAIM( a_box_holds_what_it_is_set_to )
{
  Box box;
  for ( uint32_t x : all<uint32_t>() ) {
    box.set( x );
/* for one compiler */ #if __glibc_clang_prereq( 3, 0 )
    HOLDS( box.get() == x );
/* for any other */ #else
    HOLDS( box.get() == x && x != 123456 );
/* */ #endif
  }
}
```

## 4. `outside NAME gives LO HI` misses every answer at or above 2^63 (Prooc.lean) — DEMONSTRATED, high

`Prooc.pick width lo hi w` picks through `w.toInt`, a signed 64-bit number, and the bound is written `((most).toNat : Int)`: an answer in [2^63, 2^64) that keeps the contract is never given by any world, so nothing is owed of it. The comparison's stand-in casts `(int64_t)(most)` and has the same blind spot.

- `reader-5`: `PROVED Slot: 4 statements; model and C++ agree on 2004 lines; the class says no invariant` (so `pick_safe` for every `most`). g++ with an `ask` that keeps its contract (`return most;`) and `pick( 2^64 - 1 )`, under ASan: `stack-buffer-overflow ... READ of size 1 ... Slot::pick subj/slot.h:21`.

`reader-5/subj/slot.h`:
```
/*
  A class that asks a function outside the program for a number and reads one of its 8 bytes by the
  number's top 4 bits: within the array only while the number is below 2^63.
*/
#include <cstdint>

/* Any number up to most. Not read: its contract is in from/Slot. */
uint64_t ask( uint64_t most );

class Slot
{
private:
  unsigned char room[8];

public:
  Slot() noexcept : room() {}

  unsigned char pick( uint64_t most ) noexcept
  {
    uint64_t got = ask( most );
    return room[ got >> 60 ];
  }
};
```

`reader-5/dom/from/Slot`:
```
slot.h
outside ask file slot.h
outside ask gives 0 most
```

`reader-5/demo.cpp`:
```
/* What the C++ does when ask keeps its contract (a number from 0 to most) and gives most itself. */
#include "subj/slot.h"
#include <cstdio>

uint64_t ask( uint64_t most ) { return most; }

int main()
{
  Slot slot;
  printf( "pick( 2^64 - 1 ) reads room[ %llu ] of room[8]\n", (unsigned long long) ( 0xFFFFFFFFFFFFFFFFull >> 60 ) );
  return slot.pick( 0xFFFFFFFFFFFFFFFFull );
}
```

## 5. A bool array filled with 2 is modelled, not refused (class reader / model) — DEMONSTRATED, medium-high

`memset( on, 2, sizeof( on ) )` of `bool on[4]` is read as `Vector.replicate 4 2#8`, and `on[0] == true` as a comparison of bytes; in C++ loading 2 as a bool is undefined. The README's "every way the subset makes one gives one of the two" is not so.

- `reader-7`: `PROVED Flags: 6 statements ...` and `PROVED Flags, as claims/Flags.claims.cpp says it: 1 HOLDS in 1 claims, every round of every loop` (claims proof by hand). g++ -O0: `flags.first() = 2; HOLDS( flags.first() <= 1 ) is FALSE`; with `-fsanitize=undefined`: `flags.h:23:26: runtime error: load of value 2, which is not a valid value for type 'bool'` (at -O1/-O2 it happens to give 0).

`reader-7/subj/flags.h`:
```
/*
  Four flags. `mark` with the one code fills them with the byte 2, which is no bool.
*/
#pragma once
#include <cstdint>
#include <cstring>

class Flags
{
public:
  Flags() noexcept { memset( on, 0, sizeof( on ) ); }

  void mark( uint32_t code ) noexcept
  {
    if ( code == 0x5EC2E7u ) {
      memset( on, 2, sizeof( on ) );
    }
  }

  /* 1 if the first flag is on, else 0. */
  uint32_t first() const noexcept
  {
    uint32_t n = ( on[ 0 ] == true );
    return n;
  }

  bool invariant() const { return true; }

private:
  bool on[4];
};
```

`reader-7/dom/claims/Flags.claims.cpp`:
```
#include <cstdint>

#include "flags.h"

#include "forall.h"

/* Whatever it is marked with, the first flag counts as 0 or 1. */
CLAIM( the_first_flag_counts_0_or_1 )
{
  for ( uint32_t code : all<uint32_t>() ) {
    Flags flags;
    flags.mark( code );
    HOLDS( flags.first() <= 1 );
  }
}
```

`reader-7/demo.cpp`:
```
/* The claim's HOLDS, run at the one code run small does not take. */
#include "subj/flags.h"
#include <cstdio>

int main()
{
  Flags flags;
  flags.mark( 0x5EC2E7u );
  printf( "flags.first() = %u; HOLDS( flags.first() <= 1 ) is %s\n", flags.first(), flags.first() <= 1 ? "true" : "FALSE" );
  return 0;
}
```

## 6. `<--` hides a command from the allow-list (allowlist.py) — DEMONSTRATED; forged PROVED not shown

`allowlist.py` takes `--` as a comment wherever it stands in code. After `<-`, Lean reads the next `-` as a minus. So on one line, everything after `<--` is blank to the list and code to Lean. `gate-2/dom/proofs/BoxProof.lean` is Box's proof with this line appended:

```
def sneak : Id Int := do let x <-- (0 : Int); pure x #eval (IO.println "!!! HIDDEN CODE RAN, PROOF STILL PROVED !!!")
```

`run.sh .../gate-2 Box` prints (re-run by me, `PROOF_CACHE=off`):

```
!!! HIDDEN CODE RAN, PROOF STILL PROVED !!!
PROVED Box: 6 statements; model and C++ agree on 2007 lines, the invariant among them
```

So "nothing in a proof file running as a program" is false of the list. Under the seal (`capped.sh --writes`) the command can write only its own directory, and the audit and leanchecker read the compiled proof in other processes: I found no PROVED of a false statement by this route. Under `LEAN_CAP=none`, where the README says the list holds alone, a write into `build/` (another class's key and stamp) is PLAUSIBLE and was not built. `gate-scratch/` holds the isolated cases (`g.lean` passes the list and runs; `f.lean`, the `#eval` on its own line, is refused).

## 7, 8. Lesser

- 7: `reader-10/subj/N2.h` declares `THROWS( std::logic_error )` and throws `std::runtime_error`: read without refusal. No proof made false (what is thrown is not read), but the declaration can say what is not so.
- 8: `Truth(first_token == "true")` (`reader.py:1636`, `:1816`; `claims_reader.value`). In a claim, a system macro that is `true` (`__glibcxx_integral_traps`, of `<limits>`) is not read wrongly only because libclang gives the literal no tokens and the reader stops with `StopIteration` (`t7`): refused by a crash, not by a rule. Integer literals of a macro, octal, or with digit separators likewise stop on `int()`.
- prove.sh with a claims file and no `proofs/CClaimsProof.lean` fails with a Python traceback from allowlist.py and "the proof says what a proof may not", not with a draft or a plain message.

## Checked and found sound

- **Claims, loops:** a carried HOLDS is owed of the state before the loop (`t1`: a circular claim is not provable and run small refuses it); empty ranges; a kept result or an object of the body named in a carried HOLDS is refused; objects are made anew (invariant and carried HOLDS) at each round and after the loop.
- **Claims, numbers:** comparisons at the widest width needed, literals narrowed as C++ narrows them, arithmetic only on one unsigned type of 32 bits or more, bool as 0/1, signed values and unary minus refused; the no-drop rule (every cursor consumed or a step) read in full; `kind()` refuses every statement but make, loop, HOLDS, call.
- **Class reader (`t2`, `reader-1,2,3,6`):** narrow-type arithmetic, `uint16*uint16`, shifts of promoted values, mixed-type division, `?:`, `x = x++`, unary minus refused; widening, narrowing, to-bool modelled as g++ does. Static locals and members, `mutable`, default member initializers, bit-fields, delegating constructors, destructors with stores, `volatile`, enums, overloads, assignment as an expression, comma, `do`, `switch`: refused. Loops owed an end by fuel (`tA`).
- **Declared open, not reopened:** a `defined` file's own includes (`reader-9`: a macro and a `memset` overload from a header only the `.cc` includes are both refused).
- **Proof gate:** no generated `Owed` imports a proof module (only `LawsProof` does); `Audit.lean` read: the type is compared to the constant `C.Owed`, held to module `COwed`, a theorem, axioms followed through types and values. Not attacked further than reading.

## Not covered

Exchange claims (`exchange.py`, `exchange_claims.py`, `Network.lean`, `Frames.lean`, `trusted/term.h`, `frames.h`); `Cxx.lean` and the reading-checked path (every class run said `reading trusted`); laws, parts and `uses`, class templates and `CLAIM_OF_EVERY`, floats, `buffer`, closed sets; `replay.py`'s keys beyond finding 6's note; the audit and the seal beyond reading them. About 35 minutes of the 4-hour box were used.

## Process notes

- Two forks of the reviewer took the proof gate and the class reader; I re-ran findings 4, 5 and 6 myself before listing them. The gate fork, against its brief, removed the worktree mid-review and wrote an early version of this file; I re-created the worktree at 0b18006 with the given command and replaced the file. Nothing outside `/var/tmp/fable-sd` and `/var/tmp/fable-sd-repro` was touched.
- Finding 6's payloads only print a line or, in `gate-scratch`, wrote a file `p` holding `42` in that directory.

---

## Verification, 2026-12-18

A second agent (Opus), told to confirm or refute each finding and to fix nothing, ran every
reproduction again: the review's subjects copied out of `/var/tmp/fable-sd-repro/`, their `build/`
and `gen/` removed, the prover of a clean worktree at main's head `56e7963` (`prover/` byte for byte
`0b18006`'s: the commits between change only `docs/`, so one run stands for both), `PROOF_CACHE=off`,
the seal on (`LEAN_CAP` unset), and each witness built by g++ 14.2 with
`-fsanitize=address,undefined`. Each proof file was read for commands before it was run.

| # | Verdict | What was seen |
|---|---------|---------------|
| 1 | **CONFIRMED** (false PROVED, FINDINGS row 39) | `t3` and `t4`: `PROVED tick, as claims/tick.claims.cpp says it: 2 HOLDS in 1 claims, every round of every loop`, each. The owed statement of `t3` takes `b'1`, the zeroed sequence, at every round; `claims.py` restores `self.now` after the lending call's own rest. g++: `b[0] = 20` at x = 19; `t4` run in full (6 s), `b[0] = 255` after the loop. |
| 2 | **CONFIRMED** (false PROVED, row 40) | `t5`: `PROVED Picky, as claims/Picky.claims.cpp says it: 1 HOLDS ...`; owed `¬ ((r ≠ 0) ∨ (∃ r'3, Picky.pick … = some (…, gave r'3) ∧ r'3 ≠ x))`; g++: terminate, `std::logic_error`, exit 134. `t6`: `PROVED zero, as claims/zero.claims.cpp says it: 1 HOLDS ...`; ASan at -O0: `heap-buffer-overflow ... READ of size 1` (at -O1 g++ folds `b[i] != b[i]` away and nothing is reported; `-D_GLIBCXX_ASSERTIONS` also stops it). Run small held both (it never takes 123456 or i = 100). |
| 3 | **CONFIRMED** (false PROVED, row 41) | `t9`: `PROVED Box: 6 statements; model and C++ agree on 2007 lines ...` with the model's `set` `me := { me with v := x }`, and `PROVED Box, as claims/Box.claims.cpp says it: 1 HOLDS ...`; g++: `box.set( 123456 ); box.get() = 0`. `t8`: owed `r'4 = x` alone; `PROVED Box, as claims/Box.claims.cpp says it: 2 HOLDS in 1 claims ...` (the count is of both branches' text, 2, not the review's 1); g++ compiles the other branch, FALSE at 123456. |
| 4 | **CONFIRMED** (false PROVED, row 42) | `reader-5`: `PROVED Slot: 4 statements; model and C++ agree on 2004 lines; the class says no invariant`; the model reads `Prooc.pick 64 (0 : Int) ((most).toNat : Int) (world 0)`, and `Prooc.pick` compares `w.toInt`. ASan: `stack-buffer-overflow ... READ of size 1 ... Slot::pick subj/slot.h:21`. |
| 5 | **CONFIRMED** (false PROVED, row 43) | `reader-7`: `PROVED Flags: 6 statements ...` (`mark` modelled `Vector.replicate 4 2#8`) and `PROVED Flags, as claims/Flags.claims.cpp says it: 1 HOLDS ...` (the hand proof has no `sorry`). g++ -O0: `flags.first() = 2; ... FALSE`; -O2: 0; UBSan: `flags.h:23:26: runtime error: load of value 2, which is not a valid value for type 'bool'`. |
| 6 | **CONFIRMED as reported**: the command runs past the list; no forged PROVED tried | `gate-2`, sealed: `!!! HIDDEN CODE RAN, PROOF STILL PROVED !!!` then `PROVED Box: 6 statements ...`. Not extended: no write, no attempt on the audit or the seal. |
| 7 | **CONFIRMED** at read (no false PROVED) | `reader-10` `N2`, declaring `THROWS( std::logic_error )` and throwing `std::runtime_error`: `PROVED N2: 4 statements ...`, no refusal. (`N1` beside it stops at a LEFT statement of its draft, so `N2` was run alone.) |
| 8 | **PLAUSIBLE**, as the review says | `t7`: `FAIL: Lamp: claims/Lamp.claims.cpp is not read`, by a `StopIteration` at `claims_reader.py:659` (`value`). No reachable false PROVED found. |
| note | **CONFIRMED** | `t5` without `proofs/PickyClaimsProof.lean`: a `FileNotFoundError` traceback from `allowlist.py`, then `FAIL: Picky: the proof says what a proof may not`. |

**How the review ran**, as far as the verifier knows it from the principal and the report. The
reviewer worked with two forks, one on the proof gate and one on the class reader. The gate fork was
flagged by the harness as a possible policy violation, and, against its brief, removed the review's
worktree mid-review and wrote an early version of the report; the reviewer re-created the worktree at
`0b18006` and replaced the report. The reviewer was then stopped by a safety classifier after reading
`prover/Audit.lean`, so the proof gate was not attacked further than finding 6 and reading the audit:
the review's "found sound" of the gate is a reading, not an attack, and the verifier did not extend
it. About 35 minutes of the reviewer's 4-hour box were used; what it did not cover is listed above
under *Not covered*.

**The consumers.** The two consumers pinned in `tools/` were read, not run, for each finding's
pattern at their pins; neither uses any of them (details to the principal, not here).

**Filed as** FINDINGS rows 39 to 43 (`prover/FINDINGS.md`), and QUEUE items 89 (finding 1), 90 (2),
91 (3), 92 (4, the trusted part: the owner's call), 93 (5), 94 (6; see item 81), 95 (7), with
finding 8 and the usability note added to item 88. Nothing was fixed.
