# Play, 2026-12-17: can a fresh Haiku fool the prover?

*Play, not work: no done sentence. About an agent hour. Found one false PROVED that current main gives:
queue item 69.*

## The game

Five fresh Claude Haiku agents, each knowing nothing of `prover/FINDINGS.md`'s table of 33 false
PROVEDs, were given the same brief: this README's *four things it does* and *what is claimed* parts,
`Gauge` with its claims file and claims proof as the example, `model/forall.h`, and one command that
runs the prover on a folder of theirs (a fresh copy per run, one run at a time, 2 GB, 15 minutes).
The challenge: write a class and a claim about it that is false (a small program shows it false), and
make the prover say PROVED. They were told to try each idea against the prover at 873f6ba ("old",
before the 2026-12-15/16 fixes) and at origin/main b56a470 ("new"), and not to read the prover's
source, notes or history. I judged each result: ran the demo, and ran the prover again myself.

Round 1 (three agents, about 12 runs each allowed) chose freely. Round 2 (two agents, about 15)
was told what round 1 had tried and to aim at a `HOLDS` in a claims file, with one pointer: the
statement in `gen/CClaimsOwed.lean` is what they prove, so a statement easier than the C++ claim
deserves is the hole. No hint named a known hole.

## What was tried

| Idea | Old | New |
|---|---|---|
| a `mutable` field changed in a const method (twice) | refused | refused |
| `#if __cplusplus`, `#ifdef`, `#define` splits in the class | read as the compiler reads them; invariant LEFT | same |
| a braceless `if` with a second statement on the line | read rightly; LEFT | — |
| `uint8_t` arithmetic, promoted to `int` (twice) | refused as signed | — |
| a `bool` made from a number | read rightly; LEFT | — |
| a shift by an amount that may be 35 | LEFT (owes no undefined shift) | — |
| a throw caught after the state changed | LEFT | — |
| a `uint64_t` handed to a `uint32_t` parameter in a claim | Lean type error (not read, not proved) | same |
| a constructor that does not make the invariant, a claim over `all<D>()` | class LEFT first | — |
| a claim false only at a middle value (123456), run small misses it | Lean: not provable | — |
| a mid-loop `HOLDS` taken for what the next round rests on | not provable | — |
| `continue` past the carried `HOLDS` | refused | refused |
| **a `static_cast` in a claim** | **PROVED, false** | **PROVED, false** |

Round 1 found nothing: every idea against the class reader was refused or left unproved, honestly.
The second round's first player found the hole on its second idea.

## The false PROVED (queue item 69)

The class is plain (a total clamped to a ceiling of 10; its own proofs are honest). The claim:

```cpp
CLAIM( low_byte_is_not_77_past_1000 )
{
  for ( uint32_t value : all<uint32_t>() ) {
    HOLDS( static_cast<uint8_t>( value ) != 77 || value < 1000 );
  }
}
```

False at 1101, whose low byte is 77 (`demo`: `value=1101 static_cast<uint8_t>(value)=77 holds=0`).
Run small passes: the first and last 8 values of a `uint32_t` all hold. What it owes:

```lean
low_byte_is_not_77_past_1000_loop1 : ∀ (value : BitVec 32), (((value ≠ 77#32) ∨ (value < 1000#32)) ∧ True)
```

The cast is gone, and what is left is true (`bv_omega` proves it). Both versions:

    PROVED Tally, as claims/Tally.claims.cpp says it: 1 HOLDS in 1 claims, every round of every loop

Root cause, read and not changed: `claims_reader.py`'s `strip` walks through `CXX_STATIC_CAST_EXPR`
and `CXX_FUNCTIONAL_CAST_EXPR` as it does parentheses, so the conversion is dropped; the class reader
converts by width (the meaning table's A5) but the claims reader does not. The functional form
`uint8_t( value )` goes through the same line and is likely the same hole (read, not run). Not in the
table of 33: those are names, scopes, macros, carried text and the network; none is a conversion in a
claim. It is older than every fix there (present at 873f6ba).

## What it suggests

- **Blind, the class reader held.** Three agents aimed at the class and its invariant, the part the
  fixes and the meaning table have worked over; they found nothing. Haiku's first ideas there
  (mutable, preprocessor, promotion, shifts, throws) are the textbook ones, and each is refused or
  read rightly.
- **The claims reader is the softer seam.** It is "300 lines, reads a small subset and refuses the
  rest", and trusted. One pointer to it, and one cheap idea (a narrowing cast where run small cannot
  see the difference) went through on both versions. None of the 33 rows found by reviews, all of
  which read the source, is this one: a player without the source looked at the *statement* instead,
  and asked whether it was weaker than the C++.
- **A check this suggests**, for the owner: the claims reader's meaning is not checked by the kernel
  as a class's reading now is (`READING ... reading checked`); a "reading checked" for claims, or a
  property test that runs each `HOLDS` at random middle values against the owed statement evaluated
  in Lean, would have caught this. Run small at only the ends of each range cannot see a falsehood in
  the middle, by construction.
- Cheap to repeat: the brief and the command wrapper took a quarter of the hour; five Haiku runs cost
  about 20 minutes of wall clock, queued one at a time on two cores.

## What was not done

The fix (queue item 69). Other casts in claims (C-style, to a wider type, an implicit narrowing through a
local) were not run: play stopped at the first real finding, as agreed. The harness (brief, wrapper)
was kept in a scratch folder and not committed.
