# Measure: the differential tester (`prover/difftest.py`) on planted meaning bugs

Written by Claude Opus 5.5 on 2026-12-19, for QUEUE item 134 (strong-domains issue #8, *Before the
next big attempt*, item 2). Run, not read: every number below is the output of a run on a burst
server (cpx31, 4 cores), of the branch `difftest` (the prover as on `origin/main` at `ee55bf4`).
The planted bugs were made in scratch copies of `prover/` and are not committed.

## What the tester is

A test lane (`tools/check.sh --difftest`), never part of the prove step (the owner, 2026-12-17:
"fuzzing is tests. proofs are proofs."). For each seed it makes one small class and a claims file:

- **The class:** an array of 1 to 16 elements and its count (`n <= N`), a bounded number (`x <= K`,
  K from 0 to 2^32 - 2), a free 64-bit number, and two to four methods drawn from fourteen kinds
  (push, pop, an indexed read, set, add, tick, divide, shift, narrow a 64-bit value, a signed index,
  a hash, getters). Each method comes in safe forms; in half the cases one of them (never two: two hide each other,
  as a case is PROVED only if every statement is) comes in a form wrong at an edge only: `n <= N` for `n < N`, `i + 1 <= n` (0 at i = 2^32 - 1), `v + 1 > K + 1` (wraps), `d != 0 || x == 0`
  (0 / 0), `s & 63` on a 32-bit number, a low byte tested for a 32-bit value, a negative index. Each
  piece names the meaning-table rows it exercises (`docs/PROPOSAL_meaning-table.md`).
- **The claims:** one to three, each a loop over a range of 64 to 2048 values (placed around 0, K,
  N, 2^31 or 2^32 - 1), calls on a new object, and one `HOLDS` of a const method's result against a
  bound. The bound is g++'s: the claim is swept over its whole range first. It is given tight (true)
  or one off (false only where the bound is reached).
- **Proved as an adopter proves:** `prove.sh` and `draft.py`'s automatic proof, nothing written by
  hand; a case is PROVED only where the draft closes every statement.
- **The oracle, after a PROVED:** g++ with `-fsanitize=address,undefined` builds the class and runs
  (1) a seeded walk of 300 objects, 100 calls each, three in four arguments an edge, `invariant()`
  after each call; (2) every claim PROVED, over every value of its range. A sanitizer report, a false
  invariant or a false `HOLDS` is a finding. So is a proof that held where the prover's own
  comparison then failed the class (the model and the C++ differ, or the C++ stops under the
  sanitizers on the comparison's script, or run small stops in a class already PROVED): the proof
  is then of a model that is not the C++, and only this lane gave the prover that class.
- **A finding** is minimized (each method and claim taken away while the finding stays) and its
  files kept in `build/difftest/findings/SEED/`.
- **It refuses to start** when the prover does not prove a fixed safe class (seed 0's safe
  methods): a lane whose every case is refused for a broken prelude would pass having tested
  nothing. Seen once: a planted bug whose prelude did not compile gave `cannot start`.

What it leaves out, by construction: loops (no loop's lemma is closed by `draft.py`, so a class with
one is never PROVED here; seen in every case with one); throws, ends, `pre`, views, windows,
exchanges, used classes, and every textual form (macros, directives, attributes), which are where
most of FINDINGS rows 39 to 73 are. And the walk finds only what a reachable state shows: a method
wrong only in a state no call sequence reaches (a `tick` past a K of 2^31) is safe as run.

## The measure (2026-12-19, on ee55bf4)

Twenty meaning bugs were planted, one at a time, on a scratch copy of `prover/`. Each is a one-line
change to how a meaning-table row is read or modelled. The lane was then run with
`--first --no-start-check`, at one job, on a 4-core server. Each case is about 20 s there; the
same cases at `--jobs 3` take about 6.5 s each.

A find is any finding verdict on the first case that has one. Two passes were run. The first is
the lane as committed. In the second, the witness alone: prove.sh's comparison is turned off, as it
is for a class marked `compared no`, so only the g++ witness can see the bug.

| Bug | Row | Changed | Found, lane as committed | Found, witness alone |
|---|---|---|---|---|
| M1 | A13 | ProocCore `get` gives element 0 at i = n | seed 34 (5th case of 30:100, 165 s): compare-stops | not in 30 |
| M2 | A13 | ProocCore `set` accepts i = n | not in 100 | not in 30 |
| M3 | A16 | `+` saturates | seed 14 (15 cases, 310 s): compare-differs | not in 30 |
| M4 | A23s | a signed comparison read unsigned | seed 12 (13 cases, 330 s): compare-stops | seed 12 (313 s): sanitizer, index out of bounds |
| M5 | A5 | no sign extension when widening | not in 100 | not in 30 |
| M6 | A20 | `>>` by a literal is arithmetic | seed 10 (11 cases, 256 s): compare-differs | not in 30 |
| M7 | A21 | a shift by the width is defined | seed 2 (3 cases, 82 s): compare-stops | seed 2 (103 s): sanitizer, shift exponent 64 |
| M8 | A19 | division by 0 is defined | seed 0 (1 case, 124 s): compare-stops | seed 0 (134 s): sanitizer, division by zero |
| M9 | A26 | a condition tests the low byte | seed 51 (22nd case of 30:100, 539 s): compare-differs | not in 30 |
| M10 | A10 | a named constant read one more | not in 100 | not in 30 |
| M11 | A1 | a literal loses its top bit | seed 5 (6 cases, 140 s): compare-differs | not in 30 |
| M12 | C4 | a local starts at 0 | seed 3 (4 cases, 177 s): compare-differs | seed 12 (306 s): sanitizer, index out of bounds |
| M13 | D5 | the invariant is `True` | seed 7 (8 cases, 160 s): compare-differs | seed 7 (142 s): invariant false |
| M14 | C2 | `++` adds 0 | seed 6 (7 cases, 217 s): compare-differs | seed 9 (318 s): invariant false |
| M15 | A25 | `!` dropped | not in 30 | not in 30 |
| M16 | A23 | `<=` read as `<` | not in 30 (every case LEFT) | not in 30 (every case LEFT) |
| M17 | A6 | narrowing saturates | seed 3 (4 cases, 177 s): compare-differs | seed 7 (157 s): invariant false |
| M18 | A15 | `^` read as `\|` | seed 10 (11 cases, 258 s): compare-differs | not in 30 |
| M19 | F8 | a claim's `==` read as `<=` | not in 30 | not in 30 |
| M20 | F4 | a claim's upper bound read as `<` | not in 30 | not in 30 |

In the lane as committed, 13 of 20 were found. Eleven were found in the first 30 seeds, at a median
of 7 cases (a median of 177 s on one core), and two more on seeds 30 to 100. With the witness
alone, 7 of 20 were found in 30 seeds.

What the tester adds on top of the comparison, said plainly:

- **With the comparison on, every find was the comparison's own.** Each of the 13 was prove.sh's
  comparison failing a class that only this lane gave it. None was a false PROVED that only the
  witness saw. So the lane's value there is feeding the comparison new classes: small ones, at
  the edges where the meaning rows differ.
- **The witness alone is the net for classes marked `compared no`,** and for anything the
  comparison's script does not run. With the comparison off it found 7 of 20, every one by a
  sanitizer report or a false invariant.
- **M16 is safe as found:** with `<=` read as `<`, the draft closed no case. The prover proved
  less, never something false.
- **M5, M15, M10 and M2 need forms the generator makes rarely or never.** M5 (sign extension) needs a
  signed widening, M15 (`!`) a negated condition on a path the walk reaches, and M10 a named
  constant. M2 (a write at the array's end is a no-op) needs a write at index N, which only a
  wrong `push` makes, and none of those reached a PROVED in 100 seeds.

**The gap that matters most is the claims reader: M19 and M20 were never found.** The rounds' false
PROVEDs were often there. The reason is now clear:

- Run small runs each claim at the first and last 8 values of each loop. A claim false at an end
  fails there, and the prover declines; that is safe.
- M20 (a claim's upper bound read as `<`) leaves out only the top value, which run small always
  runs. So on a claim whose loop variable is the bound, M20 can only make the prover decline.
- A false PROVED from the claims reader needs a claim false only inside its range, away from both
  ends. These generated claims never are. Their bound is g++'s, tight or one off where it is
  reached, and with ranges centred on the edges it is reached at an end.

Widening to the claims reader would take:

1. **Claims false only inside their range,** as `prover/hunt_names.py` makes by hand (a value
   such as 5000, outside run small's ends). Then each widening below is tested where run small
   cannot see it.
2. **`HOLDS` with `&&`, `||` and `==`.** `==` on a result constant at the ends and different
   inside is what M19 needs.
3. **Nested and sequential loops, `all<T>()` over bool and narrow types, and calls with the loop
   variable in more than one argument.**
4. **A planted-bug set for `claims.py` and `claims_reader.py`**, one per form, measured as above.

That is about an agent day, and it was not begun in this one.

The baseline (no bug), seeds 0:80: claims-left 1, left 33, proved 9, proved-with-claims 12,
run-small-false 25, in 1600 s at one job. Seeds 80:240, at three jobs: claims-left 2, left 76, proved 12,
proved-with-claims 32, run-small-false 38, in 1035 s. Over the 240 seeds, 65 cases were PROVED (44
with their claims), and none was seen false: **no finding against main**. At `--jobs 3` on 4 cores
a case is about 6.5 s, so the default 64 seeds take about 7 minutes. That is too slow for `--lite`,
so the lane is its own and runs on burst.
