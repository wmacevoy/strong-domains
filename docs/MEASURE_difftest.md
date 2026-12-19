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

This was done the same day, on the branch `difftest-claims`: see *The claims' cases*, below.

The baseline (no bug), seeds 0:80: claims-left 1, left 33, proved 9, proved-with-claims 12,
run-small-false 25, in 1600 s at one job. Seeds 80:240, at three jobs: claims-left 2, left 76, proved 12,
proved-with-claims 32, run-small-false 38, in 1035 s. Over the 240 seeds, 65 cases were PROVED (44
with their claims), and none was seen false: **no finding against main**. At `--jobs 3` on 4 cores
a case is about 6.5 s, so the default 64 seeds take about 7 minutes. That is too slow for `--lite`,
so the lane is its own and runs on burst.

## The claims' cases (2026-12-19, on e68d1f0; its prover is 59f2a2b's)

`difftest.py --claims` makes cases for the claims reader. Each is a class with no wrong method, of
the kinds the draft proves most often, and one or two claims:

- **Loops:** one loop (or `all<uint8_t>()`); two nested, the inner one at times `all<bool>()`; or
  one with the object made before it, so that its state is carried from round to round.
- **Calls:** handed a loop's variable, twice to `put( i, v )`.
- **The HOLDS:** comparisons (`== != < <= > >=`), `&&`, `||`, `!`, `?:`, and numbers made with
  `+ - % &`.
- **True or false, and where:** each is said at a trap, a tuple of the loops' values out of run
  small's sight: the outer loop at least 8 from its ends, the inner loop at an end or inside. g++'s
  sweep gives the value there, and the claim is true or false there alone. g++ labels each claim
  before the prover sees it.

Eighteen bugs were planted in the claims' reading: C1 to C9 in `claims.py` and R1 to R9 in
`claims_reader.py`. Each is listed with its exact text in `prover/difftest/planted.py`, and
`prover/difftest/measure.py` reruns the measure (`--check` says whether each can still be planted).
Seeds 0:40, one job each, on a 4-core server:

| Bug | File | Changed | Found |
|---|---|---|---|
| C1 | claims.py | `==` owed as `<=` (the M19 above) | 3rd case (192 s) |
| C2 | claims.py | a loop's last value left out (the M20 above) | 21st case (670 s) |
| C3 | claims.py | a loop's first value left out | 3rd case (192 s) |
| C4 | claims.py | `&&` owed as `\|\|` | 7th case (353 s) |
| C5 | claims.py | `<` owed as `<=` | not in 80 |
| C6 | claims.py | `!` dropped | seed 43 (4th case of 40:80, 266 s)\* |
| C7 | claims.py | `&` owed as `\|` | 5th case (409 s) |
| C8 | claims.py | `-` owed as `+` | not in 80 |
| C9 | claims.py | `?:` its sides swapped | 7th case (352 s) |
| R1 | claims_reader.py | `&&` read as `\|\|` | 7th case (355 s) |
| R2 | claims_reader.py | `all<bool>()` is `false` alone | not in 80 |
| R3 | claims_reader.py | a loop at its first value alone | not in 40: 31 of 40 refused (proves less) |
| R4 | claims_reader.py | `!` dropped | not in 80: 10 of 40 refused |
| R5 | claims_reader.py | a method's bool read negated | 39th case (1230 s) |
| R6 | claims_reader.py | a call's arguments reversed | not in 80 |
| R7 | claims_reader.py | a literal read one more | 10th case (371 s) |
| R8 | claims_reader.py | `a - b` read as `b - a` | not in 80 |
| R9 | claims_reader.py | `?:` read swapped | 7th case (357 s) |

**11 of 18 were found at first**, ten of them in the first 40 seeds. Every find is a false PROVED that only
the witness saw: `holds-false` after `proved-with-claims`, a claim false at its trap. Nothing in
prove.sh looks there. C1 and C2 are the M19 and M20 that the classes' cases never found.

\* Seeds 40:80 were run on a variant that also wrote a call as a loop's init-statement. That shape
was taken out again: a class's claims compile as C++17 (`prove.sh`, `-std=c++17`), which refuses
it, so its cases were `other` (6 of each 40). The round-4 review's finding 7 is of an exchange's
claims, which compile as C++20, and this lane makes no exchange. The `if` with an init-statement
of its finding 9 is C++17, and would fit the classes' cases; it is not added here, as it is QUEUE
127 on main and would only refind it.

Not found, and why, read from the generator:

- **C5, C8 and R8** need a form that is drawn rarely. C5 needs `<` in a false claim at its trap
  (about 2 in 100 claims). C8 and R8 need a `-` whose value decides the claim.
- **R2** needs an inner `all<bool>()` with its trap at `true` and the claim false there (about 2
  in 100 claims).
- **R6** needs `put` handed two different values, in a claim that reads what it stored.
- **R3 and R4** are refused in most cases: the reader then proves less, which is safe.

**After the draw was made fair** (each claim given a focus: `<` false at its trap, a `-` that
decides, `!`, `all<bool>()` false at `true`, what `put` stored; and a false claim made true under
the likely misreading, worked out by g++), the six were run again over seeds 0:40:

- **C5** was found at the 8th case (357 s), and **R2** at the 25th (847 s). Both ran on the
  weights alone.
- **C8** was found at the 5th case (394 s), and **R8** at the 2nd (318 s). Both ran on the weights
  and the misreadings, commit 1a51597.
- **R4** was not found: 17 of 40 cases refused, so it proves less.
- **R6** was not found: no case drew a claim of `put`. Commit f20c4af gives every case with an
  array `put` and `at`. Its rerun (R6, C5, C8, R8, R2, R4, C1 and C2, and a baseline) was cut short
  at 6 cases each, with no find yet, when make was rebooted. It is the next step.

So **15 of 18** claims bugs are found. Each later generator is one more step from the commit of the
first table, so a rerun of all 18 on f20c4af would give one table of one generator.

The draw is set by `wide_shape`, `put_shape`, `wide_probe` and `make_claims_wide`.

**The baseline (no bug):** seeds 0:40 on 1a51597 and 0:40 on the weights alone had no finding.
Seeds 0:48 gave claims-fail 22, proved 9, proved-with-claims 15 and
run-small-false 2. Every claim false at its trap was declined (claims-fail), and none was seen
false: **no finding against main**. Seeds 0:40 again, on the variant, also had no finding. At 3
jobs on 4 cores a case is about 9 s, so `DIFFTEST_CLAIM_SEEDS=0:64` adds about 10 minutes.
