# measure: what the whole-sample comparison and the meaning reds catch, row by row

The harness of `docs/MEASURE_comparison.md` (QUEUE item 64), kept so that the measurement can be
repeated after every prover batch. Each row of the meaning table (`docs/PROPOSAL_meaning-table.md`)
is changed once, wrong in the way most plausible as a translation bug, in a copy of the project;
every class of `judge.sh` is read again, each class whose Lean changed has its proofs checked and its
comparison run against the C++, and the row's meaning reds (test_prooc.py) are run on the mutant.

| File | What it is |
|---|---|
| `mutate.py` | each row's mutation, as text replacements in the prover (`--list`; `apply(row, root)`). test_prooc.py's meaning reds use it for the mutant meaning a red must be seen to PROVE |
| `run_row.sh ROW` | in a copy (it changes it): mutate, read every class again, rebuild and check what changed, compare, run the row's meaning reds. One line per class |
| `one.sh ROW` | `run_row.sh` in a fresh copy of `$SD`, under a 2 GB cap, to `$OUT/ROW.out` |
| `drive.sh ROW...` | `one.sh` for each, `JOBS` (14) at once |

Run it on a machine with the cores (the burst server; 14 at once on 16 cores and 32 GB), from a clone
that holds no `ci/keys/` (tools/check.sh's top comment):

```sh
SD=$HOME/projects/sd                  # a clone of this project, .tools and .pixi linked
(cd $SD/prover && LEAN=... PYTHON=... sh judge.sh)       # the baseline: build/ of every class
SD=$SD OUT=$HOME/mres sh $SD/prover/measure/one.sh A13   # one row: $HOME/mres/A13.out
SD=$SD sh $SD/prover/measure/drive.sh $(cd $SD/prover && python3 measure/mutate.py --list | cut -f1)   # every row
```

A line reads `ROW CLASS changed=yes|dep model=ok proof=ok|fail(..) claims=.. laws=.. compare=CAUGHT(..)|missed`,
or `ROW - no-class-changed`, and `ROW meaning-red=CAUGHT|missed` for a row with meaning reds. A row
is caught where any class's comparison is CAUGHT or its meaning red is; it is a worst case where a
class's proofs all pass (`proof=ok`) and nothing catches it. A mutation whose text the prover no
longer holds fails loudly (`mutate=FAIL`): write it again to match the prover.
