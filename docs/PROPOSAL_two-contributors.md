# Proposal: ground rules for two contributors to the prover

*(A proposal, 2026-12-16, drafted by an agent for the owner; **decided the same day**, below. The
owner, 2026-12-16: "i think lwext4 is next, which means there may be two contributors to the
strong-domain code base. is there some ground-rules to cover first? and i imagine a refactor wait
unless that is done." Each rule says whether the repository already has it, cited, or whether it is
new.)*

## Decided

The owner, 2026-12-16, verbatim: "yes to all three questions in the two-contributors proposal".

| Question | Answer | Where it is written |
| -------- | ------ | ------------------- |
| 1. Scope: the prover serves other programs, with gosh still the mission's subject | yes: goshlib and lwext4 are *consumers*, not subjects | `docs/REQUIREMENTS_v13.md`: the glossary's *consumer*, REQ13/CON-1 (no consumer's names, parts, reasons or code in the prover), *Scope decisions* |
| 2. The gate: every consumer's lane at its pin for a merge that changes `prover/`, superseding "narrow check per merge, full at pin moves" (2026-12-13) for those merges only | yes | REQ13/CON-2; `CONTRIBUTING.md`, *Check it* |
| 3. lwext4's principal: queue items only, or a part of the prover's shape | queue items only; the owner holds the shape | REQ13/CON-3 |

The rules below are adopted as lines in `CONTRIBUTING.md`, *Two or more contributors*, each with its
requirement. What is still to build is queued (`docs/QUEUE.md`): goshlib's lane, prover versions,
lwext4's lane, and row 63 brought current. The rest of this text is the proposal as written.

## First, a collision with the requirements

`docs/REQUIREMENTS_v12.md`, *Scope decisions*: "The subject is gosh alone — the mission names it";
REQ1/MISSION-1: "the goal is to learn from proving the boundaries of gosh". goshlib already proves its
classes by this prover (its `tools/prover.commit`, at `a32a461`), and lwext4 would be a third
program, with a principal of its own. Until a new version says so, a consumer other than gosh is
outside the requirements (SE1/R9, SE1/W14). Question 1 below.

## The refactor finishes first

| Claim | What the repository says | Status |
| ----- | ------------------------ | ------ |
| Queue 63 (`Cxx.exec`, family by family) is in progress | `docs/QUEUE.md` row 63 says "ready, after item 62"; but its slice 0 is on main (`1996247`, "QUEUE item 63, slice 0") | row stale: should say in progress |
| The remaining families take 2–4 agent days | row 63's estimate is "range: 1 to 3 weeks (item 25's, not re-measured)" | the two disagree; neither measured |
| The remaining families are loops, arrays and views, calls between classes, constructors | row 63 orders them "expressions, calls, statements, a class's declarations, claims" | same ground, the queue's words differ |

**Proposed rule (new):** until 63 is met, a consumer other than gosh files its gaps as queue items in
`docs/QUEUE.md` and changes no file under `prover/`. Why: 63 rewrites how every construct is read;
a second hand changing the reader meanwhile is two batches touching one seam, and each would be
re-done (SE1/D15, SE1/A6). What it costs: lwext4's first gaps wait for 63, so lwext4 starts with its
reading and its lint, not its proofs. What would show it wrong: a gap lwext4 needs that no family of
63 touches (then it may go first, as its own batch).

## The rules

| # | Rule | Why | Today | Cost | Shown wrong if |
| - | ---- | --- | ----- | ---- | -------------- |
| 1 | **The queue is the only way in.** A consumer's gap is a queue item; an item's status "in progress" is the lock; one prover batch merges at a time | Two workers must not take one task (SE1/W10); a batch is one change for a set of gaps (SE1/A6) | exists in part: items 45, 56, 60, 61 are adopters' gaps, filed so; "one prover change for the set" is the practice (`prover/FINDINGS.md`, 2026-12-16 entry); the lock and one-at-a-time are not written | none new | two batches wait on each other often enough that the queue, not the prover, is the bottleneck |
| 2 | **Each prover batch passes every consumer at its pin, as a lane of the gate**: `--gosh` today; goshlib's lane next; lwext4's when it pins | The neighbouring ring gives the verdict on a change inside (SE1/D15). Evidence: `5c3ac32`: the `--gosh` lane failed from `566e504` and no one saw, "No CI ran this lane (SE1/U7)". And (the principal's account, not in the repository): on 2026-12-16 a batch refused `volatile` (`prover/FINDINGS.md`, *reader.py*), passed the gosh lane, and would have broken goshlib, whose Key wipes through volatile pointers; only a grep found it | **collides with an owner decision**: `CONTRIBUTING.md`, the owner 2026-12-13: "yes, narrow check per merge, full at pin moves". Proposed: lanes for a merge that changes `prover/`, `--narrow` for the rest | `--gosh` alone: not recorded in the repository (measure it once); `--gosh-lint` 210 s cold; `--lite` 979 s. Lanes run side by side (`tools/check.sh`), so the gate takes the longest lane, not the sum, if memory holds (two lanes were killed at 4 GB, 2026-12-13): on burst, `--mem 2G` each | a quarter's lane failures are all ones the consumer's own pin move would have found as cheaply |
| 3 | **A change that refuses what a consumer uses is announced**: a line in a prover changelog, and an item in that consumer's queue; never found by its pin move | A refusal found at a pin move is found by the wrong person, late (SE1/H9, SE1/O11) | does not exist: no `CHANGELOG`, no tags. `prover/FINDINGS.md` records refusals, but by date, not by version | a line per refusing batch; finding which consumer uses the refused thing is rule 2's lanes, or a grep where there is no lane | consumers move pins and nothing they used was ever refused |
| 4 | **No consumer's names, parts or reasons in the prover**: it is general, each consumer specific | Each consumer's specifics in a shared tool raise every other consumer's carry (SE1/D12), and make it read as one program's (SE1/D9) | **not written as a rule** (the owner has said it: "never write gosh's parts, names or reasons into the prover"). Written for a piece: REQ8/PRO-3, the network and cipher "name no program". Held in practice: a grep of `prover/` finds "gosh" only in `test_prooc.py`'s case names and comments, and `trusted/README.md`; "goshlib" nowhere | a line in `CONTRIBUTING.md`; the test comments citing gosh as a case's origin may stay (they are why, not what) | a general construct cannot be named without its consumer, often |
| 5 | **Each consumer pins the prover** (its own `tools/prover.commit`) and moves its pin on its own drift run; the prover pins each consumer for its lane (`tools/<consumer>.commit`) | Main reaches nothing until a consumer moves its pin (`CONTRIBUTING.md`); each side changes on its own day (SE1/O2) | exists for gosh both ways: `tools/gosh.commit` here, gosh's `tools/prover.commit`; goshlib pins the prover (`a32a461`), the prover does not pin goshlib | a pin file per consumer here, moved by whoever moves the lane. Drift is real: `tools/gosh.commit` is held at `823bf95` because a later gosh does not build in this lane's copy (`5c3ac32`) | a lane's pin falls so far behind that it tests a consumer no one runs |
| 6 | **Prover versions**: a tag `prover-vMAJOR.MINOR` on main at a batch merge, and `prover/CHANGELOG.md`, one entry per tag: what is refused now, what is read now, a consumer's queue item for each refusal. A consumer pins a tag; a commit stays allowed | Version in the pieces its users use (SE1/D15, SE1/R10); rule 3 needs somewhere to write | does not exist; queued in part as item 45 (g), "a prover version" (`docs/QUEUE.md`; `docs/ADOPTING.md`: "There is no release to install yet") | smallest form: a tag and a file, no release process, no package. MINOR for what is read now; MAJOR for anything refused | consumers keep pinning commits between tags |
| 7 | **One rented machine, shared**: one burst server; a worker that did not bring it up uses only `burst run --isolated`, never `burst extend` or `burst down`; the one that brought it up runs `burst down` before its deadline | A server deleted at its deadline is not saved, so the build cache is lost (the owner's burst notes); one person's extend spends the month's $30 for all | **new to the repository**: `tools/check.sh` says how a heavy run goes to burst (an isolated copy with no `ci/keys/`), not who owns the server | none | two principals both need the server at once and one waits more than the work saves |
| 8 | **No consumer's code into the prover**; the prover is MIT (`LICENSE`) | The licences differ: gosh GPL-3.0-or-later (REQ12, *Security, law, and ethics*), goshlib MIT (its `LICENSE`), lwext4 said BSD (not checked here; check each file's header at its pin) (SE1/R8) | exists for gosh: `CONTRIBUTING.md`, "Nothing written from gosh's code goes into oopc", and REQ12: a model written from gosh "is not a derived work" (the client, 2026-12-03). Not said of other consumers | a line in `CONTRIBUTING.md` naming every consumer and its licence | a sample the prover needs can only come from a consumer's code |
| 9 | **The owner holds the shape.** With two principals pulling on the prover, this repository's `docs/QUEUE.md` and `docs/FINDINGS.md` are where they meet; no third principal for the prover unless the owner says so | One person holds the shape and says no (SE1/D9, SE1/H1) | exists: REQ12, *Fundamental shape*, "Held by: Warren MacEvoy"; the third principal is not addressed | the owner's attention per batch, as now | the owner becomes the queue's bottleneck (SE1/H11) |

## The smallest first step

If the owner says yes: (a) mark row 63 in progress; (b) add rules 1, 4, 7 and 8 to
`CONTRIBUTING.md` as lines; (c) measure `--gosh` once and write its time beside the others; (d)
goshlib's lane as rule 2 asks (in hand); (e) the tag and `prover/CHANGELOG.md` at 63's first batch
merge. Rules 2 and 6 wait on questions 2 and the owner's word; a new requirements version waits on
question 1.

## Questions for the owner

1. **Scope.** REQ12 says "The subject is gosh alone". Does a v13 make the prover serve other
   programs (goshlib now, lwext4 next), with gosh still the mission's subject? Recommended: yes, and
   lwext4 joins as a consumer, not a subject.
2. **The gate.** For a merge that changes `prover/`, every consumer's lane at its pin, superseding
   "narrow check per merge, full at pin moves" (2026-12-13) for those merges only? Recommended: yes;
   two misses in three days: gosh's lane red from 2026-12-14 to 12-16 unseen (`566e504`, found in
   `5c3ac32`), and the volatile refusal, which no lane of goshlib's could catch because none exists.
3. **A third principal.** Does lwext4's principal file queue items only, or also hold a part of the
   prover's shape? Recommended: items only; the owner holds the shape.
