# Contributing

How to work on this repository — for a new teammate and for an agent, who both arrive knowing
nothing
([SE1/A3](https://github.com/wmacevoy/software-engineering/blob/v1.9/guide/10-agents.md#a3)). A
change that makes a line here untrue updates it in the same change.

## Run it

- **Prerequisites,** all this project's own (since 2026-11-21; before, oopc's Python and a Lean
  unpacked by hand):
  - **Lean 4.36.0:** `tools/lean.sh` fetches the release into `.tools/` (about 600 MB, 3 GB
    unpacked; not committed), checked against the digest GitHub gives, and prints its path. Or set
    `LEAN` to any `bin/lean` of that version. No Lean packages are needed; the check refuses any
    other version. gosh's `tools/proofs.sh` finds it here too, when this project is beside gosh.
  - **A Python with libclang:** `pixi install` makes one in `.pixi/` (`pixi.toml`), which the
    check uses. Or set `PYTHON` to one that has `import clang.cindex`.
  - **A C++ compiler** (`c++`, C++17).
  - **For the whole check, a checkout of gosh beside this project** (`../gosh`, or set `GOSH`),
    with its `core/` submodule. The check proves gosh at the commit `tools/gosh.commit` names, in
    a copy of its own (`build/gosh-at-COMMIT`), built there once per commit (`tools/build.sh`,
    a few minutes; its log `build/gosh-build.log`). So gosh may be worked on while it runs. A
    prover change gosh needs moves both pins: this one, and gosh's `tools/prover.commit`.
  - **For goshlib's lane (`tools/check.sh --goshlib`), a checkout of goshlib** (`../goshlib`, or
    set `GOSHLIB`) that has the commit `tools/goshlib.commit` names, or can fetch it. goshlib is
    private, so this lane runs only where someone with access has put a copy (see *Check it*).
- **The image** (`tools/image/Dockerfile`): Lean (what the prover uses of it, `tools/lean-slim.sh`:
  about nine tenths of the release, leanc and its clang included), the Python with libclang
  (pinned, `libclang==18.1.1`), a C++ compiler and git, on Ubuntu 24.04. A program's CI runs its proofs in it, so nothing is fetched
  for them per run. `.github/workflows/image.yml` builds and publishes it to GitHub's registry as
  `ghcr.io/wmacevoy/strong-domains-prover:lean-4.36.0` when what it is made of changes, on main; a
  program names it by digest. Not yet published (2026-11-21): that needs this repository pushed.
- **Build, run:** there is nothing to build or run but the check.
- **Reset to a known state:** `rm -rf build prover/build` — everything in them is rebuilt by the check.
- **Temporary files:** make's `/tmp` is memory (a tmpfs, filled on 2026-12-19). Every temporary file here
  follows `TMPDIR` (`mktemp`, Python's `tempfile`; nothing names `/tmp`), and `tools/check.sh` sets it to
  `build/tmp` on disk when the caller has not; run a test or `prover/` script alone with `TMPDIR` set the same.

## Check it

- **While working: your domain's check,** `tools/check.sh DOMAIN...` (`tools/check.sh --domains` lists
  them; a domain is a namespace, `prover/README.md`, *The unit is the domain*): its members read and
  proved, each after what it uses, what is generated of them as committed, and the red cases that name a
  member; nothing else. It ends by naming the domains that use it, which it did not run: theirs is owed
  where a boundary or a claim changed. Measured 2026-12-30 on make (2 cores): `tools/check.sh Jars`, 220 s
  (18 s the proofs, from a warm cache; the rest its 26 red cases). The plain `tools/check.sh` names no unit and
  refuses to start (until 2026-12-30 it was the whole check, with gosh's proofs).
- **The prover's whole check:** `tools/check.sh --lite`: the prover's own tests alone, every domain's
  (not the working command: until 2026-12-30 this line said "While working"). Their cases run at once,
  as many at a time as the machine has cores (`TEST_JOBS=1`: one at a time; QUEUE item 80). Measured
  2026-12-18, on a cpx51 (16 cores), each alone on the server: before, at `56e7963`, 6,004 s (the
  judge 869 s, `test_prooc.py` 4,957 s one case at a time); after, 1,460 s (the judge 863 s,
  `test_prooc.py` 415 s, 372 cases 16 at a time), 5.7 GB peak used. On make (2 cores), `test_prooc.py`
  6,222 s one at a time (at `8affdf0`), 5,210 s two at a time. What is left is one at a time: the
  judge (`prover/judge.sh`) and, in the tests, `hunt_code.py` (413 s, the longest case).
  Since 2026-12-18 (strong-domains issue #8, item 2; QUEUE item 96, branch `prover-judge-fast`):
  the judge proves its classes side by side (`prover/prove_many.py`; `JUDGE_JOBS=1`: one run of
  `prove.sh`, as before), and a test case whose text and every file it read are as when it last
  passed here is not run again (`prover/testkeys.py`; only with `TEST_KEYS=on`, since 2026-12-29, and `strace`, else every case runs;
  `PROOF_CACHE=off` runs every case). Both: `prover/README.md`. Measured on a cpx51 at `ee55bf4`
  (before), each alone: `--lite` cold 1,960 s (the judge about 1,050 s, the tests 534 s, the exchange,
  frames and tutorial checks after them, one at a time, about 370 s), and after a change of one red
  case's expectation 1,505 s. After: the judge cold 163 s (its classes read side by side in 30 s,
  then proved), the same verdict. A case run under `strace` the first time is slower (hunt_code.py
  600 s, from 413 s); `--lite` after, cold and uncached: 1,443 s with gosh's lane beside it (the gate at `fce47cf`, 2026-12-19);
  with the cache on after a one-file change, not yet measured on a cpx51.
  `tools/check.sh` sets `TMPDIR` to `build/tmp` when the caller has not set one, and a keyed suite
  keeps each case's copy and trace under `TMPDIR` (else `/var/tmp`), removed once the case's key is
  written (the keys themselves: `prover/build/tests/`): on a /tmp that is memory, 16 cases at once
  filled make's (2026-12-19). **A cache hit is proved already** (the owner,
  2026-12-19: "a cache hit is proved already. a release CI that discovers any cache mistake is a stop
  and repair before any other (not cache failure) error."): a merge's gate may use the cache, and a hit
  there stands as PROVED (a test's as passed), the same as a run; a cache mistake is repaired in the key
  or in what `build/` keeps, never by counting a hit for less. A release's gate and CI run with
  `PROOF_CACHE=off` (every case run, no verdict reused, no case traced), and where a verdict of theirs
  differs from the cache's for the same commit, that is reported first and repaired before any other
  failure (as the principal reads the rule, 2026-12-19; no tool compares the two yet: QUEUE 136).
  What the two caches reach (seen 2026-12-29, `prover/FINDINGS.md` row 99): a test's key holds, by its text,
  every script of `prover/` its run read (23 of them for a red case: `reader.py`, `prove.sh`, `prooc.py`,
  `testkeys.py`, ...), so a change to any of them, a comment too, misses the key of every case that runs
  `prove.sh`: the tests' keys serve a run again of the same tree, or a change outside those scripts. And a
  proof's key (`replay.py`) is kept in the `build/` of the directory proved in, which a case's copy of
  `prover/` starts without: it serves the judge and the consumers' lanes, and no test case (QUEUE 145).
  Since 2026-12-29 a third reaches the cases: the store (`PROOF_STORE`, a directory; `prover/README.md`,
  *The store*) keeps the verdict of each run of Lean, the audit and leanchecker, accepted or refused,
  under a key with no path in it, for every copy of `prover/`; and the tests' keys are made only where
  `TEST_KEYS=on` asks (tracing cost a small case more than its Lean did). A release's check and CI run
  with `PROOF_CACHE=off`, which reads and writes no store (the owner's rule: a release's CI is where a
  cache mistake is found, first); a merge's checks run with the cache and the store on
  (`tools/gate.sh cached` sets `PROOF_STORE` to `GATE_DIR/store` where the caller set none) (the
  principal, 2026-12-29).
  The judge holds the compiled audit to the interpreted one, a run of Lean a proof that no key covers,
  only as the whole check runs it (`judge.sh --interpreted`: a pre-release's; the owner, 2026-12-29: "can
  that be done on a pre-release?"); `--lite` and a merge's gate do not, and the judge's last line says which. Superseded the
  same day: "every gate runs `PROOF_CACHE=off`" (the principal, in `102e83c`). The push CI
  (`check.yml`) sets `PROOF_CACHE=off` too: a fresh runner has no cache to hit, and tracing pays only
  where a key will be reused: on a fresh clone it is cost alone (`one_walk` ran over 35 min under
  `strace` at a gate on a cpx51). A merge that changes the cache itself (`replay.py`, `testkeys.py`,
  what `prove.sh` keys or keeps) is gated uncached (the principal, 2026-12-19).
- **What a merge is held to** (REQ16/CON-2; since 2026-12-30): your own cases, and nothing you wait
  on. Main is held by prediction, and a consumer's pin by proof (the owner, 2026-12-30: "there is the
  branch prediction idea: assume they pass, and patch if not."; and 2026-12-29: "what lets coders move
  on instead of sit on their hands?").
  - **Branch from `origin/green`,** not `origin/main` (`git fetch origin && git switch -c NAME
    origin/green`): green is the last commit of main where the checks passed. Between a merge and its
    check, main may be red.
  - **Merge on your own cases, by name,** seen red and green: the cases the change is about
    (`CASE="WORD..."` of `prover/test_prooc.py`, below) and the check of each domain you touched
    (`tools/check.sh DOMAIN...`, above; a lesson's class, `course/prove.sh NAME`). Then merge and push; docs merge as they are.
  - **Then start `tools/green.sh`, detached, and go on to the next thing**
    (`setsid tools/green.sh > build/green.log 2>&1 &`). It checks `origin/main` at its commit, in a
    clone of its own: `./se --doctor`, the narrow check with no NAME, and where `prover/` differs from
    green's, the consumers by content and the lane of each consumer whose proofs that leaves owed (the
    next two lines). All pass: it moves origin's branch `green` to that commit, a fast-forward, says
    `green: COMMIT (S s)`, and looks again, in case main moved. One run at a time in a checkout: a
    second start says one is running and exits 0. Nobody waits on it; no service, timer or CI runs it.
    Seen 2026-12-30 on make, in a scratch clone with a scratch origin: nothing under `prover/` changed,
    green moved in 748 s (the narrow check); a class of the prover's own broken (Gauge), RED in about
    150 s, by the narrow check's name, and green stayed; a reader change that altered one class of
    goshlib's, the consumers' reading then goshlib's lane (542 s), and green moved in 1,520 s; green
    at main already, said at once.
  - **RED is patched before anything else merges on what it touched.** `green: RED at COMMIT: <the
    failing check's last line>; commits since green: ...` (exit 1; kept in `build/green.red`) moves
    nothing and edits nothing. Whoever merged, or the principal, patches forward or reverts on main,
    and starts it again.
  - **A pin moves only to green:** a consumer's `tools/prover.commit` to `origin/green` or a commit
    before it (`git merge-base --is-ancestor COMMIT origin/green`).
  - **The whole gate (`tools/gate.sh`, below) is for a batch before a consumer's pin move and before
    a release,** not per merge.
  - The first run, when origin has no `green`, is told where to start (`GREEN_BASE=COMMIT`, the last
    commit of main held by the checks before a merge: `tools/green.sh`'s head).

  Until 2026-12-30 a merge waited on its checks: the narrow check, and where it changed `prover/` the
  consumers by content (REQ15/CON-2). The next two lines are those checks, which `tools/green.sh` now
  runs behind the merge, and why each rule before this one existed.
- **The narrow check** (until 2026-12-30, what a merge was held to): `tools/check.sh --narrow NAME...`, NAME each sample, class or lesson
  the change touched (`tools/green.sh` and CI hand it every member of each domain the commits touched, by
  `tools/touched.sh`, since 2026-12-30; before, no NAME, and no proof was run behind a merge): every class of the prover's own read again with no Lean and gen/ as committed
  (so a change to the reader, lint or model is seen on every sample), the suite's cases with no
  Lean, and the proofs and red cases of each NAME (80 s with none, 162 s with `quick`, measured
  2026-12-13; with none, on make on 2026-12-30: 779 s before and 739 s after the classes were read side by
  side, 728 s a second run. It runs no Lean with no NAME: all of it is the reader, the read step 191 s in
  turn and 153 s two at a time on make's one core of two threads, and the suite's 37 cases 588 s, two at a
  time; the same tool at `a32a461` takes 87 s today: the reader costs about four times a class what it
  did, and the reviews of 2026-12-18 and 19 put their reader cases in it: `docs/QUEUE.md` rows 151, 149).
  It reads its classes side by side (`NARROW_JOBS=1`: in turn, one run of `prove.sh`), and keeps the Lean
  verdicts of a NAME's cases in `build/store` where the caller names no `PROOF_STORE` (not with
  `PROOF_CACHE=off`): quick's ten red cases alone 95 s with no store, 51 s a second run with one. The owner, 2026-12-13: "yes, narrow check per merge, full at pin moves"; since
  2026-12-16 a merge that changes `prover/` is held to more (next line; by content since 2026-12-30). Why: 160 lands on main since 2026-11-18, about 5 a day since 12-01; the checks before a merge are recorded catching 3 things (627616c, 8f48cff, 9d6463d), each cheap to patch after; main reaches nothing until gosh moves its pin.
- **Where `prover/` changed** (REQ16/CON-2; held before the merge until 2026-12-30, REQ15/CON-2; the owner, 2026-12-29: "yes, amend con-2 by content
  once the store is in"): the narrow check and `tools/check.sh --consumers`. That lane reads each
  consumer's classes at its pin (`tools/gosh.commit`, `tools/goshlib.commit`), no Lean, by the prover
  where the branch left `origin/main` (`BASE=COMMIT` names another: `tools/green.sh` names the last green) and by the branch's, and sets what
  is generated and how each reading ended side by side. The same ("generated text as it was"): that
  consumer's proofs are as they were, and are not run. A difference names the consumer and the classes
  and fails: then that consumer's lane (`tools/check.sh --gosh`, `--goshlib`, below) is owed, and
  `tools/green.sh` runs it before it marks the commit green (until 2026-12-30: it passed before the merge). It reads nothing that needs the consumer built, and says each run what that is (gosh's core
  classes); a pin, a checkout or a class missing is a failure, not a pass. Measured 2026-12-30 on make:
  gosh 111 s (20 classes), goshlib 133 s (19, its exchange one), the two provers of each side by side:
  244 s in all, no Lean; lwext4 when it pins (`docs/QUEUE.md` row 67). Why: a verdict is decided by the text it is of; and until 2026-12-30 every such
  merge ran every consumer's proofs (REQ13/CON-2: gosh's lane 52 minutes of 16 cores), since gosh's
  lane had been red from `566e504` until `5c3ac32` and no one saw, and a refusal of `volatile` passed
  gosh's lane and would have broken goshlib, which had no lane.
  Review, then fixes, then one gate: start the gate only when the review has returned and its fixes
  are in (the principal, 2026-12-18: row 71's gate ran `--lite` five times, about 8 h of server, for one real find).
  The gate's first step, before `--lite` (the other lanes start beside it: `tools/gate.sh`, below), runs every red case, fail-fast: `ONLY=red`, then each
  red group the change reaches (`ONLY=accepted`, `allowlist`, `fable`, `fable2`, `nodrop`, `q103`, ...)
  in `prover/test_prooc.py`, the groups at once, each in a clone of its own as the lanes are (QUEUE 135: twelve
  groups, 1,153 s side by side on a cpx51, uncached; one after another they did not end in a server's 4 h). Then a case refused earlier, or a list too tight, costs minutes rather than
  a 40-minute rerun. Update an earlier-failing red case's expected text and go on.
  While fixing, run the case by name, not the set: `CASE="WORD..."` beside `ONLY=GROUP` (or with no
  `ONLY`: of every case) runs only the cases whose name has one of the words, each printing the lines it
  prints in a whole run: a red case by any word of its name as the run's last lines give it
  (`ONLY=red CASE=ifdef-pre`; its name, not its directory under `prover/red/`), a function of cases by its own (`CASE=fable2_reads`). A word in no name
  is refused (exit 2), so a name mistyped does not pass over nothing; so are `ONLY=` a group that is not one,
  and a word after `test_prooc.py` that no red case's name has (since 2026-12-29: the first ran every case
  of the suite, the second none, and printed PASS). Seen 2026-12-19 on make: two red
  cases named, 27 s; the whole of `ONLY=red` was 18 min on 16 cores and 33 on 4.
  A change made after the review that loosens a rule (accepts more) needs two things in the merge's
  report: a one-sentence argument that it is sound, and a red case beside it. A change that tightens a
  rule needs neither. (Both rules: the principal, 2026-12-18, after QUEUE 103's restarts.)
- **The gate is one command,** for a batch before a consumer's pin move and before a release (since
  2026-12-30, REQ16/CON-2; until then for each merge that changes `prover/`, and what follows says "a merge's gate" of that): `tools/gate.sh cached|uncached [LANE...]`, of the commit checked out, on
  the machine where it is started (a burst server whoever runs the gate brought up; it starts none). Each
  lane in a clone of its own (`build/gate/LANE`): `./se --doctor` first; then every red group side by
  side, fail fast (one red stops every lane), with `--narrow` and `--consumers` beside them; then
  `--lite`, once every red group is green. It holds the consumers by content (REQ16/CON-2; since
  2026-12-30, until when every gate started `--gosh` and `--goshlib`): those two are lanes still, started
  only when named. A consumer the `consumers` lane says is not read as it was has its proofs owed: the
  table says so, and the gate fails unless that consumer's lane was named and is green in the same gate
  (`tools/gate.sh cached doctor ... consumers goshlib`); a consumer not read at all, or with no pin or
  checkout, no lane pays. `uncached` is fresh clones and `PROOF_CACHE=off`; `cached`
  keeps the clones of the last gate there with their `build/` (which gate may be which: *While working*,
  above); there is no default, and the table it ends with says which it was. That table gives each lane's
  seconds, how it ended and its log's last line, then `gate: PASS` (exit 0) or `gate: FAIL` and the lanes
  (exit 1). `LANE...` runs those lanes alone (`doctor`, `red-GROUP`, `narrow`, `consumers`, `lite`; and
  `gosh`, `goshlib`), and where one of a merge's gate is left out its last line says the gate was cut. What else it reads (`GOSH`, `GOSHLIB`,
  `GOSH_AT_HEAD` for a burst server's copy of gosh, `TEST_JOBS`, `GATE_DIR`): its head.
  Each lane's last measured time, to size a gate by; the gate prints the new numbers, and a gate whose
  times differ much moves this table:

  | lane | seconds | measured |
  | ---- | ------- | -------- |
  | the red groups, thirteen side by side | 1,257 | the batch gate at `c428be3`, 2026-12-30, a cpx51 (16 cores), uncached, by `tools/gate.sh` with `gosh` and `goshlib` named (all: 2,454 s); the worker's report, not checked by the principal. The longest: `red-fable` 1,256, `red-red` 1,235, `red-walk` 811 |
  | `narrow` | 507 | the same gate, beside the red groups |
  | `lite` | 1,192 (19:52) | the same gate, after the red groups |
  | `consumers` | 556 | the same gate, beside the red groups: gosh 335 s, goshlib 215 s (alone on make, 2 cores, 2026-12-30: 244 s) |
  | `gosh` (only when named: owed, or a pin's move) | 1,500 (25:00) | the same gate, gosh's red cases side by side since its `daa80f7` (3,147 s at `fce47cf`): its build 145 s, compile, read and ingress 266, the lint cold 330, 20 domains proved 360, the core's three 79, the red cases (67, up to 16 at once) 316 |
  | `goshlib` (only when named) | 1,008 | the same gate |
- **goshlib's lane:** `tools/check.sh --goshlib` runs goshlib's own `tools/proofs.sh` (every part
  it proves, and its red cases) in a copy of goshlib at `tools/goshlib.commit`
  (`build/goshlib-at-COMMIT`), with this prover put where that script looks for its pinned one, so
  goshlib is proved by the prover as it stands here. Measured 2026-12-17, goshlib at `0c565e3` (19 parts and 13 red cases): 480 s on make (2 cores), 1.97 GB peak (the summed resident memory of the lane's processes, sampled each second); on burst (cpx51) 635 s and 2.06 GB: the lane runs one part after another, so more cores do not shorten it. Seen red once on purpose: a scratch commit of the prover (never merged) that refused `Strong::wipe` failed it at goshlib's Key ("check: FAIL: goshlib's proofs").
  **Its limit:** goshlib is private (`wmacevoy/goshlib`), so GitHub's runners, which run this public
  repository's CI, cannot fetch it, and no secret that could is given to CI: the lane is not in CI
  and not in the full check, and is run by hand, on make or on burst, before a merge that changes
  `prover/`. No credential goes to a burst server either, so there it does not fetch: send a copy
  from a machine that has goshlib, and name it: e.g. on make
  `git -C ../goshlib bundle create goshlib.bundle origin/main` (a ref whose history holds the pin),
  copy the bundle over, and there `git init -q goshlib-copy && git -C goshlib-copy fetch -q
  ../goshlib.bundle refs/remotes/origin/main:refs/heads/main` (a clone of it takes branches only),
  then `GOSHLIB=$HOME/projects/goshlib-copy tools/check.sh --goshlib`, as `--gosh` takes `GOSH=`.
  When goshlib moves its prover pin to a commit whose proofs pass, `tools/goshlib.commit` may move
  to that goshlib commit (rule *Pins both ways*, below).
- **When gosh moves its prover pin:** the full check: `tools/check.sh --lite` (above) and
  `tools/check.sh --gosh-lint` (gosh read and linted by this prover, nothing proved: 210 s cold,
  710 MB), or gosh's own proofs by it, in gosh's own check.
- **The full check:** `tools/check.sh` with the word --whole (asked for by name: the plain command refuses): the prover's own tests, then gosh's proofs by this prover
  (gosh's `tools/proofs.sh` in its copy at `tools/gosh.commit`, with `PROVER` set to `prover/`
  here and what it writes in `build/gosh`): every domain of gosh proved, the lint of all of gosh, each domain and rule broken.
  Its two lanes run side by side, and together passed a 4 GB cap (2026-12-13); `--gosh` runs the
  second alone. CI runs `tools/check.sh --narrow NAME...` (the members of the domains the push touched, `tools/touched.sh`; none where it has no commit before) on each push to main and each pull
  request, in the image (`.github/workflows/check.yml`); the full check has no CI.
- **Success prints:** `check: PASS`
- **Instruments, and how to see each fire:**
  - the audit of the proof: `prover/test_prooc.py`, which runs proof files made to cheat;
  - gosh's proofs: gosh's `tools/proofs-red.py` breaks each of its domains and rules, and each
    proof fails or the program is refused;
  - the check's own start: run it with `PYTHON=python3`, and it says `check: cannot start`.
- `./se --doctor` says what the repository lacks.

## Rules for this repository

- **gosh is read, never changed from here.** What a proof finds about gosh is a finding and a
  proposal here; the change is made in gosh, by its owner (REQ1/SHAPE-5).
- **Nothing written from gosh's code goes into oopc.** gosh is private and GPL-3.0-or-later; oopc is
  public. Files written from gosh carry gosh's copyright line.
- **`gen/` is generated, never edited.** It is committed so that what is owed can be read.
- **A proof file is trusted for nothing,** and is a program: do not check one from a stranger
  outside a sandbox.
- **"Proved" names the model, the statement and the assumptions,** every time it is written.
- **The prover is in `prover/`,** with its own suite (`prover/test_prooc.py`, about ten minutes): run it when the prover changes. It came from oopc's branch `explore/proof-compiler` at 7cb1eee on 2026-11-19, and is changed here now. This is its home: gosh carries a copy in `tools/prover/` (taken at 0744065), and takes a change from here once this check, which runs gosh's proofs by this prover, passes.
- **gosh's proofs are gosh's** (since 2026-11-21): each stands beside its class under gosh's
  `src/strong`, and gosh's own check runs them. What is learned from them about how to write code
  that is easy to reason about and prove is written here, in `docs/STRONG_DOMAINS.md`.
- A change in a requirement's meaning is a new version, and only the owner accepts one. v3
  is accepted (2026-12-03).
- **Training setting:** any — the owner, 2026-12-03
- Nothing is pushed, and no repository is made on GitHub, until the owner says.

## Two or more contributors

The prover serves more than one program, each a *consumer* (REQ13, glossary): gosh, goshlib; lwext4
when it pins. Adopted from `docs/PROPOSAL_two-contributors.md` (the owner, 2026-12-16: "yes to all
three questions in the two-contributors proposal").

- **The queue is the only way in.** A consumer's gap is a row in `docs/QUEUE.md`; a consumer's
  principal changes no file under `prover/`; a row's status "in progress" is the lock; one prover
  batch merges at a time. Why: two workers must not take one task, and a batch is one change for a
  set of gaps (REQ13/CON-3).
- **Every consumer read, by content, behind a merge that changes `prover/`,** and its lane where its
  generated text differs, before that commit is marked green (*Check it*, `tools/green.sh`; until
  2026-12-30, before the merge). Why: a break is found on the prover's side straight after the change,
  not later by the consumer's pin move (REQ16/CON-2).
- **A refusal is announced.** A prover change that refuses something a consumer uses gets a line in
  the prover's changelog (`prover/CHANGELOG.md`, once it exists; until then `prover/FINDINGS.md`)
  and a queue item in that consumer's repository. Why: a refusal found at a pin move is found by
  the wrong person, late (REQ16/CON-2).
- **A consumer's proof that blocks a prover change is changed by the batch's worker.** When a
  consumer's proof fails a prover change under REQ16/CON-2, the prover batch's worker makes the
  consumer's edit (the simplest that keeps its claims), merges it to the consumer first, then moves
  the pin in the batch (the principal, 2026-12-17, for QUEUE item 78). Why: the batch is blocked
  until it does, and the worker already holds the refusal and its fix.
- **No consumer's names, parts or reasons in the prover.** A general construct is named for what it
  is, not for the program that met it first. A consumer is named only in history, where a source
  must be checkable (`prover/FINDINGS.md`, `prover/CHANGELOG.md`, `docs/FINDINGS.md`, `docs/reviews/`, `docs/QUEUE.md`,
  proposals, commit messages; the owner, 2026-12-17: "yes, history only, do it"); a note in the
  prover says "a consumer" and points to `prover/FINDINGS.md`. `tools/consumer-names.sh` holds it,
  and its list is where a new consumer's names go. Why: each consumer's specifics raise every other
  consumer's carry (REQ13/CON-1).
- **Pins both ways.** Each consumer pins the prover (its own `tools/prover.commit`) and moves it on its
  own day; this repository pins each consumer it has a lane for (`tools/<consumer>.commit`, today
  `tools/gosh.commit` and `tools/goshlib.commit`). A consumer's pin of the prover moves only to a commit
  marked green: `origin/green`, or one before it (since 2026-12-30). Why: each side changes when it is ready, and a lane tests a named commit
  (REQ16/CON-2).
- **One rented machine, shared.** One burst server at a time. A worker that did not bring it up uses
  only `burst run --isolated`, and never runs `burst extend` or `burst down` on it; the worker that
  brought it up runs `burst down` before its deadline. Why: a server deleted at its deadline is not
  saved, so the build cache is lost, and an extend spends the owner's monthly limit for everyone
  (chore: the owner's limits, not a requirement).
- **No consumer's code into the prover.** The prover is MIT (`LICENSE`); gosh is GPL-3.0-or-later,
  goshlib MIT, lwext4 said to be BSD (not checked). A sample the prover needs is written for it, not
  copied from a consumer. Why: the licences differ (REQ13/CON-1).

## Replay, then repair

When a prover change reaches a proof, the old proof is replayed first, and repaired only where it
fails (the owner, 2026-12-17: "if an old proof works, then it does work ... if it fails then, well,
give the old proof and ask for a fix").

- **Replay unchanged first.** A check whose key is as when it last passed is not made again
  (`prover/README.md`, *What a verdict is keyed by*); the rest are made with the proof files as they
  stand. Why: the kernel's verdict depends on the Lean it checks and nothing else, so a proof that
  checks holds, however it was written.
- **It checks: it holds.** No rewrite for style, and no re-proof because the prover changed. Why: a
  proof is judged by the kernel, not by how it reads.
- **It fails: the fixer gets the old proof, the new statement and the error,** and is asked for the
  **simplest** fix, not the smallest diff (the owner, 2026-12-17: "i think asking for the smallest fix
  is different from the simplest fix"): one a reader can follow, and that will survive the next
  prover move. One agent (Haiku) per failing statement, as `draft.py`'s briefs give it. Why: the old
  proof is nearly right far more often than a fresh one is, and a patch that only just closes the
  goal breaks again at the next change; a statement Haiku cannot fix is a refactor signal for the
  prover, not a hand proof.
- **Re-prove from scratch only by a stated judgement** that a better way now exists (a shorter proof,
  a lemma the prelude now has), written in the commit that does it. Why: re-proving costs attention
  and risks nothing gained.
- **A refusal is announced** under REQ16/CON-2 (*Two or more contributors*): a statement that no longer
  holds, or that the prover now refuses, is a line in `prover/FINDINGS.md` and a queue item in the
  consumer it reaches.

## What AGENTS.md's words mean here

| AGENTS.md says | In this repository |
| -------------- | ------------------ |
| the repository guide | `CONTRIBUTING.md` |
| the queue | `docs/QUEUE.md` |
| findings | `docs/FINDINGS.md` (and, for the prover until 2026-11-19, `prover/FINDINGS.md`) |
| the check command | `tools/check.sh` DOMAIN..., the domain in hand (--domains lists them; with no word it refuses); the whole by name, --whole; behind a merge and in CI, --narrow NAME...; success prints `check: PASS` |
| the handoff check | none yet: *After a gap* in AGENTS.md, loaded at every start, and `se --post` |
| `Non-goals`, `Scope decisions` | sections of the newest `docs/REQUIREMENTS_vN.md` (v19) |

## Done

The list in the guide's [CHECKLISTS](https://github.com/wmacevoy/software-engineering/blob/v1.9/CHECKLISTS.md#working),
and here also: a domain is not called proved until its bundle exists, its red cases have been seen
to fail, and the map says what is and is not shown.

## Where things are

- **Working set:** `docs/` — `REQUIREMENTS_v19` (v1 to v18 kept; v13 accepted 2026-12-18; v14's words are the agent's, from the three parts the owner accepted on 2026-12-18, v15's CON-2 the principal's, from the owner's answers of 2026-12-29, and v16's CON-2 the principal's, from the owner's answer of 2026-12-30, for them to accept or correct; v17 adds the glossary's *green*, the owner's word of 2026-12-30; v18's DOM-4 says what the prover now holds of a domain, from the owner's words of 2026-12-30, not yet read back to him; v19 adds REQ19/DOM-5, what a domain may see of another domain's value, the principal's six points approved by the owner on 2026-12-30, not yet read back to the owner as a requirement), `DESIGN_v1`, `QUEUE`, `FINDINGS`
- **How to develop this way:** `docs/STRONG_DOMAINS.md` — the shape, and 41 guidelines (a draft).
- **Agents:** read `AGENTS.md` (a copy of the guide's, v1.8, unedited) and this file before acting.
