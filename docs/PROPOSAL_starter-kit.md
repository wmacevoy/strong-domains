# Proposal: a starter kit for a project that adopts the prover

Written by Claude Opus 5.5 on 2026-12-18, for the principal, as a time-boxed design (2 agent hours),
from issue #8, *Before the next big attempt*, item 4: "a starter kit for a project that adopts the
prover ... so the next consumer starts where the first one is now." **Nothing built.** Status:
proposal; the owner's calls are listed at the end. Read, not run: the first consumer's tools and
working set at its landing branch, a second consumer's runner, this repository at `ee55bf4`, and a
new project that adopted the guide without the prover. Line counts are from `wc -l` on those files.

## First, two collisions

- **Scope.** `docs/REQUIREMENTS_v14.md`, *Scope decisions*, names the consumers the prover serves,
  three of them. The next two (a security device and a record keeper) are in none of it, and a kit
  for "any project" is a promise the requirements do not make. A new version naming them, and the
  kit if it is accepted, is the owner's (SE1/R10, SE1/W14).
- **This is not new ground.** `docs/ADOPTING.md` (2026-12-02) already lists what an adopter needs,
  and QUEUE item 45 (g) to (i) and item 66 are to move most of the runner into the prover: (g) a
  prover version and a cache keyed by what is proved, (h) red cases kept by the prover, (i) one
  command from a small file of the project's. The kit below is what is *around* the prover, and it
  should not template what (i) will replace. Evidence that a copied runner drifts: the first
  consumer's `tools/proofs.sh` (274 lines) and a second consumer's (145 lines) are two copies of
  one job for the same prover, already of different lengths (what each leaves out is not compared here).

## What a project needs on day one

Two layers. The first is any project that follows the guide, prover or not; a project that adopted
the guide this month without the prover has the vendored guide, AGENTS.md, a working set from the
guide's templates, a check command and a *Where things are* table, and lacks every other row of it.
The second is the prover's.

### Layer 1: the working agreement, and the session around it

| Item | Where it exists today | Project-specific in it | A general version |
| --- | --- | --- | --- |
| The guide vendored, AGENTS.md, CLAUDE.md importing both | the guide's `ADOPT.md` | nothing | already general; the kit points to ADOPT.md, copies nothing |
| `./se` (`--doctor`, `--post`) and its SessionStart hook | the guide's `se`, `se.py`, `se.ps1`; `se --hook --write` | nothing | already general |
| Session-start claims about the work around the code | the first consumer's `tools/post-claims.py` (253 lines): each repository's landing branch against origin's, worktrees in flight, CI's last run and how far head is past it, every "not yet held" in a design naming a queue item; `--self-test` sees each fail and pass | the list of sibling repositories and their landing branches, the design files, the CI branch, all constants at its head | the same claims read from a small file (repositories, branches, designs, CI workflow); plus a free-disk claim (issue #8, *What cost most*, item 6: a full shared temporary directory killed Lean with "Bus error", not "disk full"). Better in `se --post` itself, so a project without the prover has it too |
| A worktree for each worker | the first consumer's `tools/worktree.sh` (39 lines) | its encrypted-keys folder left encrypted, its landing branch as the default base | worktree from `origin/<landing branch>` (a local branch is often stale), with every submodule the gate needs checked out (issue #8, *What cost most*, item 6), and any git-crypt path left encrypted if the project has one |
| Heavy runs on a rented server, safely | the first consumer's `tools/burst-push` (150 lines; its test beside it) | its keys folder, its submodules, the owner's rental tool | push a clean copy (tracked and untracked files, no `.git` of the source, no path marked secret), refuse when it cannot tell the copy is clean; seed a private dependency by bundle, as this repository's CONTRIBUTING does for a private consumer's lane. Only for projects that use the owner's rental tool |
| Waiting on a process without hanging | the first consumer's `tools/wait-pid` (120 lines) | nothing | copy as is |
| The working set | the guide's `templates/` (requirements, design, queue, findings, CONTRIBUTING) | content | add, beside them: a register of work in flight (the first consumer's `docs/IN_FLIGHT.md`: each worker re-adoptable from its row), a ledger of what finished, and `docs/reviews/`, `docs/play/`, `PROPOSAL_*.md` as named places |
| A requirements template with a threat model first | none | content | a *Threat model* section before the first domain is drawn, for a security-first project (issue #8, *Before the next big attempt*, item 5; SE1/R8) |
| CONTRIBUTING's gate rules | this repository's CONTRIBUTING, *Check it*: review, then fixes, then one gate; red cases first, fail-fast; a rule loosened after the review needs a soundness sentence and a red case; all lanes at once | the lanes' names | as lines in the CONTRIBUTING template, each with its reason and the principal's date |
| One check, lanes, and never a bare PASS | the first consumer's `tools/check.sh` (451 lines): `--lite PART...` while working, the whole for a merge, "PASS (NOT run: ...)" when a step's tools are missing; `tools/check-at.sh` (51 lines), the whole at a commit in a copy, so the checkout may be worked on meanwhile | every step | a skeleton of perhaps 40 lines: the lane contract (`--lite NAME...`, whole), the NOT-run rule, and an empty list of steps; check-at as is, less its compiler and fork lines |
| CI on hosted runners, by hand and at prerelease tags, running the same command | the first consumer's `ci.yml` | its private dependencies, its secrets | a workflow that runs the check in the prover's image, triggered by hand and by tag |

### Layer 2: the prover

| Item | Where it exists today | Project-specific in it | A general version |
| --- | --- | --- | --- |
| The prover pinned, and taken by `git archive` into the build | each consumer's `tools/prover.commit`; the first consumer's `tools/proofs.sh` takes it from a checkout beside it | none but the commit | already general; (g) adds a version to pin |
| Lean 4.36.0, a Python with libclang, the CI image | this repository's `tools/lean.sh`, `pixi.toml`, `tools/image/` | nothing | already general |
| The runner (compile each proved header alone, lint, ingress, prove each domain after what it uses, red cases; `--lite DOMAIN...`, `--ready`) | each consumer's `tools/proofs.sh` | the domain list, include paths, the trusted-file list | QUEUE 45 (i): one command in the prover. **Not templated**: until (i) lands, a new project copies the shorter runner and records that it is a copy, with its source commit |
| The domain map for the lint | the first consumer's `src/DOMAINS` | its domains | an empty file with its format in the header comment |
| A domain's files: `X.from`, `X.proof.lean`, and where there are any `X.claims.cpp`, `X.claims-proof.lean`, `X.script.py` | beside each class in each consumer | the class | a claims scaffold: `new-domain NAME HEADER` writes the five stubs, each saying what it owes, so the first domain is proved in an hour rather than a day |
| Red cases | the first consumer's `tools/proofs-red.py` | every case | QUEUE 45 (h); until then a stub with one case and the cache rule (a case's result is a function of its inputs, kept by them) |
| The trusted files a project uses, as one list | `TRUSTED_FILES` in the first consumer's runner, refused at start if the prover has one it does not name | the list | moves into (i)'s project file |
| A lane here | `tools/<consumer>.commit`, a line in `tools/consumer-names.sh`, `tools/check.sh --<consumer>` | the name | a checklist in CONTRIBUTING, *Two or more contributors*: "a new consumer adds these three"; a private consumer is fed to the rented server by bundle |
| What ADOPTING.md learned and the code does not say | `docs/ADOPTING.md`, *What it learned* | nothing | already written; the kit links it |

## Where the kit should live

| Option | For | Against |
| --- | --- | --- |
| A template repository on GitHub | one click to start | copied once, then drifts, as the two runners did; a second thing to keep in step; a new repository |
| A folder in this repository | versioned with the prover a project pins; a project's diff of the folder between two pins shows what moved | a new top-level folder; layer 1 does not belong to the prover |
| A `new-project` script alone | small | needs the files anyway |

**Recommendation: split by audience; no new repository.** Layer 1 goes to the guide, where `se`,
ADOPT.md and `templates/` already are: the claims into `se --post` with a small config file, the
worktree, rented-server and wait scripts into the guide's `tools/` or a section of ADOPT.md, the
register and ledger into `templates/`. Layer 2 goes into this repository as a top-level `kit/`: the
domain-map stub, the claims scaffold (`kit/new-domain`), the CONTRIBUTING lines for a consumer, and
`kit/new-project DIR`, which runs the guide's adoption and then writes layer 2 with the prover
pinned at this commit. **Why it wins:** each part lives where its users already pin, so an update
reaches a project as a diff between two pins, the way the prover itself does, rather than as a
template copied once and left to drift; and a project without the prover gets layer 1 without
taking anything of the prover's. The cost: two repositories change, and layer 1 waits on the guide's
release. Close call against one folder here for both; this wins because layer 1 is already wanted
by a project that will never prove anything.

Rough cost, a range in agent time (not measured): layer 1, 3 to 5 hours (generalizing the claims is
most of it); layer 2 without the runner, 2 to 4 hours; the runner is QUEUE 45 (i), costed there.

## The owner's calls

1. A new requirements version naming the next consumers and the kit (*Scope decisions*), or not.
2. A top-level `kit/` in this repository (a new top-level directory, SE1/D12), or another home.
3. Layer 1 in the guide: a change to another repository's tools and templates, and to what `se --post`
   checks.
4. The licence of what is carried over: the first consumer's tools are GPL-3.0-or-later and its
   copyright; this repository is MIT. A kit file rewritten from one of them is the owner's to
   relicense, or to write afresh.
5. Whether (i) lands before the next consumer starts, or the next consumer starts on a copied runner.

## What PRINCIPAL.md would add for such a project's principal

The kit gives a worker a running start; PRINCIPAL.md (software-engineering issue #29) would give the principal
agent its rules at every start, rather than in one agent's private memory, where issue #8 (*What cost most*, item 5)
found them stranded. For a project adopting the prover it would add: agency by reversibility (decide
and report what can be undone; ask at one-way doors, which here include the requirements' scope, a
new consumer, and anything touching keys); the owner's words written into the repository, dated, before
anything rests on them; the register as the save, rewritten at each check-in, with each worker
re-adoptable from its row; check-ins every 20 to 30 minutes by transcript age against an agent-time
estimate; heavy runs sized first and sent to rented cores from the start, with disjoint reviews and
gate lanes started together (issue #8, *What cost most*, item 2); review, then fixes, then one gate; prover changes only
through this repository's queue, one batch at a time (REQ13/CON-3); discomfort named in a sentence and
nothing built for it; and a protected play share. Its first line for a security-first project would be
issue #8's *Before the next big attempt*, item 5: the threat model before the first domain.
