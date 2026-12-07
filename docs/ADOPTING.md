# Adopting the prover in another project

*(Notes, 2026-12-02, from the first project to hold its code by this prover; the owner: "I'd like to
apply SDDD to other projects". What is written here is what that project had to build or learn for
itself. Items 45 (g), (h) and (i) of `QUEUE.md` are to make most of it the prover's.)*

## What an adopter needs today

1. **The prover at a commit.** Taken by `git archive` of `prover/` from a checkout of this
   repository, at a commit the project pins; and Lean 4.36.0 and a Python with libclang, which this
   repository's `tools/lean.sh` and `pixi install` make. There is no release to install yet.
2. **Its proved classes in one place**, each with its files beside it: `X.from` (which file, which
   class, what it uses), `X.claims.lean`, and if any `X.proof.cpp`, `X.proof-claims.lean`,
   `X.script.py`. The project's runner puts them together into the directory the prover reads.
3. **Exact copies of `prover/trusted/`** (`caller.h`, `bounded.h`, `subarray.h`), compared with the
   pinned commit's on every run, and changed here first.
4. **A runner** (the first adopter's is about 200 lines of shell), which: compiles every proved
   header alone, every warning an error, by the usual compiler and by one that compiles `pre(...)` as
   a contract; runs the generator over every class (`READ_ONLY=1 prove.sh`); runs `ingress.py` (code
   not proved reaches nothing that expects, a `pre`; REQUIREMENTS_v5); runs `lint.py` over the whole program with its
   include paths and its domain map; proves every domain, each after what it uses; and runs the red
   cases. With `--lite DOMAIN...` for working on one.
5. **Red cases**, its own (the first adopter's: about 500 lines, 76 cases): each breaks a class's
   text, or a rule's, in a copy, proves again, and expects it to fail, saying why. Without them a
   "proved" has never been seen to refuse anything.
6. **Its domain map** for the lint: each domain, its directories, its ABI; and the crossings it
   allows until they go.

## What it learned that is not in the code

- **Keep every cache, and key it by what was read, never by where.** The prover keeps a proved class
  by its key (`build/X.key`); a working copy that starts with an empty `build/` proves everything
  again. Share one `build/` between copies of the project by giving each the same work directory
  (`PROOFS_OUT`), not by a link: Lean refuses a file whose real place is outside the directory it is
  given. The same for red cases: a case is a run whose result is a function of its inputs.
- **A red case's answer may be a refusal** (the generator will not read the broken class) as well as
  a failed proof; both are kept. A crash, a signal, or a tool that cannot start is not kept.
- **Code from outside that the prover cannot read is trusted on purpose, and said so** (a cipher, a
  compressor): a K4 with what breaks if it comes due, not a gap.
- **A library generated from a schema (protobuf) is replaced at the boundary by a proved reader
  written by hand**, held to the library by a differential test. Twice so far, both of one pattern;
  a generator for them is not yet on the queue.
- **What the prover cannot yet hold** (a standard container, a property over a sequence of calls,
  that a decoder means what its specification says) is held by a test and written beside the class
  as "not proved", so a reader sees the line between the two.

## What items 45 (g) to (i) change

- **(g)** A prover version, and a key of a domain's text, the claims of what it uses, and the
  prover's major.minor: a prover patch and a change inside a used class that keeps its claims prove
  nothing again.
- **(h)** Red cases beside each domain, run and kept by the prover: an adopter writes cases, not a
  runner.
- **(i)** One command, from a small file of the project's, in place of the runner of point 4.
