# strong-domains

*Public. Started 2026-11-18.*

## What it is for

A way to build programs, in C++ for now, that are:

1. **Useful first:** worth using whether or not anyone knows how they were made. The other four
   goals exist to keep this one true.
2. **Reviewably correct:** every claim a program makes of itself is proved, assumed by name, or
   listed as not yet proved. A reviewer can tell which by reading the repository and running its
   check, without trusting whoever wrote the code.
3. **Bounded in their reasoning:** each domain is reasoned about from its own code and the claims,
   never the insides, of the domains it uses. What crosses a boundary is lent for one call and
   none of it kept (the borrow).
4. **Correct for the long term, because the reasoning is bounded:** a change is checked again by
   its own domain's proof and the proofs of the domains that use it, not by reading the whole
   program again.
5. **Correct and fast together:** no proof is bought with speed, and no speed with a proof. Data
   crosses a boundary lent, not copied: the isolation that actors and message passing buy with a
   copy at every crossing.

*The owner's words, 2026-12-13: "1. it is reviewably correct ... 2. it demonstrates bounded
reasoning. 3. that bounded reasoning makes 1 possible in a long-term sense. 4. it also allows
correct to co-exist with fast. 5. it is remarkably useful independent of the manner in which it was
made. I started with just 5, and I want 1-4 to keep 5." Numbered here by priority. Not all of it is
held yet: the borrow is queue item 45's (l), and the rest of what is not yet held is in
[issue #5](https://github.com/wmacevoy/strong-domains/issues/5).*

## Where it started

"the goal is to learn from proving the boundaries of gosh, which might change its shape."
*(the owner, 2026-11-18; `docs/REQUIREMENTS_v5.md`)*

This project is the approach: how to write code so that it is easy to reason about and prove,
and the prover that holds it. gosh is the program it learns from.

"Domain" here means a Claim-Boundary Domain: a small precise vocabulary, a boundary, and claims in that
vocabulary about that boundary. A strong domain is one whose claims, and what it owes, are proved. (Until 2026-12-03 this
project was named strong-domain-driven-design.)

Here, a domain is a C++ class whose state is all `private`. For each domain, a proof checked by
[Lean 4](https://lean-lang.org) shows that no method commits a memory error, every loop ends,
and the class's own `invariant()`, if it has one, is always true. What must be proven is derived
from the program's own text by the generator in `prover/`; the proofs are hints: anyone may write
them, and an audit checks them without trusting them.

gosh's proofs stand in gosh, beside the classes they prove, and gosh's own check runs them
(since 2026-11-21; until then they were here, in `domains/gosh`). This project owns the prover and
its tools (Lean, by `tools/lean.sh`; a Python with libclang, by `pixi install`), and its check runs
gosh's proofs by this prover.

```sh
tools/lean.sh && pixi install      # once: Lean 4.36.0 into .tools/, and the Python with libclang into .pixi/
tools/check.sh --domains           # the domains of the prover's own, and the members of each
tools/check.sh Jars                # a domain's whole check: its members proved, and its red cases; success prints "check: PASS"
tools/check.sh --whole             # everything: the prover's own tests, then gosh's proofs by it (gosh at tools/gosh.commit, in a copy of its own)
```

## The map: gosh's boundaries

The whole map is `docs/MAP.md`: 29 places where bytes or calls come in to gosh, from reading gosh
at `d0cfd4f` (read, not run). In short:

| From | Places | Proved | Assumed | Not yet |
| ---- | ------ | ------ | ------- | ------- |
| anyone on the Internet, before any key | 6 | 1 (the STUN answer read: `StunAnswer`, on gosh's branch `strong/main`, not on main), and part of 1 (the meetup's `is_stun_request`, as it is on main) | 1 (a session datagram: mosh's core) | 3, and the rest of that 1 |
| whoever holds a key: the other end, a ticket's holder | 9 | part of 1 (the meetup's `CounterWindow` and the `bounded` number it takes, on gosh's branch `strong/main`: memory, ending, and that the highest counter kept is at most 2^62 - 1; not that no counter is taken twice. And what a meetup message is sealed with, `MeetupNonce`: no two of a key's four senders make one nonce; not that a sender's counter is never used twice. What is not proved hands it a number that is tested when the program runs, and the process ends if the test fails) | 1 (the fields gosh adds to mosh's instruction, read by protobuf) | 7, and the rest of that 1 |
| the host, through ssh | 5 | 0 | 0 | 5 |
| this machine | 9 | 0 | 0 | 9 |

ssh, mosh's core, the cipher and the kernel are assumed, by the owner's decision.

## What "proved" rests on

Its K4s, falsehoods chosen knowingly and named (`docs/STRONG_DOMAINS.md`, "What a proof rests on").
The environment: the hardware, the kernel and drivers, the loader and runtime, every library
linked, the program's own unproved code, the tools that built it, and anyone with the rights to
**change or view** the program or its memory, before or while it runs. Change voids a proof; view
was never in it. And the method's own: the generator reads the C++ rightly (tested by comparison,
not proved); `claims.py` reads a claims file rightly (run at small bounds, not proved); the invariant
says enough (a few lines of the C++, for a person to read); Lean's kernel, library and three
standard axioms. Input through the program's interfaces is not assumed: the proofs cover every input.

## Where things are

| | |
|---|---|
| `docs/` | requirements, design, queue, findings |
| `course/` | a course: from facts to proofs, for a junior student, ending at proving a merge sort correct (`course/README.md`) |
| `docs/STRONG_DOMAINS.md` | the approach: the shape of strong domains, held by design, test and proof; how the prover grows; guidelines (a draft) |
| strong-coffee | a worked example, apart from gosh: a pod coffee machine in six branches, from unsafe to strong, the last a domain of domains (https://github.com/wmacevoy/strong-coffee) |
| `docs/ALTERNATIVES.md` | ten other ways to hold a design by proof, what each would mean for gosh, and what to take from each (a draft; recalled and searched, nothing run) |
| `prover/` | the generator, the lint and the audit: `prover/README.md` |
| `prover/trusted/` | what a program's proofs rest on, owned here: `bounded.h` (proved here), `caller.h` and `subarray.h` (read by a person); a program keeps exact copies, checked against these |
| `tools/check.sh` | the check: of a domain (`tools/check.sh DOMAIN...`), or the whole by name (`--whole`) |
| `tools/lean.sh`, `pixi.toml` | the prover's tools: Lean, and a Python with libclang |
| `tools/image/` | the same tools as an image, for a program's CI (`.github/workflows/image.yml` publishes it) |
| `vendor/se1/` | the software-engineering guide this project follows, v1.8 |
| `CONTRIBUTING.md` | how to run it |

MIT licensed (`LICENSE`). `vendor/se1/` is the guide's, under its own license.
