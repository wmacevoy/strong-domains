# Proposal: REQUIREMENTS v11, the words of a domain's laws

A proposal (issue #7, step 2, 2026-12-14), not the live requirements: for the owner to accept, change
or refuse, as a new version. Built with these words on branch `laws-spike`, so that a rename is cheap.

The names are the owner's choice, 2026-12-14: "yes, laws and all<D>()". So *laws* and `all<D>()` are
settled, with no *contract* and no `every<T>()`. The version as a whole is not yet accepted, and stays a
proposal until it is.

## The diff, against REQUIREMENTS_v10's glossary

A new row:

| Term | Meaning |
| ---- | ------- |
| laws | *(since v11)* the claims a domain makes of every value its invariant keeps, and what it owes, said of its ABI alone. Written in C++ as a `CLAIM` over `all<D>()`; generated as one Lean structure over its ABI (`D.Laws`, `gen/DLaws.lean`), never written by hand (SHAPE-1). A user's proof sees a used domain's laws, and never its model, so any implementation that keeps them, in any language, may stand under it |

The row **claim** gains one sentence:

> `for ( D x : all<D>() )`, with D a domain, says: for every value of D that its invariant keeps.

## What is not proposed

- No new noun for `all<D>()`: the claims language already says `all<T>()` of numbers (and the owner's
  `prover/sample/stats/` already writes `all<MinMax>()`). One thing, one word (SE1/D9).
- No *contract*: `STRONG_DOMAINS.md` already uses "a contract of one operation: what it requires and
  what it ensures". The structure is the domain's *laws*; *law* is already in the row for *claim*.
- REQ1/SHAPE-1's "C++ is the source" is not changed here; issue #7 proposes that apart.
