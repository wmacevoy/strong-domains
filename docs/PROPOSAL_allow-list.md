# Proposal: an allow list for the files the prover reads around a class

Written by Claude Opus 5.5 on 2026-12-16, for the principal, as a time-boxed spike (two agent hours):
a design and a census, nothing built. Status: **proposed**; nothing here is decided.

## The discomfort

The names-by-declaration branch (`prover-names-by-decl`; not merged as of 2026-12-16, since it refuses
gosh's core `crypto.cc`, below) made a body's names bind
by construction: every use goes through Clang's declaration, and `binding_guard` fails if `reader.py`
indexes a table by a spelling. Six fresh reviews over three rounds kept finding captures, but after
round 1 none was in how a body binds. Every round-2 and round-3 finding was the same shape at a new
layer: **a file the prover reads may hold C++ that changes what a name in the text read means**, and
each was refused alone:

| Found | Where | What changed a name's meaning | Refused by |
|---|---|---|---|
| round 1 | claims file | its own `r::fits`, `r::Percent`, `r::leaves_nothing` | claims bound to the set by USR |
| round 1 | exchange claims file | a second class of an end's spelling | exchange_claims.py |
| round 2 | claims file | a specialization of the set's template, of `all<>`, of `leaves_nothing` | `no_specializations` |
| round 2 | exchange claims file | its own `q::HOLDS` | HOLDS by USR |
| round 3 | claims file | a constructor of the set defined out of line, parameters swapped | `no_members_here` |
| round 3, open | claims file | a `#define` that makes the text a person audits say other than what is proved | nothing yet |
| round 1 | `defined` file | methods of another class of the spelling; a name the file declares | "declares nothing but the class's methods" |
| round 3 | `defined` file | a macro of the program's (`#define most 0xFFFFFFFFu`) | `no_program_macros` |
| round 3, open | `defined` file | its `#include`s, which the text read does not carry | nothing yet |

That is a deny list: each row names one C++ construct. C++ has more that change what a name means
(an overload or an operator found by argument-dependent lookup, a using-declaration, a deduction
guide, a default template argument, a conversion operator, a user-defined literal, an `#if`), and a
review finds the next only by thinking of it (SE1/U3: K3 is found only by reality or someone who does
not share the assumption). Fixing each as a class within its layer did not stop the next layer.
(SE1/T10: examples check the cases imagined.)

## The idea: say what may be there, not what may not

Two kinds of file, and two different reasons a list of what is allowed can be short:

- **A claims file is the prover's language**, written in C++ so it compiles (`model/forall.h`). The
  prover owns that language, so it can give its whole grammar, and refuse everything else. Nothing a
  claim needs is outside it today (the census below).
- **A `defined` file is the program's**, read as it stands (REQ1/SHAPE-1), so the prover cannot dictate
  what else it holds. But it takes only the method bodies from it, and what it must be sure of is
  that each name in those bodies means, where the prover reads it, what it means where the compiler
  compiles it. That can be checked directly, for every name, instead of listing what could break it.

### 1. A claims file: the grammar

At file scope, after comments, a claims file holds only:

```
claims-file  := item*
item         := include | claim
include      := '#include' '<' H '>'      H resolves to a header in a system directory (is_in_system_header;
                                          not a file under SUBJECT or -I that shadows one)
              | '#include' '"' F '"'      F resolves to the file `from/D` names, of a domain D of the set,
                                          or to one of the prover's own headers, known by their bytes
                                          (model/forall.h, model/runs.h, trusted/*.h: round 2's rule)
claim        := 'CLAIM' '(' name ')' body
              | 'CLAIM_OF_EVERY' '(' name ',' '(' params ')' ',' '(' args ')' ')' body
body         := what claims_reader.py reads today (already a grammar: it refuses any statement it
                does not know)
```

Refused, with nothing to enumerate: any other preprocessor line (`#define`, `#undef`, `#if`,
`#ifdef`, `#pragma`, `#line`); any declaration at file scope (namespace, using-declaration or
-directive, class, function, variable, alias, template, specialization, out-of-line member,
`static_assert`, `extern "C"`); and, inside a claim, any macro expanded but forall.h's and a system
header's (`UINT32_MAX`), so that the text a person audits is the text proved.

How it is checked: the top-level cursors of the claims file's own translation unit (libclang gives
`INCLUSION_DIRECTIVE`, `MACRO_DEFINITION`, `MACRO_INSTANTIATION` and every declaration, with the
detailed processing record already asked for), and its tokens for directives libclang does not give
as cursors (a `#` that begins a line followed by anything but `include`). One function, about 40
lines, replacing `no_specializations` and `no_members_here`.

**What it subsumes.** Every claims-side row of the table: the file's own namespaces and classes
(round 1), specializations (round 2), its own `HOLDS` (round 2), an out-of-line constructor (round 3),
and the open `#define` (round 3): each is a declaration or a directive at file scope, or a macro, and
none is in the grammar. The red cases stay, and each should now be refused by the grammar's message;
the per-shape refusals (`no_specializations`, `no_members_here`, exchange_claims.py's second-class
check) can then be deleted, after each case is seen refused without them (SE1/T3). The by-USR binding
of a claim's names stays: it is how the body is read, not a refusal.

**What it does not cover.** The set's own headers: they are the program's, and are what the class
compiles with. A claim's body: claims_reader.py's statement grammar already covers it. Whether a
claim says something worth proving: a person's audit.

### 2. A `defined` file: the methods, and the same bindings

The principal's draft: a `defined` file holds only out-of-line definitions of the class's own
methods, and its `#include`s are checked to be the set the class's header compiled with. The census
below shows what that costs, and suggests a stronger check that costs less:

**Recommended: binding equality.** For each method body the prover reads from a `defined` file, its
AST is the same, node for node, in two translation units: the `defined` file's own, as the program
compiles it, and the text the prover reads (the class, then the bodies, in its namespaces). The
same means: the same node kinds at the same offsets within the body, each reference bound to a
declaration of the same USR. Anything else is refused, saying the first node that differs.

That is stated in what C++ does, not what a file holds, so it needs no list:
- an `#include` that brings an overload, a specialization or a macro the text read does not have
  makes some node differ (another USR, or a literal where the text read has a field), or makes the
  text read fail to compile; an `#include` that changes nothing used is harmless and allowed;
- a declaration in the file (round 1's methods of another class, a name it declares) is either not
  used by a body read (harmless) or bound to something the text read does not have (refused);
- a macro of the program's (round 3) expands, in the file's own unit, to nodes the text read does not
  have at that offset (refused), which `no_program_macros` now catches by name.

So the round-1 rule ("declares nothing but the class's methods"), `no_program_macros` for `defined`
files, and the include check all become one check. What remains of a grammar is what the model
needs: the bodies read are of the class's own methods and constructors (by USR, as now), and the
file's using-directives at file scope are carried (as now).

**Its cost.** The `defined` file must be parsed as the program compiles it, with no error: its
include directories and its `-D`s. prove.sh knows `SUBJECT` only; a program whose source file needs
a configuration header or a define (`HAVE_POSIX_MEMALIGN` in gosh's core) needs `from/C` to say them
(a `compile FLAGS` line, or the file's entry in a `compile_commands.json`). That is a new word in
`from/`, so the owner's call (AGENTS.md: a new noun).

**The principal's draft, as an alternative.** "Only the class's methods, and the includes the same
set as the header's" is cheaper to build (a comparison of two include lists, and the rule already on
main since round 1) but is still a list: it does not see an overload brought by a header both
include in another order, or a `using` inside a namespace block. Of the census, it refuses what
binding equality refuses, and also gosh's core `crypto.cc`, below.

**Beyond this proposal.** The same binding equality could hold the class's own text to its header's
translation unit (subject_text copies it, and parses the header only to find where it stands); round
2's `needs` check (the declaration `needs` brings is the one the class binds where it stands) is a
special case of it. Not proposed now: one layer at a time.

## The census: what each would refuse today

Read, not run through the prover: a scan of every claims file and every `defined` line, at the
commits named. Claims files by a textual scan and by libclang (top-level cursors, macros expanded,
where each include resolves); `defined` files by reading them.

| Where | Claims files read | Refused by the claims grammar | `defined` files | Refused by binding equality | Refused by the principal's draft |
|---|---|---|---|---|---|
| strong-domains `prover/` and `course/` (5c3ac32 + the branch) | 30 | none | 1 (`sample/split/meter.cc`) | none | none |
| strong-coffee (`origin/main` 0743351, `src/strong/`) | 3 | none | none | n/a | n/a |
| gosh at the --gosh pin (823bf95) | 7 | none | 2 domains, one file (`Session`, `Nonce`: the core's `src/crypto/imp/crypto.cc`) | none expected (inferred: not built) | **refused**; and refused today by round 1's rule (run, below) |
| goshlib at gosh's pin (fb06722) | none | n/a | none (`proofs/*.from` use `needs` and `uses` only) | n/a | n/a |

Claims files: each holds only `#include`s and `CLAIM`/`CLAIM_OF_EVERY`. Every `<...>` is `<cstdint>` or
`<vector>`, resolved to a system header; every `"..."` is a header of a domain of the set or the
prover's own (`forall.h`, `runs.h`, a program's copy of `strong/subarray.h`); no macro is expanded but
`CLAIM`. Not read by the prover, and refused if they were: the three `sample/stats/strong/stats/*.claims.cpp`
(an older form, claims inside `namespace Strong { namespace Stats {`; STRONG_DOMAINS.md SHAPE-H shows them)
and `sample/bottle/bottle.claims.cpp` (`FLT_MAX`, a system macro, which the grammar allows).

gosh's `crypto.cc` (as the seam's patches leave it in `.build/core`): beside Session's and Nonce's
methods it defines `Crypto::myatoi`, `Crypto::unique` (with a static local), `AlignedBuffer`'s
constructor and destructor, five members of `Base64Key`, `Crypto::wipe`, `disable_dumping_core` and
`reenable_dumping_core`, two file-scope statics (`zero_with`, `saved_core_rlimit`) and two `#if`
blocks; and it includes `base64.h`, `byteorder.h`, `prng.h`, `fatal_assert.h`, `<cassert>`,
`<cerrno>`, `<cstdio>`, `<fstream>` and `<sys/resource.h>`, which `crypto.h` does not. The principal's
draft refuses it twice over; a grammar for it would need the core changed, against REQ1/SHAPE-1 and
queue item 43's done sentence ("read from its core unchanged"). Binding equality reads it as it
stands, provided the file parses with the core's flags.

**Run, 2026-12-16:** round 1's rule, on the branch, already refuses it. `tools/check.sh --gosh`
on `prover-names-by-decl` (cc0f107, on burst) ends `prooc: refused  crypto.cc:51: a declaration in
crypto.cc beside the definitions of Nonce's methods`, exit 1. So the deny list's own layer-1 fix
broke a proof of the program the prover exists for; a list of what may not be in a program's file
had to guess, and guessed too wide.

## What stays open either way

- **A used class's local in a loop** (round 3's remainder): in a body, not a file; neither list
  covers it.
- **Round 3's fixes are not re-reviewed**; this proposal does not review them.
- **The text read of the class itself** (above, *beyond this proposal*).

## Recommendation

Build the claims grammar first: it is small, refuses nothing the prover reads today, closes the open
`#define` case, and lets three per-shape refusals be deleted. Then binding equality for `defined`
files, after the owner decides how `from/` says a file's compile flags. Until then, in place of round
1's rule, which refuses gosh's `crypto.cc`: refuse a body read that binds (in the `defined` file's
own unit) to a declaration made in that file other than the class's own members. That keeps round
1's red cases refused (the bodies' `STEP` is declared there; another class's methods are not read,
by USR) and reads `crypto.cc` as it stands; its `#include`s stay open, as they are now. Each, as every change to what the prover refuses, with its red cases seen refused by the new
check with the old refusals taken out.
