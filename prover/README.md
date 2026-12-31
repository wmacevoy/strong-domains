> **Notice (2026-12-16): names are bound by Clang's declaration; a claims file has a grammar; what is
> carried into the text read is checked; three things are open.** The prover's translation of names
> could prove false claims (2026-12-15). Every name in a body is now bound by the declaration Clang gives
> it (`docs/PROPOSAL_names-by-declaration.md`); a claims file may hold, at file scope, only `#include` of
> a system header, of a file of the set or of the prover's own headers, and CLAIM (`docs/PROPOSAL_allow-list.md`);
> a `defined` file is read as it stands, a body bound to what that file declares refused; and every text
> carried into the text read is refused if it holds a program's macro, a compiler's macro such as
> `__LINE__`, or a preprocessor line (found as the preprocessor finds one, a `#` or `%:` with nothing but
> comments before it on its line: until 2026-12-18, QUEUE 91, one after a comment passed), or a trigraph
> anywhere in a file of the program's that is read, or in a claims file (`??=` and the rest: a compiler run with
> -trigraphs reads `??/` as a backslash and `??=` as `#`, and so a comment or a directive the text read here does
> not have; since 2026-12-18, the fresh review of QUEUE 89 to 95). Each was found by a fresh review (six rounds) and seen read or
> PROVED before. **Still open:** a `defined` file's own `#include`s are not carried, so a header only it
> includes may change what a name in a body means (binding equality, which would close it, needs the
> file's compile flags in `from/`: the owner's call); a local of a used class declared in a loop; and
> this batch's last fixes (no preprocessor line in carried text; `needs`, outside and closed-set text
> checked) have not been reviewed again; and what the program around a class may still do unread
(QUEUE item 103, the owner's call of 2026-12-18): an `assert` is refused; an exchange end's public
methods beyond its steps must leave it as it was, and a copy of an end is refused by the lint
(`EXCHANGE_ENDS`); a specialization of a domain's template from outside it is unsafe, and an
antagonistic build is assumed away (What is trusted): reviewed once before its merge, not since.
This notice comes down when those are closed and reviewed. See
> `prover/FINDINGS.md`.

# prover — a spike: C++ is the source, and the product is a proof

*(2026-11-17 and 18, on the branch `explore/proof-compiler`. A spike, not a requirement: nothing in
`docs/REQUIREMENTS` asks for it yet. What it found is in `docs/FINDINGS.md`.)*

`cpp-inv-gen/` reads C++ and writes C. This reads C++ and writes **what must be proven of it**,
for [Lean 4](https://lean-lang.org), and refuses a class whose boundary leaks. Nothing it writes ships.

**What is owed is derived from the C++ alone**: the methods, and the class's own
`bool invariant() const`. The proofs are hints. A person or an agent writes them, nobody trusts
them, and an audit checks them against what the C++ owes.

```sh
LEAN=/path/to/lean pixi run ./prover/SUBJECT=prover/sample prove.sh Gauge Tally Zeros Bits Ration Fuse Frame Stamp Histogram frame_begins Checksum Percent Dial Score Shelf Board bounded_of Tank   # generate, check, audit, compare (10 s)
LEAN=/path/to/lean pixi run python prover/test_prooc.py                # 49 refusals, 37 ways to be wrong, the rule for code that is not proved (9 minutes)
```

| | |
|---|---|
| `model/*.hpp` | the input: ordinary C++, which knows nothing of this tool. `Gauge`, `Tally` (an array), `Zeros` (a loop over a byte view), `Bits` (a shift by an amount known only when it runs), `Ration` (a method that throws), `Fuse` (one that ends the process) `Frame` (a subtraction of two ints) and `Stamp` (bytes copied) |
| `from/C`, `sample/` | a class read **where it stands** in a file of another program: `from/C` is one line, the file's path under `SUBJECT`. `Histogram` is the example, in a file that does not compile alone; `frame_begins` (a function) and `Checksum` take a pointer and its length; `Dial` takes a `Percent`, and relies on what that type says |
| `model/Bytes.hpp` | the byte view, a pointer and a length: the one way a model reads memory that is not its own |
| `prooc.py` | the generator |
| `ProocCore.lean` | the neutral core of the primitives, of no language: failure as `none`, how a loop says what happened, what a loop and a recursion rest on, what a method gives, a collection and the bridge; written by hand, once |
| `Prooc.lean` | C++'s primitives over the core (it imports `ProocCore`): its numbers, its views of bytes, its copies; what a model imports; written by hand, once |
| `gen/C.tree` | generated: what the reader read of the class, as JSON (`treefile.py`); each name with the declaration Clang bound it to, as file and offset (a `Name`'s `decl`, and a node's `decls` for the names it holds as strings). Every stage after the reader reads it and nothing else of the class: the model, what is owed, the laws and the comparison (`stage.py`, each alone), the claims, an exchange and its claims; none reads `cxxtypes.OPTIONS` or generated Lean (docs/QUEUE.md item 62) |
| `gen/CModel.lean` | generated: each method as a function, or `none` for a memory error; and the invariant, from `invariant()` |
| `gen/COwed.lean` | generated: **what is owed**, one statement, `C.Owed`. It imports the model and nothing written by hand |
| `proofs/CProof.lean` | by hand (or an agent): the proof, ending in `C.Proof.owed`, a proof of `C.Owed`. Trusted for nothing |
| `Audit.lean` | written by hand, once: what is asked of a compiled proof file before it counts |
| `allowlist.py`, `Parse.lean` | what a proof file may say, held to lists before Lean elaborates it; and the file as Lean's own parser reads it (*What a proof file may say*) |
| `gen/CDiff.lean`, `gen/C_diff.cpp`, `gen/C.script` | generated: the model and the C++ run on the same seeded calls |
| `scripts/C.py` | by hand, if the seeded calls would not reach far: more calls for the comparison |
| `build/C.bundle` | the product: hashes of the texts, Lean's version, what the audit found, and the axioms the proof rests on |

## Its parts

Each answers for one thing (the client, 2026-11-19: "think about domain based design for the
prover ... it will get too big to reason about too"). One boundary matters more than the rest:
**what was read, as data.** Before it, Clang; after it, functions from data to text.

| Part | Answers for | Asks Clang? | Refuses? |
| ---- | ----------- | ----------- | -------- |
| `clang_edge.py` | finding Clang's library, and the one question its binding does not answer | yes | no |
| `reader.py` | a class of the subset, read into `cxx`: every rule of the subset is here | yes | yes |
| `cxx.py` | the tree, as plain data; where `spike-tree/Cxx.lean` names a node, the same name | no | no |
| `treefile.py` | the tree as a file, `gen/C.tree`, and read back: the seam between the reader and every writer after it | no | refuses to write what is not of `cxx` or `cxxtypes` |
| `model.py` | the tree, as the model in Lean | no | no |
| `owed.py` | the tree, as what must be proved | no | no |
| `compare.py` | the tree, as the two programs and the script that compare model and C++ | no | no |
| `stage.py` | each stage after the reader (model, owed, laws, compare), run alone from a saved `gen/C.tree`: what `prooc.py` writes of it, by the same functions; and `stage.py facts`, what `prove.sh` reports of a class (the statements owed, whether it says an invariant), from the tree | no | no |
| `statement.py` | a statement's parts by name, from its own tokens: the shapes a statement read may have | yes | says what is of no shape; the readers refuse |
| `subject.py` | a class where it stands in another program: its text, and `pre(...)` at the head of the body | yes | yes |
| `claims_reader.py`, `claims.py` | a claims file read into the tree; and what is owed of it | the reader | the reader |
| `hunt_names.py` | claims made at random (seeded) to confuse the translation of names and loops, each false at a value run small does not take: each refused, or what it owes shown false by Lean (part of `test_prooc.py`'s full run) | yes | no |
| `hunt_code.py` | C++ written at random (seeded) to confuse the reader's binding of names: a function or a method beside namespace objects, variables and constants, static members, using-declarations, a class of a used class's spelling, fields and nested scopes of the same spellings; each refused or read as C++ binds it, by what the generator knows each use names, and read the same when every declaration is renamed (part of `test_prooc.py`'s full run; no Lean) | yes | no |
| `exchange.py`, `exchange_claims.py` | two classes as the ends of an exchange, from their trees; and a claims file of the exchange (`model/runs.h`) read into what is owed of every run | no; yes | yes |
| `lint.py`, `rules/` | the command, and one file per rule, each with its own state | yes | the rules |
| `ingress.py` | the rule between proved and unproved code, by words | no | yes |
| `prooc.py`, `prove.sh`, `judge.sh` | the commands: read then write; the order of the steps; and that nothing written has changed by a byte | | |
| `capped.sh` | each run of Lean, `leanchecker` and the audit that the prover starts, under a 2 GB cap of its own (a user systemd scope; refused where there is none, unless `LEAN_CAP=none`); with `--writes DIR`, every file read-only to it but DIR (a mount namespace: *What a proof file may say*) | no | no |
| `Cxx.lean` | what the C++ of the subset means, said once (`Cxx.exec`; undefined behaviour `none`), and how a tree prints back as words: trusted, each definition citing its clause (docs/QUEUE.md item 63) | no | no |
| `reading.py` | what must be proved for a class's reading to be checked, from Clang alone (`gen/Reading/COwed.lean`): its tokens, each name with its declaration and each declaration with its type. Trusted; imports nothing of the reader | yes | says what it does not state |
| `cxxtree.py` | the class's tree as `Cxx.lean`'s, and the proof that it is the reading (`gen/Reading/CProof.lean`): untrusted, checked by the kernel and audited; `prove.sh` says `READING C: reading checked`, or `reading trusted` and the meaning table's rows it lacks | yes (words with no meaning) | says what it does not reach |
| `spike-tree/tree.py` | the spike (2026-11-18) that `Cxx.lean` grew from: the same tree, as Lean data the kernel checks against the model and the source's words | no | says what it does not reach |

`sh judge.sh` proves the prover's own 20 classes and fails if a generated file differs from what
is committed: run it after any change here, then `test_prooc.py`.

## The four things it does

1. **Refuses a leaking boundary.** A class is a domain only if nothing outside can reach its state.
   Refused: a field that is not private, a friend, a base, a pointer or reference anywhere, the
   address of anything, a global beside the class. And what has no exact meaning here: signed
   arithmetic (overflow is undefined), a field the constructor leaves unassigned, a local with no
   first value.
2. **Says what is owed.** For every method: it commits no memory error from any state that satisfies
   the invariant, and it leaves the invariant true (or, if `const`, the state unchanged). With "a new
   object satisfies it", that is induction over every history, with no bound. The invariant is the
   class's own `bool invariant() const`, one `return` of a condition on the fields: a class that
   has none is refused, and one that claims nothing says `return true;`.
3. **Audits the proof, as something nobody trusts** (`prove.sh`, `Audit.lean`):
   - before Lean runs on it, the proof file is held to a list of what it may say (`allowlist.py`),
     so that nothing it says is a program of its own that Lean runs; and Lean runs on it, as the
     audit and leanchecker do, with every file read-only but a directory of its own (*What a proof
     file may say*);
   - what is owed is compiled before the proof is looked at, and the compiled files are compared
     after, since Lean runs what a proof file says while it checks it;
   - the proof is never read as text again. Of its compiled form: `C.Proof.owed` is a theorem,
     of exactly `C.Owed`, the generated one;
   - everything it rests on, followed to the end, uses only `propext`, `Classical.choice` and
     `Quot.sound`. So no `sorry`, no axiom of the proof's own, and no `native_decide` or
     `bv_decide`: those trust compiled code, which a proof file can swap for its own;
   - Lean's kernel checks every declaration of the proof again (`leanchecker`), which finds a
     proof put in with the kernel switched off.
4. **Compares the model with the C++.** The proofs are about the model. That the model is the C++
   is tested, not proven: the same calls to both, and after each call the result and whether the
   invariant holds, which the C++ computes with its own `invariant()`.

## A spike: the generator's reading, checked by the kernel

`spike-tree/` (2026-11-18; `sh spike-tree/red.sh`). For Gauge, and for Climb (a class with a `for`
and a `while`), the meaning of the C++ is said once in Lean (`Cxx.lean`), `tree.py` writes the
tree the generator read each method into (`reader.read`, the tree the model is written from) as
a tree of Cxx.lean's, and the kernel is asked that the tree is the method's words and that its
meaning is the model this generator wrote; for a loop, by induction on its rounds.
Eighteen ways of being wrong are each refused. It is not part of `prove.sh`; `docs/FINDINGS.md`
says what it showed and what it did not.

## Proofs drafted

`draft.py C` (prove.sh runs it for a class with no proof file) writes `proofs/CProof.lean` with
each statement owed tried by one automatic proof: the model's definitions and the primitives
unfolded, each `if` split, and Lean's `grind`. A statement it does not close is `sorry`, marked
LEFT, and prove.sh fails saying how many: a person or an agent proves those, and a lighter model
does well at it, with Lean's errors to go by. Nothing is trusted for this: the draft is a proof
file like any other, checked by the kernel and audited (2026-11-27: of the 32 statements of
`Ration`, `Fuse`, `Frame` and `Stamp`, 31 were proved so; the one left, Frame's `carried_safe`, a
lighter model (Claude Haiku) proved at its first try, given the statement, Lean's check, and what
it may not use). Then, of fifteen samples with their proofs taken away (104 statements, four
counting loops among them), 98 were proved by the draft, loops and all, and the 6 left by six
lighter-model agents at once, each given one statement's folder (1 to 6 runs of its check each):
every sample proved with nothing written by hand.

Each statement is tried in its own run of Lean, given `DRAFT_SECONDS` (30) of wall clock: a search
that does not end (maxHeartbeats does not bound all of grind's) leaves that statement LEFT, and
stalls nothing else (2026-11-29: `Seats`, whose invariant counts, stalled the draft past 35
minutes when its statements were tried in one run, before its counts were written as numbers;
now its draft takes 8 seconds, and leaves one statement).

**An exchange's draft** (since 2026-12-14, docs/QUEUE.md item 57). `draft.py --exchange A_B`
(prove.sh runs it for an exchange with no `proofs/A_BClaimsProof.lean`) drafts what its claims owe
in the same way: each field of `A_BClaims.Owed` a statement, and `Network.Codec.Is` of a wire end
four, one per field (start, a datagram read, one whose head is none, an act), each tried alone with
its Option do-blocks split before `simp` sees them, then the class's automatic proof (a `simp_all`
over a whole do-block was seen past 2 GB). What an honest run accepts, of terms and of datagrams, is
tried by its first two steps (`accepts_a_to_b`: one end acts, the other is handed what it sent). A
claim that the network knows no secret, or that the key seals nothing twice, is drafted from one
statement, `sent` (`Network.Sent`: in every world reached each term sent is covered, no secret but
under the key, and no nonce sealed twice), LEFT once for one agent; what the network can make of
what it was sent is `Network.known_covered`, proved once in `NetworkFacts.lean`, so no proof of a
claim reasons about `Network.Knows` again. `NetworkFacts.lean` is proved, not trusted: the trusted
part (`Network.lean`) is unchanged by it, and a proof that uses it is audited to its axioms as any
is. Of the sample's exchange (`claims/Sender_Receiver.claims.cpp`), 9 of the 16 statements are
closed by the draft (both runs accepted, the codecs' start and garbage, and the two secrecy claims,
7 and 5 lines, from `sent`); the 7 left were given one Haiku agent each and all proved, none by
hand (`wireSender_receive` on a second try). The proof is 730 lines, where the one written before
was 598: `sent` took 172, and the agent of `only_what_was_given_is_kept` (324 lines), working while
`sent` was not yet proved, built that run invariant again inside its own proof rather than use it.

## The invariant reviewed

A proof shows that the invariant holds, not that it says enough. "a fully automatic proof means
really the invariants should be audited. weak invariants is the core subject of a critical
review" (the owner, 2026-11-27). So beside each PROVED, `review.py` prints the invariant as the
class says it, or that it has none (then each method is proved safe from any state). It judges
nothing, fails nothing, and runs no Lean. It once also said which fields the invariant names
nothing of, and asked the automatic proof whether each method was safe without the invariant; the
owner, 2026-12-13: "if an invariant claims nothing, how does that harm --- it's just promising
safety", and the asking cost up to 5 GB a class. Both were taken out.

## When a proof is hard, the code may be

The owner, 2026-11-27: "consider a refactor if grind + haiku cannot prove a step: it is a sign the
complexity of the code might be more than what a code review can easily audit and change." First
ask whether the difficulty is the code's or the prover's way of writing it: one of the encoding (a
conversion Lean's library says awkwardly, a primitive not unfolded) is fixed here, in the prover;
the argument of a loop that does not count is a reviewer's in any case. The sign that it is the
code's is a proof that needs a fact the code does not say where it is used (a bound kept by a
caller two files away): then the boundary leaks, and a type should carry the fact. And the converse
does not hold: a step proved automatically may still be hard for a person to read.

## What is trusted

Chosen on purpose (SE1/U4), and all of it outside the proof:

- **The compiler and the machine are correct.**
- **The class is called correctly:** a `Bytes` it is given is what it says, that many bytes that
  may be read, fewer than 2^63. That it is used by one thread at a time, and with arguments that
  are apart where one may be written, is no longer only trusted: `lint.py` refuses a program that
  hands what is proved one thing twice where it may write it, as far as that is written at the call, and one that starts a thread beside state
  every thread shares. That a thread is handed only what is its alone, and that a signal handler
  touches nothing proved, are read by a person.
- **Everything outside the class commits no memory error.** `private` is checked by the compiler,
  not by the machine: a stray write elsewhere goes past it. `lint.py` refuses the ways of reaching
  in that are written (an address, a cast, a union), and no others. So the claim holds of a program
  only when every part of it is a domain proved this way, or is listed as assumed.
- **The generator's reading of the C++.** Tested by the comparison (it caught a wrong translation,
  `test_prooc.py`), not proven. Integer conversions are taken from clang's own tree, not worked out
  again. This is the largest thing trusted: all that is owed is derived through it.
- **A `pre( condition )` means at the head of its method's body what it means after its
  parameters.** The generator moves it there to read it. (C++26 evaluates it after the parameters
  are made and before the body; for a constructor, before the fields are, and there a condition
  that names a field is refused.)
- **For a floating type, that a number within finite bounds is finite and is a number.** What is
  proved is `a <= x && x <= b`, with Lean's `Float` for `double`. That no infinity and nothing that
  is not a number satisfies it is IEEE 754's to say; the comparison tries those values, and no
  proof here says it.
- **The invariant says enough.** `return true;` is proved as readily as a real one. But it is in
  the C++, a few lines, read with the class: there is no second text to read.
- **A wipe is made.** `Strong::wipe` (`trusted/wipe.h`) sets every byte of a field to 0 by volatile
  stores, which a compiler may not drop as dead: read by a person, and read by the generator as a
  memset of 0 or an assignment of 0 (since 2026-12-15, docs/QUEUE.md item 60).
- **A copy of no bytes makes no call.** `Strong::copy` (`trusted/copy.h`) is `memcpy`, and no call of
  it when the number of bytes is 0, where `memcpy` is undefined if a pointer is null: read by a
  person, and read by the generator as that `memcpy` (since 2026-12-19; the owner: "do the once
  version").
- **A window is what it says.** `Strong::subarray<const unsigned char*>` (the program's own
  `subarray.h`, read by a person) is read as the byte view. That its elements are there and stay
  is whoever makes one to keep: `lint.py` holds that it is a local or a parameter and that what a
  named one was made from is not changed, and lists each one made by code that is not proved.
  The comparison runs a copy of the class written in `prooc.py`.
- `ProocCore.lean`, `Prooc.lean` and `Audit.lean`, written by hand, once; Lean's kernel and its library; the three axioms.
- **A term is what `trusted/term.h` says, as `Network.lean` says it.** Each of term.h's functions
  is read as the function of the same name in `Network.Ops`, and that they mean the same is read by
  a person (term.h's bodies, Network.lean's definitions), and tested by the comparison: a class with
  terms is compared on terms built by those functions. A program whose terms are bytes gives the
  same declarations bodies of its own, read by a person; or, for the bytes around a cipher, ends
  over `Strong::Frames` (below), which need no bodies of its own.
- **The bytes around a cipher are what `trusted/frames.h` says, as `Frames.lean` says it**, read by
  a person once, here (since 2026-12-15). The bytes are opaque to both (round 7, the owner,
  2026-12-15): a frame is a blob the adopter's FRAME CODEC writes and opens (head, layout and cipher
  binding together, holding the key), a `Frames.Spec` (`frame`, `opn`) keeping one law, `Frames.Laws`
  (a frame it wrote opens to what it sealed); that its C++ is that Spec is the adopter's to prove or
  assume, as any part, and nothing here parses a byte. And **THE ONE K4** of the bytes, the perfect
  cipher at the bytes, of that codec, in two halves: *delivery* (formal, `Frames.Reach`): the network
  can hand an end bytes that open only if it knows the sealed term they are read as, so it cannot forge
  a frame; and *confidentiality* (not in `Reach`; every secrecy claim reads through it): nothing anyone
  computes from the frames sent tells more than `Network.Knows` of their terms. Of one key, held by one
  codec, lent (never copied: it holds the key) to one wrapper in its life, never to a second even once
  the first is gone or ended, for one pair of ends, each one state from its constructor on, in one
  session and never again. Shown wrong by a frame that opens which no end sealed, a payload or the key
  learned from frames, or the key used by a second codec, wrapper or session. Timing is not modelled.
  **Lengths are a second named K4**, the adopter's, stated of its codec beside the theorem
  (`Frames.Hides`, Sound.lean), not owed by the prover: the sample's codec fails it (`fields_not_hides`).
- **The operation list is sound (`Sound.lean`'s statements, read once).** Every operation an end may
  do to a term keeps every merge of users' values (`Network.Sound`, `Ops.sound`), so none tells one
  user's value from another, nor whether two are equal: only a `pub` may be a nonce, and only the key or
  a `pub` a key (`Ops.sealable`; of anything else `seal` gives `pub 0` and `opens` false).
- **What is read is what is compiled, for one target.** The prover reads the program as Clang
  (libclang) preprocesses it, with none of a build's flags, and `$CXX` compiles what is compared and
  run small. So text whose meaning the compiler chooses is refused (since 2026-12-18, the Fable review
  of 2c30391, finding 3; `clang_edge.compiler_chosen`): in the class's file and every file of the
  program's it includes, a macro the compiler defines itself (`__GNUC__`, `__clang__`, ...: the list
  is Clang's own), named anywhere, and a conditional (`#if`, `#ifdef`, ...) that tests a name no file
  read defines (the compiler's, a `-D` flag's, or one a header not read would give), but for the
  contracts' shim (`#ifndef __cpp_contracts`, defining only `pre`, `post` and flags with no body), or that
tests `pre`, `post` or `prooc_pre` (the prover's own `-D` names, which every reading defines and a build
with no flag does not) other than as `#ifndef pre` / `#define pre( condition )` / `#endif` (since
2026-12-18, the Fable review of 2cf947c, finding 11: `#ifdef pre` chose a safe class for the prover and an
unsafe one for g++), or a
name a file defines only as a default (`#ifndef W / #define W 1`, which `-DW=0` overrides; an include
guard aside), or a name its own file does not `#define`, outside a conditional, on a line before the
test (a later `#define` is a default a build's `-D` overrides), an `#undef` of a name a conditional tests,
and in a conditional on `__cpp_contracts` an `#undef` but of `pre`, `post` and the contracts' flags (an `#undef` under `__cpp_contracts` made a name defined for Clang and not for
`g++ -fcontracts`: the fresh review of the fixes of 2026-12-18, F1, F2); an `#include` whose name is made of the compiler's macro; and a declaration named `pre` or
`post`, which the prover's `-Dpre(x)=` erases where it is called (the fresh review of QUEUE 97 to 102,
F3, F4, F6). And
  `prove.sh` refuses a `$CXX` whose target differs from Clang's in a type's size, a char's bits or
  sign, or the byte order (finding 7). **Trusted:** that the build that ships is for `$CXX`'s target;
  and that a header the prover does not find (a claims file's stub is empty, `prove.sh`) gives
  nothing that changes the class: no macro (a conditional on one is refused, as no file read defines
  it), nothing else (finding 8). **The build is not antagonistic** (the owner, 2026-12-18; QUEUE item
  103): it compiles the files as they were read, and no definition, header, include path or flag
  changes what the text read means (redefining `int32_t`, a `-D` of a name the text tests); an
  antagonistic build can always make a proved class unsafe (docs/STRONG_DOMAINS.md, "Unsafe"). The
  checks above stay: they catch a build that differs by accident. **Unsafe, not trusted:** a
  specialization of a domain's template, or of a member of one, written outside it, which injects
  code into the domain (the fresh review of QUEUE 97 to 102, F2): one the class's file or a claims
  file sees is refused (QUEUE 98), one in a header neither includes is not seen, and a program that
  has one has no claim of that domain. **Refused, no longer trusted:** `assert`, in a proved class and
  in its claims, by its word wherever a file read writes it (in code, a `#define`, a conditional) and
  by the library's call of its failure (`__assert_fail` and the like) wherever a body reaches one:
  a build with `NDEBUG` compiles it away, and what followed rested on it (F5; a class says what it
  needs with `pre` or `THROWS`).
- **Lean runs a proof file's commands while it checks it.** `prove.sh` finds a proof file that
  writes over what it is checked against, and no more than that: a proof from a stranger is checked
  in a sandbox.

What an auditor of the meaning trusts once witnesses are written in C++ (the Lean kernel, the axiom
audit, the verdict-comparing tool, the C++ compiler and run, each witness's expected verdict, and the
list of what is unwitnessed) is in `docs/PROPOSAL_tree-shake.md`, "The trust layer".

## What a file read may be written with

(Since 2026-12-18; the owner: "an un-reviewable parser because it was not tested in small parts" is the
failure to avoid.) Each layer of what the prover reads refuses by default: what it accepts is a list,
and these are the lists, each printed from the code that holds it (a test holds the two the same).
Until 2026-12-18 each layer refused what a review had shown (a trigraph, a compiler's macro, a directive
after a comment, `assert`, `%:`), and the next review found the next form.

**Its text, below the syntax** (`accepted.py`; `python prover/accepted.py --table`). Every file of the
program read (the file a class or function is read from where it stands, a model of `model/`, and
every file of the program's either includes: not a system header, not a header of the prover's own,
known by its bytes) is held to it whole, and every claims file, which may hold `#include` alone of the
directives. **One way in** (since 2026-12-18, the Fable review of 2cf947c, findings 12 and 13: a header
`includes FILE` names was held to this list but not to `compiler_chosen`, and read after the prover's
prelude, whose `PROOC_INSIDE` it could test; the file of `outside NAME file FILE` was held to neither):
every translation unit a reader makes is made by `subject.parse`, and every file of the program's in it
is held by `subject.hold`, parsed as it stands by its own path with nothing before it, to these lists
and `compiler_chosen` together, whatever route reached it (the class's file, `uses`, `needs`, `outside`,
`includes`, `closed`, `defined`, `buffer`, a model of `model/`, a file a claims file includes).
`test_prooc.py`'s `held_parses` fails on any Clang parse under `prover/` outside it but those it names
with why (the lint, which reads the program around; `reading.py` and `cxxtree.py`, which read the text
`prooc.py` held, after it; Clang's probes). What each accepted directive and macro then means is checked where it is read: the names a
conditional tests (`clang_edge.compiler_chosen`: a name some file read defines, not as a default, or
the contracts' shim), the macros the text read uses (`subject.no_program_macros`: the prover's own,
and the system's below), what a claims file includes and declares (`claims_reader.grammar`). The lists
are made from every file it reads of its samples and of its consumers at their pins (2026-12-18): what none
of them writes is refused.

| Of a file read | Accepted |
| --- | --- |
| bytes | UTF-8; a line ends with a newline alone; no control character but the tab; no trigraph; a character beyond ASCII only in a comment, and none of U+00AD, U+034F, U+180E, U+200B, U+200C, U+200D, U+200E, U+200F, U+2028, U+2029, U+202A, U+202B, U+202C, U+202D, U+202E, U+2060, U+2061, U+2062, U+2063, U+2064, U+2066, U+2067, U+2068, U+2069, U+FEFF, nor of U+FE00 to U+FE0F, U+E0000 to U+E007F, U+E0100 to U+E01EF |
| a line spliced to the next (`\` at its end, spaces after it or not) | on a `#define`'s lines; in a `/* */` comment where it makes no `*/` |
| `#include` | a header by its name as written, `<H>` or `"F"` (no macro for it); read too, or refused, where it is the program's; in a claims file, a system header, a file of the set, or a header of the prover's own |
| `#pragma` | `#pragma once` alone: an include guard (not in a claims file) |
| `#define` | a macro of the program's, its body held to these lists, with no `#` or `##` in it (what it makes is then only tokens a list has held); where a class is read where it stands, its uses in the text read refused but for the contracts' shim (subject.no_program_macros); a name tested by a conditional (clang_edge.compiler_chosen) (not in a claims file) |
| `#undef` | a macro of the program's ended (not in a claims file) |
| `#ifdef` | a conditional on one name, which a file read defines (clang_edge.compiler_chosen) (not in a claims file) |
| `#ifndef` | the same, or an include guard (not in a claims file) |
| `#else` | a conditional's other group (not in a claims file) |
| `#endif` | a conditional's end (not in a claims file) |
| any other directive, or `%:` for `#` | refused |
| punctuation | `!` `!=` `%` `%=` `&` `&&` `&=` `(` `)` `*` `*=` `+` `++` `+=` `,` `-` `--` `-=` `->` `.` `...` `/` `/=` `:` `::` `;` `<` `<<` `<<=` `<=` `=` `==` `>` `>=` `>>` `>>=` `?` `[` `]` `^` `^=` `{` `|` `|=` `||` `}` `~`; `#` only as a directive's mark (no `#` or `##` in a `#define`) |
| keywords | `alignas` `alignof` `auto` `bool` `break` `case` `catch` `char` `char16_t` `char32_t` `class` `const` `const_cast` `constexpr` `continue` `decltype` `default` `delete` `do` `double` `dynamic_cast` `else` `enum` `explicit` `extern` `false` `float` `for` `friend` `goto` `if` `inline` `int` `long` `mutable` `namespace` `new` `noexcept` `nullptr` `operator` `private` `protected` `public` `reinterpret_cast` `return` `short` `signed` `sizeof` `static` `static_assert` `static_cast` `struct` `switch` `template` `this` `thread_local` `throw` `true` `try` `typedef` `typeid` `typename` `union` `unsigned` `using` `virtual` `void` `volatile` `wchar_t` `while` |
| identifiers | ASCII letters, digits and `_`; none with `__` in it or `_` and a capital first but `__VA_ARGS__` (a #define's own arguments), `__cpp_contracts` (the contracts' shim's one test (clang_edge.compiler_chosen)); not `char8_t`, `co_await`, `co_return`, `co_yield`, `concept`, `consteval`, `constinit`, `contract_assert`, `import`, `linux`, `module`, `requires`, `unix` |
| attributes | `[[maybe_unused]]`, and `alignas( N )` with N a number written; no other |
| literals | an integer; a decimal fraction; a character; a string | (forms in `accepted.LITERALS`)
| a system header's macro, in a file read | `CHAR_BIT` `INT16_MAX` `INT16_MIN` `INT32_MAX` `INT32_MIN` `INT64_MAX` `INT64_MIN` `INT8_MAX` `INT8_MIN` `INT_MAX` `INT_MIN` `PTRDIFF_MAX` `PTRDIFF_MIN` `SIZE_MAX` `UINT16_MAX` `UINT32_MAX` `UINT64_MAX` `UINT8_MAX` `UINT_MAX` `be16toh` `be32toh` `be64toh` `htobe16` `htobe32` `htobe64` `htole16` `htole32` `htole64` `le16toh` `le32toh` `le64toh` `stderr` `stdout` |

**What a reader may leave unread** (`claims_reader.NO_DROP`; `python prover/claims_reader.py
--no-drop-table`). Once a body, a claim, a constructor's initializer, the invariant, a `pre( ... )`, a
`checked`'s tests or a byte getter is read, every cursor Clang parsed under it is consumed by a node of
the tree read (each node records the cursors it was made of), or is one of these, or the reading is
refused. Each reader (the class reader, the claims reader, an exchange's claims reader) reads a body
through one walk, `claims_reader.held`, and no other (QUEUE 70, 71; the exchange's claims reader had
none until 2026-12-18, the Fable review of 2cf947c, findings 1 and 2); `test_prooc.py`'s `one_walk`
holds it, by the readers' words and by watching each run on the samples. The walk refuses, besides,
any declaration under the body that is `static`, `extern` or `thread_local` (made once, not each
time what is read runs). No attribute stands there (`[[ ]]`, `alignas`: `claims_reader.attribute_at`),
since libclang shows a cursor for only some. An exchange's claims refuse a reference besides (`Receiver&
q = r;` was read as a copy). The class
reader's two of its own are for what its nodes say without a cursor of their own: which function a
call calls, and the object a member is of.

| May stand unread (no_drop) | In | Why it changes nothing read |
| --- | --- | --- |
| consumed | both | a node of the tree read was made of it |
| part of a type | both | it stands in a type as written: a reference to a type, a template or a namespace; in a declaration, before the declared name; a template's arguments (in_type); never an attribute |
| same type | both | a conversion, cast or parenthesis whose type is its one child's, a reference's aside |
| same pointee | both | C++'s own conversion of a pointer to a pointer to the same type, `const` aside |
| same bits | both | a conversion between unsigned numbers (or bools) of one size, not of a number into a bool |
| widened to compare | both | a widening of a number that is not negative, under a comparison, through steps alone |
| callee | the class reader | the method or function a consumed call names, and C++'s pointer to it: the call's node says which |
| this of a member | the class reader | `this`, under a consumed member it reaches: the member's node says this object's |

**A statement's parts, by its own words** (`statement.py`; `python prover/statement.py --table`; since
2026-12-19, the Fable review of ba540b1, findings 7 and 9, QUEUE 125 and 127). libclang gives a statement's
parts as a list of children with no names: `if ( init; c ) a` has three, as `if ( c ) a else b` has, and was
read as it; the init-statement of a range-for has no cursor, and was read by nothing. So no reader takes a
statement's children by their place. The statement's tokens that lie in no child's extent are its own words,
and they must be the words of one of its kind's shapes below, each child where the shape has a part: the
reader then has the parts by name (`statement.parts`). Refused: a word no shape has (a part with no cursor,
or an init-statement), a child with no word of its own (a condition's variable: C++ makes its test unasked),
a kind not listed (`switch`, `do`, `try`, `goto`, a label). Every reader asks before it reads an `if` or
a loop, and the one walk (`claims_reader.held`) asks it of every statement under every body read, whoever
read it. An expression's parts are not held this way: each reader's own rules read them, and the walk above
refuses what is left unread. `test_prooc.py`'s `statement_cases` holds each shape and refusal alone.

| Statement | Its shapes: its own words, and its parts by name |
| --- | --- |
| BREAK_STMT | `break ;?` |
| COMPOUND_STMT | { #statement ;? ... } |
| CONTINUE_STMT | `continue ;?` |
| CXX_FOR_RANGE_STMT | `for ( #variable #range ) #body ;?`; `for ( #variable : #range ) #body ;?` |
| DECL_STMT | #declaration , #declaration ... ;? |
| FOR_STMT | for ( #init ; #condition ; #step ) #body ;?  (#init a declaration holds its own `;`; a part left out is None) |
| IF_STMT | `if ( #condition ) #then ;?`; `if ( #condition ) #then ;? else #else ;?` |
| RETURN_STMT | `return ;?`; `return #value ;?` |
| WHILE_STMT | `while ( #condition ) #body ;?` |
## The subset

Unsigned integers of 8 to 64 bits and `bool`, arrays of them with a fixed size, `static const`
numbers, locals, `if`, `return`, assignment, `+ - * / % & | ^ ~`, shifts, `+= -= *= &= |= ^=`, `++`
and `--` as statements, comparisons, `! && ||` (the right side not read when the left decides),
`while` and `for` with `break` and `continue`, bytes given as a view (below),
calls to the class's own methods written before the caller, a method (or a function) calling itself (below), `memset( FIELD, BYTE, sizeof( FIELD ) )`
of a whole array of the class, `memcpy` (below), and `throw` (below). One class, its fields given values by each
constructor, in its initializer list or its body.

**A loop** becomes two functions: one round, and rounds until done, which gives `none` if a stated
number of rounds is not enough; with enough, it is the C++'s run. What is owed says that for some
number there is a result that keeps the invariant: so the C++ ends, and commits no memory error.
How many are enough is a hint in the proof, and nothing owed names it.

**A method that calls itself** (since 2026-12-13, `sample/qs/quick.h`; docs/QUEUE.md item 55, part 1)
becomes two functions as well: its step, one call of it, handed `recur`, what to call where it calls
itself; and the knot, which hands the step itself with one less of `fuel`, and gives `none` at none.
So that it ends is said of one call: `Prooc.rec_within` (written once, as `done_within` is for loops)
proves the whole from the step, for a measure that each call of itself makes smaller (hi less lo for
quicksort), and the brief of a statement left says so. (A proof need not use it: quick's ending proof,
by Haiku, does its own induction on `fuel`. Commit cb746ce says that proof went through
`rec_within`; that was so of the first one only, replaced when quick moved to `swap`.) It calls itself only directly (two methods
that call each other are refused, as a call of a method not written before is), not in a loop, and
not if it may throw or end the process (not yet). Stack depth is not modelled: enough memory and
stack is the environment's K4 (docs/STRONG_DOMAINS.md, "No cycles through the ABI").

**What C++ leaves undefined is `none`**, as a read outside an array is, and "commits no memory
error" in what is owed includes it: a shift by an amount that is not a literal, at the width or
more; a division or remainder by a number that is not a literal, at zero.

**Bytes that are not the class's own come as a view**, read only. Either a `Bytes` parameter, read
by `at()` and `size()`; or, as ordinary C++ has it, a pointer to const bytes with their number, an
unsigned 64-bit parameter, next after it: read by `p[i]`, and the number by its name. What is owed
is that every `i` is below it. A `const char*` (signed bytes) is read through a
`const unsigned char*` local made from it once. A pointer is never moved, compared, kept or handed
on. **Trusted:** that the caller's pointer does point to that many bytes.

**A class proved under another name** (`from/C` with the words `class NAME` after the path): the
class is called NAME where it stands, in its namespaces (say `Strong::Wire::Header`), and C is
the name it is proved under here (say `WireHeader`): the Lean names and the files are C's, the C++ the
comparison is compiled with is the class's own. So two parts' classes of one name are two domains.

**A function that is not a method** (`from/C` with the word `function`) is read as a class with no
state and one method, `call`: what is owed of it is that it ends and commits no memory error, for
every argument. `from/C` may name it with its namespaces, `FILE function Measure::imp::greater`,
where two functions have one spelling; C is then the domain's name. **A function may call a
function of the set** (since 2026-12-04, `sample/calls/greater.h`): `uses U`, where `from/U` says
`function`, and the call is the call of U's model, on its one state, with what U expects of its
caller, or may throw, owed at the call as at a method's. `Measure::greater`, the boundary, calls
`Measure::imp::greater`, the implementation; its `from/` file says `uses Bounds` too, for what the
text it calls is written with.

**What a method expects of its caller is said by a type.** A parameter may be a value of another
class read here (`from/C` has a further line, `uses U`), proved in the same run before it
(`prove.sh U C`; since 2026-12-18, a `build/UProof.olean` of an earlier run is not enough: U's text
may have changed since, the Fable review of 2c30391, finding 4), and whose `from/U` names U itself, not
`class NAME` (C++ binds the spelling U where C stands: F7 of the fresh review of QUEUE 97 to 102). What is owed of the method is then owed
only for values that satisfy `U`'s invariant, which `U`'s own proof shows of every value its
constructor and methods can make. A constructor may take arguments: it is owed to establish the
invariant whatever they are. So nothing is checked when the value is used, and nothing is trusted
of the caller: C++ lets no other value arrive. Such a parameter is used by calling its public
const methods. **Each class is proved apart:** if `U` says too little, `U` is proved and its user's
proof fails; if `U`'s constructor does too little, `U`'s proof fails.

**A part** (since 2026-11-25): a field may be a value of another class read here, which the
class has (`from/C` says `uses U`, as for a parameter). The has-a rule: "the two most important
limitations is not reasoning between several classes. this can be a single class with a has-a
relation to the classes in question" (the owner, 2026-11-24). A part is made by its constructor in
the initializer list, `tray()` or `tray( arguments )`, and must be written there; its public const
methods may be called in expressions and in the invariant, and its other public methods, handed
numbers (or a term: below), as statements of their own. It is never copied, assigned or handed on, so it changes
by its own methods alone. The invariant is then each part's own and, after it, the class's
condition; one that calls a part's method is that the condition has a value and it is true. So
what is owed of the class is owed of every state whose parts keep their own invariants, and
keeping them is owed again here: the proof shows it from each part's proof (it may import
`UProof`, which the audit holds fixed with the class's own files). Each part is still proved
alone: if a part says more than is so, the part is proved and the class that has it is not
(`sample/has/`: a `Station` has-a `Water` and a `Tray`, and keeps the rules that span them: a
shot only where the tank has the water and the tray the room, and the tray holds the drips of the
shots since it was emptied). The comparison's C++ says only the class's own `invariant()`, since a
part's fields are private: the parts' invariants are compared in their own runs.

**A part's method handed a term: an end as a part** (since 2026-12-19, `sample/porter/`: a `Porter`
has the two ends of `sample/frames/` as parts and takes their steps itself; the owner, 2026-12-19, of an
end held where nothing outside reaches it: "domains restrict work to the the domain"). A part's public
method may be handed a `Strong::Term` the method holds by value: the name of a parameter or of a local
(`sender.act( given );`, `receiver.receive( HERE, sent );`); and what a part's const method gives
back, if a term, is read as a local's first value and nowhere else
(`Strong::Term sent = sender.act_gives( given );`). **Why this is sound in the model:** a term is a
value (`Network.Term`), as a number is. The part's method is read from the part's own text as a
function of the part's state and its arguments, and what is owed of it was proved of every term it
could be handed, so nothing is owed at the call that a number's call does not owe; the C++ hands it a
`const Strong::Term&` to a parameter or a local of the caller's, which the part cannot change (a term
by a reference that is not const is refused where the part is read), cannot keep by reference (a
reference kept is refused there too) and has no other way to reach, so the call is that function of
that value. The class that has the part reads only the part's ABI (which methods, const or not, what
each takes and gives) where it reads the call; the term adds nothing to what it reads. What it
*reasons from* is more, today: the porter's proof is of its ends' models, so the porter is a member of its
ends' domain (`Framed`: the two ends, their exchange, the porter; *The unit is the domain*, below), and is
not yet a part seen as a user sees it (REQ18/DOM-4). When an end of terms can state the law the porter needs
(docs/QUEUE.md item 137), the porter moves out of that domain and becomes the sample of that. So what is true of an end only because of who takes its steps can be the
invariant of the class that has it, proved of that class's own methods: the porter's is that its
receiver replies to no one or to HERE, which the receiver alone cannot say and which no longer proves
once the porter gives its user the receiver's step (`test_prooc.py`, "the porter"). **Still refused,
just outside it,** each a red case there: a term handed to a part's method that is not a name (one
made where it is handed, a field: not yet); a term handed to the method of a value that is no part (a
local, a parameter: as before, "not one of term.h's functions"); what a part's const method gives
back used other than as a local's first value (given back, handed on: not yet); a part's method
that changes the part called for the term it gives (`Strong::Term t = sender.act( given );`, the
plain `Sender`'s step: one that changes a part is a statement of its own, so an end whose step
gives and changes at once is not yet taken as a part); a term handed to a part's const method that
gives a number (not yet: none of the prover's own does); `Strong::key()` in a class with a part that
holds a `Strong::Cipher` (*A handle of the cipher*, below); and, as of any part, the end copied out, given
out by reference, or handed on. **Not yet, and said:** such an end is seen by the class that has it
through its model, not its laws (docs/QUEUE.md item 137), so that class is inside the end's domain, the one
place a model may be seen: from outside it, an end that states no laws is refused ("it uses U, of another
domain, which states no laws"). A class whose ABI takes a term may say
`laws` (its law file names `Network.Term`; a red case adds the line to `from/FramedSender`), but the
laws it would need say something of every term (that a receiver handed anything replies where it did
or to who handed it), and the claims language has no loop over every term. The class that has the ends
is not an end of an exchange, and nothing claimed of an exchange is
said of it (`exchange.py` reads two classes, as before). An end of an exchange may itself have an end
as a part: its `receive` may hand the part's step what the network hands it, and its `act` handing
the part what its user hands it is refused as any other use of that is (`test_prooc.py`,
`end_as_part_cases`).

**A call** to a method of the class is the model of that method. A private method is read and may
be called, and nothing is owed of it alone: it is not on the boundary, and may be called where the
invariant does not hold for a moment. A method that changes the object is called as a statement,
not inside an expression.

**A throw** (`throw E( ... );`, since 2026-11-27) ends the method and tells its caller. Its model
gives back a `Prooc.Outcome`: what it returned, or that it threw; and the state a throw leaves is the
state the method had made by then, so what is owed of it is what is owed of a return: no memory
error, and the invariant kept (C++'s basic guarantee, proved). What is thrown is made of literals
alone and is not read, so it says nothing of the state; that its constructor commits no memory error
is trusted. The comparison catches what the C++ throws and sets it beside the model's.

**An end of the process** (since 2026-11-27): `exit( n )`,
`_exit`, `_Exit` and `abort()`, anywhere in a method's body (in a class read where it stands, from
its file's own `#include <cstdlib>`, whose standard headers are carried before it:
`sample/made/latch.h`). `assert` was read so until 2026-12-18 and is refused since (QUEUE 103: a
build with `NDEBUG` compiles it away). Its model gives back that the process
ended, and nothing is owed of the state it leaves, since nothing of the program runs after it; what
follows it may rest on it. Just before an end, a call of the system's that writes one string literal
whole to `stderr` or `stdout` (`fputs( "...", stderr )`, `fprintf( stderr, "..." )` with no `%` in
the literal, `puts`, `printf`: `reader.SAID`) is passed over: it says why, reads nothing of the
program's, and reads the literal to its end alone. Any other call there is read, and so refused
(until 2026-12-18 any call of literals passed, and `fwrite( "x", 1, 4000, stderr )` read 4000 bytes
of 2: the Fable review of 2cf947c, finding 9). The comparison stops where the C++ ends, and both say so (`model/Fuse.hpp`). **Not yet:**
an end in a constructor, a throw or an end in a class template, a call of a method that may end
the process, and `try`.

**A call of a method that may throw** (since 2026-12-04, `sample/thrown/pile.h`). Nothing is caught:
what it throws, its caller throws, with the state as the call left it. So the caller is a method
that may throw, and, as for a throw of its own, is owed never to unless it is declared:
`smaller` gives the pile two numbers before asking for the least, declares nothing, and is proved
never to throw; `least_or_throw` may give it none, and declares the throw. Such a call is read where
its throw can be passed on: as `return call;`, `T x = call;`, or a statement of its own, and not
inside an expression, a loop, or a branch of more than one statement. It may be a call on a part
(since 2026-12-07): `Lowest` (`sample/thrown/lowest.h`) has a `Pile`, and its `least` calls the part's and declares the throw.

**What may end the process or throw is declared** (since 2026-11-28; the owner: "declare all
throws/exits (uncatchable throw)"). What may throw says so in its declaration, where `noexcept`
would stand: `THROWS( E, ... )` (`trusted/throws.h`; REQUIREMENTS_v5, since 2026-12-04), read from
its tokens as `pre` is (code only: a THROWS in a comment or a string is not it, and THROWS said twice
is refused). What it lists is what may be thrown (since 2026-12-18, QUEUE 95): each name must be the
name of one class defined in the text read and of no other type there (no alias, typedef or
template parameter of that name), so that C++, looking it up from any scope, finds that class; and each `throw` in the body, and each type a method or function of the set it calls may
throw (its own list, or of one that lists none, its own throws), must be a class listed or derived
from one. A function outside the program that may throw says no type (its contract says `throws`
alone), and is not held. What may end the process is declared in a class's `from/C` (or `declares/C`,
for one of `model/`), one line each, `ends NAME: why`, of a method or a constructor (by its name in
what is owed: `new`, `new_s`, ...); the why is required: a declaration is a decision, and says what
it is for. A `throws` line there is refused (under `STRONG_ABI=v4`, which reads a program written by
v4's rule, it is read as before). What can end or throw and is not declared is owed never to: `NAME_never_ends`,
`NAME_never_throws`. So an `abort()` that is not declared is no longer a test run when the program
runs but a statement proved of every call (`sample/made/latch.h`: `see`'s is declared, `mark`'s is
proved; each was an `assert` until QUEUE 103). A declaration of a name the class does not have, or of a method that cannot do what it
says, is refused, so a declaration never says what is not so.

**A constructor that tests and throws** (since 2026-11-27, `sample/made/mark.h`). Besides assigning
each field, a constructor's body may test what it is given and throw (`if ( c ) throw E( ... );`,
with no else), `memset` and `memcpy` into its arrays of bytes, from its parameters; and it may take
a view, as a method does. Its model then gives back a `Prooc.Outcome`: the object made, or that it
threw. What is owed is that it commits no memory error for anything it is given, and that the object
it makes, where it does not throw, satisfies the invariant. Every element of an array must have a
value where it does not throw: a fill or a copy assigns the elements it covers where its place and
its length are numbers written out, and the class is refused if one is left with none. A method that
makes a value of such a class throws what its constructor throws, as does a class that has one as a
part. The comparison makes no object until a line of the script makes one, and both say where the
constructor threw.

**Several constructors** (since 2026-11-27): each is read, and owed as the one is; each is named in
the model by what it takes, `new_` and its parameters' names (`Mark.new_s`, `Mark.new_b`), and one
that takes nothing is `new`. Where a value of the class is made, the constructor called is the one
C++ calls, as Clang resolves it. A copy or move constructor that is `= delete` or `= default`, as
Clang says of the declaration, is C++'s own and passed over; one written out is refused (until
2026-12-18 one with `default` or `delete` among any of its tokens passed, a body's `switch` with a
`default:` among them: the Fable review of 2cf947c, finding 10). **Not yet:** several constructors in a class
template, or in a class with a buffer.

**Part of a view handed on, and another value's bytes** (since 2026-11-27, `sample/made/keeper.h`).
A value of another class made as a local may be made by a constructor that takes a view, of part
of one of the method's own: `Mark head( p, 8 )`, `Mark rest( p + 8, n - 8 )`. Its model is
`Prooc.Bytes.sub p j n`, `none` unless those bytes are all in the view: so what is owed of the
maker is that each part it hands on is within. A const method whose body is `return FIELD;`, of one
of its class's arrays of bytes, gives where they begin (`data()`): it is owed nothing, since it
reads and writes nothing, and a `memcpy` from it (`memcpy( kept, head.data(), 12 )`) reads that
array of that value, owed within it as a copy from the class's own array is.

**A view of the object's own bytes, handed to its own method** (`pick( a, 4 )`, `take( a + from, 3 )`,
`a` a field) is a copy of those bytes made at the call in the model (`Prooc.Bytes.ofArray`), and the
array itself, live, in C++. So it is refused where the method called, or any function it calls whose
text is read, names that array (`reader.view_apart`, by Clang's binding of each member named there;
since 2026-12-19, the Fable review of ba540b1, finding 3: a callee that wrote `a[0]` and then read the
view read 200 where the model read 1, and one that copied the view into `a` overlapped). A method that
never names the array cannot tell the copy from the array. Not modelled live: that would make every
view of a field a place the callee's writes reach, a change of the model's `Bytes`, where the refusal
is one rule at the one call.

**A class proved once is not proved again** (since 2026-11-29: "development that checks n domains
for the n+1 domain is O(n^2) and it shows"), and since 2026-12-17 each check of it is keyed by what
decides its verdict and nothing else ("if an old proof works, then it does work"). Each time, a
class's text is read and everything is generated (its model, what it owes, its reading, what its
claims and laws owe, the comparison's script); then each check has a key (`replay.py`), kept beside
what it builds, and a check whose key is as when it last passed here is not made again:

- `build/C.lean.key`, **the kernel's verdict** (and the audit's, and leanchecker's) on all of C's
  Lean: Lean's version, the audit's rules (`Audit.lean`), what a proof file may say
  (`allowlist.py`, `Parse.lean`), and the text of every Lean file that C's
  modules import, followed to the end: its generated Lean (`gen/`), its proofs (`proofs/`), the
  prover's library (`ProocCore`, `Prooc`, `Network`, `NetworkFacts`, `Frames`, `Cxx`), and the
  Lean of the classes it uses. Said `KERNEL C: ... not checked again`.
- `build/C.compare.key`, **the comparison**: the Lean program it runs (its `Diff` and all it
  imports), the C++ it compiles (every file the compiler's own `-M` list says it includes, system
  headers too), the compiler's version and flags, and the script. Said `COMPARED C: ...`. A class
  it sees by its laws is in its proof by those laws alone (queue item 49), so a change inside that
  class keeps C's kernel verdict; but C's comparison and run small run that class's code, and are
  made again (seconds, not a proof).
- `build/C.run.key`, **the claims run small**: the C++ it compiles, every file included, the
  compiler's version and flags. Said `RAN C: ...`.

Every key hit: `PROVED C: as when it was last proved here`. An exchange has the first and the last.
So a change to the prover's Python that leaves what it generates byte for byte as it was makes no
check again; one to a library file makes again every class that imports it, and no other; a
consumer's lane makes again only the classes whose generated Lean, proofs or C++ changed. A failure
leaves no key. `PROOF_CACHE=off` makes every check again (a release does). Red cases:
`test_prooc.py`, `replay_key_cases`.

*Why a verdict cannot depend on what is outside its key.* The kernel's verdict on a module is a
function of the module's text, the environment its imports make, and Lean itself. The key holds the
text of every file in the import closure, so the environment is made from text the key holds,
provided each imported `.olean` was made from that text. That is held two ways: what C compiles
itself is compiled again whenever the key misses; what another check made (a used class's model,
an exchange's ends) is used under the key only if it is a module of a class proved before this one
in this run (`replay.py --made`: as a proof's imports are held, *What a proof file may say*), and
`build/M.olean.src`, written by that check when it
passed (and removed when it starts again), names the hash of the text closure M has now; else there
is no key, and the check is made as ever (and makes no key, and no stamp, after).
A class not yet made in this run has in `gen/` the text an earlier run left: a key of that text
stood for a check that is refused when made (the Fable review of ba540b1, finding 11; until
2026-12-19). And `build/` keeps of a class's own compiled modules only what its key holds
(`prove.sh`, `forget`): a class made again has each removed first, so its proof imports none of
its own that `prove.sh` makes after it (its `ClaimsProof` of the run before: the same review,
finding 12); on a hit, one its key does not hold (its claims file or `laws` line since removed) is
removed, so no later proof imports it. A hit is proved already (the owner, 2026-12-19): a cache
mistake is repaired here, in the key or in what `build/` keeps, and a hit is never counted for
less. Red cases: `test_prooc.py`, `cache_mistakes`. The imports are
found from each file's header by `replay.py`, never listed by hand, and a header it does not
understand makes no key; `replay_key_cases` holds its reading to Lean's own (`lean --deps`) on
every Lean file it proves. The audit and leanchecker read the same compiled modules, and the audit
is compiled from `Audit.lean` by the same Lean. What would break this, each a K4 written down: a
Lean file read at elaboration that is not imported (`include_str`, or IO run by `#eval`, `run_cmd`,
`initialize`: a proof file may say none of these, *What a proof file may say*; no generated Lean
does; and a file in the closure that says any of these words makes no key, so is checked every
time; a `Diff` program, whose reading of its script is the comparison, is the one allowed); an
environment variable that changes what Lean does (`LEAN_PATH` is set by `prove.sh`; no other is
read); a Lean that says the same `--version` but is another build; a `build/` edited by hand; a file
edited while Lean runs (the key is taken again
before it is written, and none is written if it differs; a change in the moment between is not
seen). The comparison and run small rest likewise on the compiler's own `-M`
list, on its `--version` for the compiler itself, and on the script's text; what a run reads that
is not one of those (none does) is outside the key, and so are the shared libraries it loads (the
sanitizers', libstdc++), taken to change only with the compiler.
A `build/` written by a proof's elaboration, a K4 here until 2026-12-17, is refused by a check
(QUEUE 78): *What a proof file may say*.

**The store** (since 2026-12-29; `PROOF_STORE`, a directory; the owner: "tests take seconds: what
moves back to this? ... what lets coders move on instead of sit on their hands?"). The keys above
are kept in a domain's own `build/`, so a copy of the domain elsewhere (each case of
`test_prooc.py` proves in one, a CI run, another checkout) made every check again. With
`PROOF_STORE` set, the verdict of each run of Lean on a file, of the audit and of leanchecker is
kept there too, each under the key of what decides it: `replay.py lean --built` of the modules that
run reads (for Lean on a file, its module; for the audit of `N`, `NOwed` and `NProof`; for
leanchecker, the module it is asked of), so the same key as above, of one run's modules instead of
all of a class's, with the kind of check. An entry holds the verdict, what the run wrote (its
output and errors, byte for byte), and for an accepted Lean run the `.olean` it made. A later run
of `prove.sh` that makes the same key, in any copy, does not make the check: it says `KEPT WHAT:
accepted already` (or `refused already`) with the kind and the key, writes what the check wrote, puts
the `.olean` in `build/` by a rename, and goes on, or fails, exactly as after the check itself: so
`build/` after a hit is what it is after the run, and nothing later knows the difference. Not set,
nothing changes; `PROOF_CACHE=off` reads and writes none of it (a release makes every check).
`PROOF_STORE/log` has a line for each check asked for: `kept` or `made`, and its kind.

- *The key has no path in it.* A file is named in a key by where it is in the check (a library
  module as `lib/M.lean`, the rest as `gen/...`, `proofs/...`), never by where the check is: until
  2026-12-29 the library's files were named by the prover's own path, the one thing that made a
  copy's key its own. The text of every file in the import closure, Lean's version, the audit's
  rules and the allow-list are in it as before: a byte changed in any of them is another key.
- *Proved wrong is also proved* (the owner, 2026-12-29). A refusal is a verdict, and is kept as an
  acceptance is: Lean's (status 1, and an error at a place in a file among its lines), the audit's
  (status 1, and `REFUSED:`). A hit gives the same lines and the same exit code. What is no
  verdict is never kept: a run killed (at the 2 GB cap, or otherwise: any status but 0 and 1), one
  that did not start, a status of 1 that is not the program's own refusal (a file not found, no
  room to write), an acceptance with no compiled file, a check with no key (an import with no
  compiled file in `build/`, a file that may read the world), a text that changed while the check
  ran (the key is taken again before anything is kept), and leanchecker's refusal (never expected:
  made again each time).
- *Who writes it.* `prove.sh` alone, outside the seal, after a check it ran sealed: a run with
  `LEAN_CAP=none` (neither capped nor sealed) reads the store and writes nothing. What is under
  check cannot write it: the seal (`capped.sh --writes`) leaves a proof one directory to write, of
  its own, and every other file read-only, the store with them; and a proof file may say nothing
  that reads or writes a file (*What a proof file may say*). It could be read by a sealed program,
  were one to try, unless it is under `/tmp`, `/var/tmp`, `/run` or `/dev/shm`, which the seal
  empties: it holds verdicts and compiled files of texts, no secret. An entry is written whole
  beside its place and renamed, and never written over: two runs keeping one key leave one entry.
- *A hit is proved already; a mistake stops the run.* Each entry starts with the hash of the rest of
  it, and says its own name, kind and key: one that is not what these say is never used, `CACHE
  MISTAKE` is said, and `prove.sh` fails there, before any other failure (the owner, 2026-12-19: "a
  release CI that discovers any cache mistake is a stop and repair before any other (not cache
  failure) error"). The K4, the one `build/` already carries ("a `build/` edited by hand"), now in
  a shared place: whoever can write the directory can write an entry that is whole by its own
  hash; a later Lean run imports a compiled file on the store's word, as it does one in `build/`.
  So the store is for a machine and its users that the proofs are already trusted to; a release
  proves with `PROOF_CACHE=off`. Nothing removes entries: the directory may be deleted whole at any
  time, and is then filled again.
- *What it does not keep* (measured 2026-12-29, a small class, 38 s proved alone: Lean 24 s, the
  claims' reading 5 s, the class's reading 2.5 s, the compiler 2 s): the comparison (a Lean program
  run on a script, and the C++ compiled), the claims run small, `draft.py`'s tries (Lean on a
  statement with no proof yet: no verdict of a proof), and everything read and generated,
  which are made each time; the comparison's and the run's keys (`replay.py cxx`) still have the copy's path in them.

Red cases: `test_prooc.py`, `store_cases` (`ONLY=store`).

**The judge, side by side** (since 2026-12-18, strong-domains issue #8, item 2). `judge.sh` proves
its classes each in a process of its own (`prove_many.py`), as many at a time as the machine has
cores, and prints what one run of `prove.sh` over them would, class by class, stopping where it
would. What makes the two the same: each class is proved with what the one run hands it (the
classes before it, `PROVE_AFTER`, for its claims' `--with` and `--file`); every class's tree, which
the claims of each class after it read, is written first, each class read by a run of its own
(`READ_ONLY=1`: a class and those it uses are read from their sources, never from another's `gen/`),
and is written again only by a rename (`prooc.py`), the same bytes; and a class
starts only once each class whose Lean its own Lean files import (by `replay.py`'s reading of
their headers, never listed by hand), or that its `from/` file names, has passed. An import of no
class it knows makes it wait for every class before it; and once it has passed, its files are read
again, and an import it did not wait for proves it again after every class before it. The library's
compiled files are put in `build/` by a rename and only where they differ, as two runs share it.
`JUDGE_JOBS=1`: the one run of `prove.sh`, as before. Red cases: `test_prooc.py`, `judge_order`.

**What a test's verdict is keyed by** (since 2026-12-18, QUEUE 96; `testkeys.py`; since 2026-12-29
only where `TEST_KEYS=on` asks for it, the principal: tracing costs a small case more than its Lean
did, and a case's key misses on any change to a script of `prover/`, where *The store* keeps each
Lean verdict and the case's reading is made again in seconds). A case of
`test_prooc.py` whose key is as when it last passed here is not run again, and its output is given
as it was, "as when last run here": "the future cost is the same" (the owner, 2026-12-18). Its key
is of its own text (the case as the suite holds it, each function by its code and each global it
names, followed to the end, so a change to one red case's expectation reruns that case alone),
Python's version and the environment it runs in, and every file it read: the case runs under
`strace`, which sees each file named by the case and by everything it starts (`prove.sh`, Lean,
the compiler, each tool), never a list kept by hand. A file of this repository is held by its text,
one outside it (Lean's, the compiler's, Python's) by its size and time, a directory listed by its
names, a path looked up by whether it is there; what the case made under its own `TMPDIR` is not an
input, a file it copied there is its source, read where the copy is read, and a `.pyc` is its `.py`.
Where no key can be made (no `TEST_KEYS=on`, no `strace`, a trace line not understood, a case that holds what is not
read) the case runs as ever. `PROOF_CACHE=off` runs every case. A proof's verdict in a case is the
kernel's, by `replay.py`'s keys as ever; this keeps whether the case passed, not a proof. What
would break it, each a K4: a statement of `test_prooc.py` outside every case's code that changes
what a case does other than through the environment (which is in the key): the suite's own file is
held only as far as a case's code reaches, so that a change to one case reruns that case alone; a
program that decides by a file's time or size without reading it (as make does; none here); a file read by a program the case did not start (a server); a test whose
verdict depends on the wall clock (`draft.py` gives each try 30 s, QUEUE 80). Red cases:
`test_prooc.py`, `keyed_reads` (seen red with a copy's reads kept as its own path's).

**What a proof file may say** (since 2026-12-17, QUEUE 78; the owner, 2026-12-17: "ok.", to "is this
a white-list set of allows?"). A proof is allow-listed as a proof by the audit and the kernel: its
type exactly `C.Owed`, its axioms the three. But Lean runs what a proof file says while it checks it,
and a file can say a program (`#eval`, `initialize`, a macro or an elaborator of its own) that writes
into `build/`, where what it writes feeds the key of a later check (a stamp, a key): a check fed by
what it checks. So the file is held, before Lean runs on it, to a list of what it may say
(`allowlist.py`, at each of `prove.sh`'s three compiles of a proof), and Lean runs on it with
nowhere to write but its own output:

- **The list, by Lean's own parser** (since 2026-12-18, QUEUE 81). `Parse.lean`, compiled with the
  audit, parses the file with Lean's own parser in the token table of Init and the prover's library,
  elaborating nothing but the scopes (`open`, `namespace`, `section`, `end`, which change what Lean
  parses next), and prints each command's syntax tree; `allowlist.py` holds every piece of it to the
  lists below. What is not on them is refused, wherever it stands: a parse error (after one Lean
  resumes at the next token, and may read a command there: `1.macro_rules`); a command, or a syntax
  kind anywhere, not listed (a quotation, `#eval` and every `#` command, `syntax`, `macro`,
  `macro_rules`, `notation`, `elab`, `run_cmd`, `initialize`, `instance`, `axiom`, `example`, the
  modifiers `meta`, `unsafe`, `partial`, `private`, `noncomputable`, `scoped`; the terms and tactics
  `run_tac`, `by_elab`, `include_str`, `idbg`, `sorry`, `admit`, `native_decide`; a string); an
  attribute, a `set_option` or a tactic's configuration not listed (`decide +native`); an import
  that is neither the prover's library nor a module of the class itself or of a class proved before it
  in the same run of `prove.sh` (`gen/M.lean`, `proofs/M.lean`, M one of what `prove.sh` makes of such a
  class, `allowlist.py --of`; since 2026-12-18, the Fable review of 2cf947c, finding 5: a proof imported
  `HelperProof`, whose olean an earlier run had made of another text of the class it proved a lemma of,
  and so PROVED a class false of its C++; never Lean's own, which would bring Lean's elaborators in reach
  of the proof's code); and a name
  that hands the kernel's check to compiled code or assumes it (`Lean.ofReduceBool`: the kernel runs
  the compiled program as it checks). The kinds listed are Lean's own syntax for proofs, made from every
  proof of the prover's own and of its consumers at their pins: each is elaborated by Lean's builtin
  elaborators, none of which runs a program of the proof's own or reads the world, and so no syntax,
  macro, elaborator, attribute or initializer of the proof's own is ever made, and nothing it says
  is run as a program but by Lean's standard tactics, trusted as part of Lean. A `sorry` of
  `Unit = IO.RealWorld` and a `native_decide` together are a program that runs IO while Lean checks
  the file (the fresh review of QUEUE items 89 to 95, 2026-12-18): both refused, before the audit
  would refuse them. What a tactic runs of the proof's own definitions is code that is not `unsafe`
  and assumes nothing, and so cannot reach the file system: `IO.RealWorld` has no value it could make
  (Lean's design: not shown here). A draft's `sorry`, marked LEFT, is told as LEFT before the list
  reads the file. The environment it is parsed in is Init's and the library's (whose one syntax is
  Cxx.lean's `cxx_agree`): a K4, that a proof's other imports declare no syntax, which holds since they
  are generated, or proofs held to this list. Until 2026-12-18 the list was a model of Lean's lexer
  over the text (QUEUE 78, 94), which over-refused (`x--c`, `(x).macro_rules`, both read by Lean as
  a comment and a projection) and held a word of every command Lean has; it is gone.

| Command (its syntax kind) | Accepted as |
| --- | --- |
| `Lean.Parser.Module.header` | the imports (below), and nothing else: no `prelude`, no `module` |
| `Lean.Parser.Command.moduleDoc` | a comment, `/-! ... -/` |
| `Lean.Parser.Command.namespace` | a scope |
| `Lean.Parser.Command.section` | a scope |
| `Lean.Parser.Command.end` | a scope's end |
| `Lean.Parser.Command.open` | names of a namespace, unqualified (`open N` alone: no `hiding`, `renaming`, `scoped`) |
| `Lean.Parser.Command.variable` | binders the declarations that follow may take |
| `Lean.Parser.Command.include` | a variable every theorem that follows takes |
| `Lean.Parser.Command.set_option` | an option of OPTIONS |
| `Lean.Parser.Command.attribute` | an attribute of ATTRIBUTES given or taken away |
| `Lean.Parser.Command.in` | a command of these under `set_option ... in` or `open ... in` |
| `Lean.Parser.Command.declaration` | a `theorem`, `def` or `abbrev` (by KINDS: no other declaration, and no modifier but a doc comment and attributes) |
| `Lean.Parser.commandSeal__` | `seal`: a definition made irreducible; runs nothing |
| `Lean.Parser.commandUnseal__` | `unseal`: a definition made reducible again; runs nothing |
| `Lean.Parser.Command.eoi` | the file's end |

| Syntax kinds, anywhere in the file | |
| --- | --- |
| commands and their parts | `Lean.Parser.Module.header`, `Lean.Parser.Module.import`, `Lean.Parser.Command.moduleDoc`, `Lean.Parser.Command.docComment`, `Lean.Parser.Command.commentBody`, `Lean.Parser.Command.namespace`, `Lean.Parser.Command.section`, `Lean.Parser.Command.sectionHeader`, `Lean.Parser.Command.end`, `Lean.Parser.Command.open`, `Lean.Parser.Command.openSimple`, `Lean.Parser.Command.variable`, `Lean.Parser.Command.include`, `Lean.Parser.Command.set_option`, `Lean.Parser.Command.attribute`, `Lean.Parser.Command.eraseAttr`, `Lean.Parser.Command.in`, `Lean.Parser.commandSeal__`, `Lean.Parser.commandUnseal__`, `Lean.Parser.Command.eoi`, `Lean.Parser.Command.declaration`, `Lean.Parser.Command.declModifiers`, `Lean.Parser.Command.theorem`, `Lean.Parser.Command.definition`, `Lean.Parser.Command.abbrev`, `Lean.Parser.Command.declId`, `Lean.Parser.Command.declSig`, `Lean.Parser.Command.optDeclSig`, `Lean.Parser.Command.declValSimple`, `Lean.Parser.Command.declValEqns`, `Lean.Parser.Command.whereStructInst`, `Lean.Parser.Termination.suffix` |
| attributes (each name held to ATTRIBUTES) | `Lean.Parser.Term.attributes`, `Lean.Parser.Term.attrInstance`, `Lean.Parser.Term.attrKind`, `Lean.Parser.Attr.simple`, `Lean.Parser.Attr.simp` |
| terms | `Lean.Parser.Term.app`, `Lean.Parser.Term.paren`, `Lean.Parser.Term.hygienicLParen`, `Lean.Parser.Term.tuple`, `Lean.Parser.Term.typeAscription`, `Lean.Parser.Term.anonymousCtor`, `Lean.Parser.Term.proj`, `Lean.Parser.Term.dotIdent`, `Lean.Parser.Term.explicit`, `Lean.Parser.Term.namedArgument`, `Lean.Parser.Term.hole`, `Lean.Parser.Term.syntheticHole`, `Lean.Parser.Term.cdot`, `Lean.cdot`, `Lean.cdotTk`, `Lean.Parser.Term.type`, `Lean.Parser.Term.prop`, `Lean.Parser.Term.arrow`, `Lean.Parser.Term.forall`, `Lean.Parser.Term.fun`, `Lean.Parser.Term.basicFun`, `Lean.Parser.Term.typeSpec`, `Lean.Parser.Term.explicitBinder`, `Lean.Parser.Term.implicitBinder`, `Lean.Parser.Term.instBinder`, `Lean.binderIdent`, `Lean.explicitBinders`, `Lean.bracketedExplicitBinders`, `Lean.unbracketedExplicitBinders`, `Lean.Parser.Term.let`, `Lean.Parser.Term.letConfig`, `Lean.Parser.Term.letDecl`, `Lean.Parser.Term.letId`, `Lean.Parser.Term.letIdDecl`, `Lean.Parser.Term.show`, `Lean.Parser.Term.fromTerm`, `Lean.Parser.Term.byTactic`, `Lean.Parser.Term.byTactic'`, `Lean.Parser.Term.subst`, `Lean.Parser.Term.match`, `Lean.Parser.Term.matchAlt`, `Lean.Parser.Term.matchAlts`, `Lean.Parser.Term.matchAltsWhereDecls`, `Lean.Parser.Term.matchDiscr`, `termIfThenElse`, `Lean.Parser.Term.structInst`, `Lean.Parser.Term.structInstField`, `Lean.Parser.Term.structInstFieldDef`, `Lean.Parser.Term.structInstFields`, `Lean.Parser.Term.structInstLVal`, `Lean.Parser.Term.optEllipsis`, `Lean.Parser.Term.do`, `Lean.Parser.Term.doSeqIndent`, `Lean.Parser.Term.doSeqItem`, `Lean.Parser.Term.doExpr`, `Lean.Parser.Term.doIdDecl`, `Lean.Parser.Term.doLetArrow` |
| notations of Init's (operators, brackets, quantifiers) | `«term_=_»`, `«term_≠_»`, `«term_<_»`, `«term_>_»`, `«term_≤_»`, `«term_≥_»`, `«term_∧_»`, `«term_∨_»`, `«term¬_»`, `«term_↔_»`, `«term_∈_»`, `«term_+_»`, `«term_-_»`, `«term-_»`, `«term_*_»`, `«term_/_»`, `«term_%_»`, `«term_^_»`, `«term_&&&_»`, `«term_|||_»`, `«term_^^^_»`, `«term~~~_»`, `«term_<<<_»`, `«term_>>>_»`, `«term_++_»`, `«term_::_»`, `«term_×_»`, `«term_||_»`, `«term_>>=_»`, `term!_`, `«term[_]»`, `«term{_}»`, `«term‹_›»`, `«term__[_]»`, `«term__[_]'_»`, `«term__[_]_?»`, `BitVec.«term__#__»`, `Lean.«term∀__,_»`, `«term∃_,_»`, `Lean.«binderPred∈_»` |
| tactics | `Lean.Parser.Tactic.tacticSeq`, `Lean.Parser.Tactic.tacticSeq1Indented`, `Lean.Parser.Tactic.paren`, `Lean.Parser.Tactic.«tactic_<;>_»`, `Lean.Parser.Tactic.«tacticNext_=>_»`, `Lean.Parser.Tactic.allGoals`, `Lean.Parser.Tactic.first`, `Lean.Parser.Tactic.tacticTry_`, `Lean.Parser.Tactic.tacticRepeat_`, `Lean.Parser.Tactic.repeat'`, `Lean.Parser.Tactic.tacticIterate____`, `Lean.Parser.Tactic.skip`, `Lean.Parser.Tactic.done`, `Lean.Parser.Tactic.traceState`, `Lean.Parser.Tactic.intro`, `Lean.Parser.Tactic.intros`, `Lean.Parser.Tactic.rintro`, `Lean.Parser.Tactic.rintroPat.one`, `Lean.Parser.Tactic.renameI`, `Lean.Parser.Tactic.revert`, `Lean.Parser.Tactic.clear`, `Lean.Parser.Tactic.generalize`, `Lean.Parser.Tactic.generalizeArg`, `Lean.Parser.Tactic.exact`, `Lean.Parser.Tactic.apply`, `Lean.Parser.Tactic.refine`, `Lean.Parser.Tactic.assumption`, `Lean.Parser.Tactic.tacticRfl`, `Lean.Parser.Tactic.tacticTrivial`, `Lean.Parser.Tactic.constructor`, `Lean.Parser.Tactic.left`, `Lean.Parser.Tactic.right`, `Lean.Parser.Tactic.tacticExfalso`, `Lean.Parser.Tactic.congr`, `Lean.Elab.Tactic.Ext.ext`, `Lean.Parser.Tactic.change`, `Lean.Parser.Tactic.show`, `Lean.Parser.Tactic.tacticHave__`, `Lean.Parser.Tactic.tacticLet__`, `Lean.Parser.Tactic.replace`, `Lean.Parser.Tactic.cases`, `Lean.Parser.Tactic.induction`, `Lean.Parser.Tactic.elimTarget`, `Lean.Parser.Tactic.inductionAlt`, `Lean.Parser.Tactic.inductionAltLHS`, `Lean.Parser.Tactic.inductionAlts`, `Lean.Parser.Tactic.match`, `Lean.Parser.Tactic.injection`, `«tacticBy_cases_:_»`, `Lean.Parser.Tactic.split`, `Lean.Parser.Tactic.obtain`, `Lean.Parser.Tactic.rcases`, `Lean.Parser.Tactic.rcasesPat.clear`, `Lean.Parser.Tactic.rcasesPat.ignore`, `Lean.Parser.Tactic.rcasesPat.one`, `Lean.Parser.Tactic.rcasesPat.tuple`, `Lean.Parser.Tactic.rcasesPatLo`, `Lean.Parser.Tactic.rcasesPatMed`, `Lean.Parser.Tactic.subst`, `Lean.Parser.Tactic.substVars`, `Lean.Parser.Tactic.unfold`, `Lean.Parser.Tactic.rwSeq`, `Lean.Parser.Tactic.rwRule`, `Lean.Parser.Tactic.rwRuleSeq`, `Lean.Parser.Tactic.rwaAt`, `Lean.Parser.Tactic.simp`, `Lean.Parser.Tactic.simpAll`, `Lean.Parser.Tactic.dsimp`, `Lean.Parser.Tactic.simpa`, `Lean.Parser.Tactic.simpaArgsRest`, `Lean.Parser.Tactic.simpArgs`, `Lean.Parser.Tactic.simpLemma`, `Lean.Parser.Tactic.simpPre`, `Lean.Parser.Tactic.discharger`, `token.disch`, `Lean.Parser.Tactic.location`, `Lean.Parser.Tactic.locationHyp`, `Lean.Parser.Tactic.locationType`, `Lean.Parser.Tactic.locationWildcard`, `token.«⊢»`, `token.«→»`, `Lean.Parser.Tactic.omega`, `Lean.Parser.Tactic.tacticBv_omega`, `Lean.Parser.Tactic.decide`, `Lean.Parser.Tactic.grind`, `Lean.Parser.Tactic.grindParam`, `Lean.Parser.Tactic.grindLemma`, `Lean.Parser.Attr.grindFwd`, `Lean.Parser.Attr.grindMod`, `Lean.Parser.Tactic.optConfig`, `Lean.Parser.Tactic.configItem`, `Lean.Parser.Tactic.valConfigItem` |
| what the parser makes of any of these (lists, groups, numbers, a name's part, an ambiguity elaboration settles) | `null`, `group`, `choice`, `num`, `fieldIdx`, `hygieneInfo`, `patternIgnore` |

| Of a piece | Only |
| --- | --- |
| an attribute's name | `irreducible`, `reducible`, `simp` |
| a `set_option`'s name (its value a number, `true` or `false`) | `linter.unusedSimpArgs`, `linter.unusedVariables`, `maxHeartbeats`, `maxRecDepth` |
| a tactic's configuration | `(config := { contextual := true })`, or `false` |
| an import | the prover's library (ProocCore, Prooc, Network, NetworkFacts, Frames, Cxx), or a module another check made (gen/M.lean, proofs/M.lean); under `--of` (prove.sh), one of the classes named alone: the class and those proved before it in the run |
| a name: any, but none whose last part is one of these | `ofReduceBool`, `ofReduceNat`, `reduceBool`, `reduceNat`, `sorryAx`, `trustCompiler` |

- **Nowhere to write, no one to ask.** Every Lean run `prove.sh` makes after the library's (on a
  proof, or on a file that may import one, where a macro a compiled proof held would act), the
  audit, leanchecker, a `Diff` program, `judge.sh`'s interpreted audit (`judge.sh --interpreted`, which the whole check runs: a pre-release's, not a merge's), `draft.py`'s tries and the
  `check.sh` it writes for an agent run sealed (`capped.sh --writes`, inside the run's 2 GB scope;
  every run of Lean on a file through one script, `lean.sh`, which first holds each file that is not
  the prover's own or under `gen/` to this list: since 2026-12-18, the Fable review of 2cf947c,
  finding 14, `check.sh` ran Lean on an agent's file unsealed and unlisted; `held_parses` holds every
  caller to it): namespaces of its own with no network
  and no other process to see or trace; `/run`, `/tmp`, `/var/tmp` and `/dev/shm`, where other
  programs' sockets are, empty (the review reached the user's systemd through its bus and had it
  write outside, 2026-12-17), but for the run's own directories; every file system read-only
  (`ro=recursive`) but a directory of its own; and no capability left to mount again, nor in a
  namespace the run makes inside, where the mounts are locked. The `.olean` is written there and
  moved into `build/` by `prove.sh`. So a route the list misses still writes nothing: not `build/`,
  nor the prover's cache (the compiled audit), nor Lean. Left, a K4: a socket elsewhere (under
  `$HOME`; none today). A scope cannot
  be given `ReadOnlyPaths=`: systemd does not start a scope's process. Under `LEAN_CAP=none` (a CI
  container, with neither a user systemd nor a user namespace) Lean runs neither capped nor sealed:
  there the list holds alone, with the comparison of what is owed before and after the proof, on a
  `build/` the run began empty.

Red cases (`test_prooc.py`, `allowlist_cases`, `capped_lean` and the Gauge cases marked QUEUE 78):
each refused form refused before Lean runs (a syntax, a macro that writes a stamp, `macro_rules`, an
elaborator, `elab_rules`, `run_cmd`, `#eval`, `#print`, `initialize`, `meta`, `unsafe` and
`partial` definitions, an attribute and a `set_option` not listed, an instance, `unsafe` as a term,
`run_tac`, `by_elab`, `include_str`, `idbg`, `import Lean`; since 2026-12-18, by Lean's own parser,
also `decide +native`, a config `native`, a `private` theorem, `example`, `open ... hiding`, scoped
notation, `#exit`, a `prelude` header), each way a word might hide from the reading (`<--`, `«a»`,
`//-`; to Lean's parser none is a way), and the prover's own proofs allowed, `(x).macro_rules` and
`x--c` among them; a proof that writes a
stamp into `build/` by a macro of its own refused, and with the list made to allow it, its write
failing; the seal writing its own directory and no other, and refusing to mount again.

**A view handed to another of the class's methods** (since 2026-11-29, `sample/view/digits.h`).
A method may call one of its own class's that takes a view, handing it a view as a pointer and its
length: one of its own as it is (`one( text, n )`, the name and its own length: the model hands on
the view itself), or n bytes of one from j (`one( text + 1, n - 1 )`: `Prooc.Bytes.sub`, owed
within, as to a constructor). A call that changes the object is a statement of its own, as ever:
what it answers is left in a field. Red cases: a part as long as the whole, or a view one longer
than it is, past its end, and the caller's proof fails.

**A value given back that is not read** (since 2026-11-28, `sample/made/opener.h`). A method may
give back a value of a class the prover does not read (`const Note open( ... )`), made in the method
as a local, `const Note ret( ... );`, and returned. It may be made of values of proved classes, of
numbers, and of `std::string( p, n )`, n bytes from one of the method's views or of the class's
arrays; anything else is refused. Its model gives back nothing, and what is owed of it is that those
bytes are there (`Prooc.Bytes.sub`, `Prooc.span`): what the class does with them is trusted, as a
thrown value's constructor is. The class is brought in to be compiled by `needs FILE NAME` in
`from/C`, as a name for a type is. A view handed to a constructor may also be n bytes of one of the
class's arrays (`Prooc.Bytes.ofArray`).

**A view whose length is a bounded number** (since 2026-11-28, `sample/made/inbox.h`). The
number after a pointer to const bytes may be a value of a proved class template of two bounds at an
unsigned 64-bit type (`bounded<0, 64, uint64_t>`), read by `number()`: what is owed of the method is
then owed for every view of from lo to hi bytes, so a copy of `n.number()` bytes into an array of
hi needs no test. Whoever makes the number owes that it is within the bounds, as of any bounded.

**Not yet** (of a constructor that tests and throws): a value of such a class handed to a method as a parameter, or made
by a class that is not proved with it, where the constructor takes a view.

**Bytes copied** (since 2026-11-27): `memcpy( FIELD [+ k], SOURCE [+ j], n )`, into one of the
class's arrays of bytes, from another or from a view (of unsigned or signed bytes): what is owed is
that both places are within, for every view and number handed it (`Prooc.copyIn`, `copyOwn`: `none`
where either is passed). Not within one array, whose two places may overlap. From a view, or with a
`buffer`, the library's `memcpy` is read only of a number of bytes written out above 0 (a literal or a
constant): of no bytes it is undefined where a pointer is null, as a view's of no bytes may be, and the
model says of no bytes copied that nothing is wrong. Any other number of them is copied by
`Strong::copy( FIELD [+ k], SOURCE [+ j], n )` (`trusted/copy.h`), read as that `memcpy`, which makes no
call when `n` is 0; the raw call is refused where it is read (`reader.memcpy`, by Clang's binding of the
callee, never by its word: since 2026-12-19, `sample/made/inbox.h`, `sample/held/holder.h`). From the
class's own array, a local number or another value's array, it is as it was. And `memset( FIELD [+
k], BYTE, n )` of part of an array of bytes, owed within it (`Prooc.fill`). An array of `char` is
bytes that are only copied: an element of one read or written as a number is refused
(`model/Stamp.hpp`).

**A destructor that wipes** (since 2026-12-15; docs/QUEUE.md item 60, G15). A destructor that does
something is read when each of its statements is `Strong::wipe( FIELD );` (`trusted/wipe.h`: every
byte of one of the class's own fields 0, by volatile stores), or a call of a method of the class of no
arguments each of whose statements is: anything else, a plain store or a `memset` among them, is
refused, since a store nothing reads after is dead to a compiler and in a destructor may be removed.
`Strong::wipe( F )` is read, wherever it stands, as `memset( F, 0, sizeof( F ) )` of an array of
unsigned numbers or `F = 0` of one. The destructor is the model's `C.destructor`, read after every
method (it may call any), and is owed only that it commits no memory error from any state the
invariant keeps (`destructor_safe`): the object ends, so nothing is owed of it after, and a wipe may
break the invariant (`sample/made/key.h`, whose invariant is that a number is odd). **What it leaves is
claimed** by `leaves_nothing( x )` (`model/forall.h`): read, what x's destructor leaves of it is what it
leaves of every value of x's class its invariant keeps (`∀ o, C.Inv o → C.destructor x = C.destructor o`),
so nothing of what x was is left, said without naming a field; run small, the stronger thing a
destructor of `Strong::wipe` alone keeps, that every byte it leaves of x is 0 (only run small checks
zero bytes: a field the invariant fixes and the destructor leaves passes the proof and fails the run). A class whose destructor
does nothing cannot be asked it. That the stores are made, and not elided, is `wipe.h`'s, read by a
person; that memory freed is not read by others is the program's. Sample `claims/Key.claims.cpp`,
proved by the draft; seen red (`test_prooc.py`): a wipe leaving one field out, false run small; a wipe
by plain stores, and a destructor wiping by `memset`, refused; before it, any such destructor refused.

**Counted** (since 2026-11-29): `std::count( FIELD [+ lo], FIELD + hi, VALUE )`, of one of the
class's arrays of unsigned numbers (not bytes only copied), from lo up to hi, which are literals
or unsigned; VALUE a literal the element's type holds, or of that type. It is `Prooc.count`,
`none` unless the range is within the array, and kernel-proved facts of it (`counted_split`,
`counted_set_in`, `counted_set_out`, ...) are in `Prooc.lean`. In the invariant, a comparison that
counts, reached through `&&` and `||` alone, is written as a number, with the range's condition
beside it, which says the same there and is easier to prove (`sample/made/seats.h`: the
invariant counts the seats taken, and `full`'s abort is proved never reached from it). Refused:
in a constructor, across two arrays, and a range whose end is negative or signed.

**A collection kept in order** (since 2026-12-02, on main 2026-12-07; `sample/made/line.h`). An
invariant may be more than one condition: any number of `if ( !( c ) ) return false;`, then a last
`return c;`. Among them, after a guard `count <= N` with N an array field's length, a loop over
neighbours, written exactly `for ( T i = 1; i < count; i++ ) if ( !( a[i - 1] < a[i] ) ) return
false;` (or `<=`), of an array of unsigned numbers counted by an unsigned field. It is `Prooc.Sorted`
in the model, which also gives the array's **view**, what it holds as a list (`view_a`, its length
and its elements), and **the bridge**, proved once in `ProocCore.lean` for any transitive order: the
loop holds iff the view is `Pairwise`. So a proof says what a method does to the collection by what
it does to the list. Any other loop in an invariant is refused. `Line` is 64 tickets in order; its
laws (`proofs/LineProof.lean`, `Laws`) are said of its view.

**A buffer of the program's own type** (since 2026-11-27): `from/C` says `buffer FILE TYPE DATA
LEN` of a type of the program's that is bytes it owns, made of their number, `DATA()` where they
are and `LEN()` how many. The prover does not read that type (it holds a pointer and calls the
allocator); a person reads that it is so, and that is trusted. A field of it is then read as an
array of the bytes its constructor gives it in the initializer list, a literal or a constant, and
made zeros: what its bytes are before they are written is not read, and that is trusted too. Its
`LEN()` is that number, and its `DATA()` is a place `memcpy` may copy to or from
(`sample/held/holder.h`).

**Methods defined in a source file** (since 2026-11-27): `from/C` says `defined FILE`, and the
definitions there of the class's methods and constructor (of those read, under `only`) are read
as they stand, written after the class in its namespaces (`sample/split/meter.h`, `meter.cc`).

**A class read for some of its methods only** (since 2026-11-27): `from/C` says `only M1 M2`, of
a class that says no invariant. What is owed of a method then holds from any state, so the rest of
the class is passed over: its constructors (one is still looked at for the lengths of its buffers),
its destructor, its other methods, and each field no method read names. A method read may not
call one passed over. If its constructor is not read, the class cannot be made here as the C++
makes it, and `compared no REASON` in `from/C` says the model is not set beside the C++: what is
proved says so, and why (`sample/only/clerk.h`). Where `only` names the class itself, its
constructors are read too, as they would be of the class whole, and it is compared
(`sample/made/label.h`: `only Label data number`).

**A number's bytes** (since 2026-11-27, `sample/made/label.h`). `memcpy( FIELD + k, &x, n )` copies
the bytes of a local number or a parameter `x` into one of the class's arrays, and `memcpy( &x,
SOURCE + j, n )` makes `x` of the bytes copied in; each owed within both, as any copy is. A number's
bytes are as the machine keeps them, the lowest first (`Prooc.bytesOf`): that every machine it runs
on is little-endian is a falsehood chosen knowingly, and the comparison, run on one, would see a
machine that is not. A local declared with no value (`uint64_t v;`) is read only where the next
statement copies in every one of its bytes. The system's byte swaps (`__bswap_16/32/64`, which
glibc's `htobe64`, `be64toh` and the like are, and the compiler's `__builtin_bswap`) are
`Prooc.bswap`; `htole64` and the like are the number as it is. A constructor may declare such
locals. **Not yet:** a number's bytes copied in a loop or in a branch the model writes apart.

**A function outside the program, called by its contract** (since 2026-11-27). `from/C` names it
and says what it may do: `outside NAME file FILE` (where it is declared), `outside NAME reads|writes
PARAM COUNT` (how many bytes of a pointer argument it reads or writes: a literal, a parameter, or
PARAM-LIT), and `outside NAME gives LO HI` (every value from LO to HI that the answer's type holds:
the world's word read as that type reads it, signed or unsigned, `Prooc.pick`; until 2026-12-18 it was
read signed, so no world gave an unsigned answer at or above 2^63, the Fable review of 2026-12-18,
finding 4, QUEUE item 92). It is not read. Its file, where it is declared, is held as every file of the
program read is (*What a file read may be written with*). A pointer handed to it is one of the
class's arrays of bytes or a view, or null if its contract says nothing of it; the call's model is
`none` where what it is handed does not keep the contract, and what it writes and gives back is a
world's, which the method's model is handed (`world`): so what is owed is owed for every answer
the function could give and keep its contract. **Trusted:** that it keeps it. The comparison
compiles a stand-in that keeps the contract and answers by the same world (`Prooc.seeded`).
Each call in a method is answered by a world of its own (since 2026-12-08): the j-th, from 0, by
`Prooc.nth world j`, which reads from j·2^62 on, past any word another call reads; so what is owed
is owed for every answer of each, whatever the others answer, and an invariant that would hold only
if two calls answered alike fails its proof. The comparison's stand-ins count their calls in the
method driven and answer by the same worlds. A window may be handed to a function as to a method
(`reads|writes PARAM size`), and the function's stand-in writes through it (`sample/outside/twice.h`).
**Not yet:** a call in a loop (each round would need a world of its own); a
pointer it is handed that is not bytes, but for one its contract says it keeps (`outside NAME keeps
PARAM`): the function's own state, held by a pointer field of a class read for some methods only, and
handed to nothing else; it is not modelled, and that it is the function's alone is trusted
(`sample/outside/gather.h`, `sample/only/clerk.h`).

**A method outside, of what a field holds, handed windows** (since 2026-12-07). `outside NAME of
FIELD` says NAME is a method of the object that field holds, not a function: its state is the
method's own and is not modelled, as what a function keeps is (the class is read for some methods
only, `only`, and the field's class is declared by `needs` or `includes`, not read). A parameter of
it that is a window (`subarray`, of bytes that may be written or not, `aligned`, or `fixed`) is handed a window
made where it is handed, of one of the class's arrays of bytes (`Strong::subarray<T>( p, n )`, `Strong::aligned<A, T>( p, n )`,
`Strong::fixed<N>( p )`), and its contract says `reads|writes PARAM size`: the window's own length is
owed within the array. `outside NAME throws` says it may end by a throw, which the method passes
on; one that does not say `noexcept` is refused unless its contract says so. Such a class is not
compared with the C++ (no stand-in for the method can be made), and says why (`compared no`).
`sample/outside/courier.h`.

**Signed numbers** (since 2026-11-27): a local may be an `int`, made from an unsigned number as
C++20 says (its value modulo 2^32), and compared as signed; `+` and `-` of two `int`s as written
(a literal, or a name of that type, not a narrower or unsigned number promoted) are undefined where
they overflow, and so owed never to: their model is `none` there, as a read outside an array is
(`model/Frame.hpp`). **Not yet:** a signed field, parameter or result; `*`, `/` and shifts of
signed numbers; signed types other than `int`.

**`bool`** is a byte that is 0 or 1. Every way the subset makes one gives one of the two: a
`memset` of an array of bool is refused unless its byte is 0 or 1, and an array of bool is no place of
bytes (no `memcpy`, part `memset`, window or function outside writes, or reads, its bytes), since a
byte loaded as a bool that is neither is undefined in C++ (until 2026-12-18, QUEUE 93, `memset( on, 2,
sizeof( on ) )` was read as four bytes of 2).

**A branch of more than one statement** becomes a function of its own. This is not for the reader's
sake: Lean could not simplify a parser's round as one function (it ran out of time), and could, in
seconds, as five. Each piece gets a lemma, and the pieces are joined.

**What a method expects of its caller** is said by C++26's `pre( condition )`, after its
parameters: a condition on the arguments, and on the fields (not in a constructor, where they have
no values yet). It is never tested when the program runs. The method is owed given it, and its
model is `none` where it is not so: so a caller, whose model calls that model, is proved safe only
if it keeps it. A precondition broken is thus one more thing that cannot happen, like a read
outside an array, and the blame falls on the caller's proof (`sample/stats/grade.h`). A method that
anything outside the proved classes calls is still trusted to be called rightly: what is owed of
it says so, by the `_pre` it is given. A value of another class may be made inside a method, as a
local, `U name( arguments );`, outside any loop, and handed to a method of this class. It may be
changed by its own public methods, as statements, handed numbers (`bounds.add( a );`), in the
body's own statements, not in a loop or in a branch of more than one statement (which becomes a
function of its own): the local becomes what each call leaves it,
and what each method expects of its caller is owed there (`sample/local/bounds.h`, since
2026-12-04: a function that makes a `Bounds`, gives it two numbers, and asks for the greatest).

The library that reads the C++ does not know `pre`. So the generator reads the text with `pre(...)`
as nothing, finds each condition by its words, and writes it again as the first statement of its
method's body (`gen/C.read.hpp`, kept, and hashed in the bundle); nothing else is changed. The
comparison compiles that text too, with the condition tested, so the script may call anything:
where a condition is false, both sides say `pre` and neither calls.

**A class template, proved once.** `template <typename T, T A, T B> class C` is read as it is
written, not as it is used: its model takes the type and the values, and every statement owed
begins "for every type T whose values compare, and every A and B". Of a T nothing may be done but
to keep it, hand it back, and compare two by `<=`: so the proof cannot rest on what `<=` is, and
holds of an unsigned or a signed integer, a `double` and a `float` alike. `bounded<a, b, type>`
(`trusted/bounded.h`) is the one this was made for: a number from a to b, both included,
whose constructor expects that of its caller. The model is compared with the C++ at four types
(`uint64_t`, `int64_t`, `double`, `float`), a value crossing as its bits, so that the infinities and
what is not a number are tried. A `static_assert` in a class is the compiler's, and is passed over.
A specialization of the template, or of one of its members for one instance (`template <> bool
C<uint32_t, 0, 100>::least() const ...`), wherever the class's file or a claims file can see it, is
refused: C++ runs it for that instance, and the proof is of the template's text (since 2026-12-18, the
Fable review of 2c30391, finding 2). **Trusted:** that no file the prover does not read declares one
before an instance is used (a header the program includes before the user's: the fresh review of QUEUE
97 to 102, F2; QUEUE item 103). In a claim of every instance two T compare by `<=` alone, so
`<`, `>`, `>=`, `==` and `!=` of two T are refused: Lean's `=` is not C++'s `==` at a floating T's NaN (finding 5),
nor `≥` a T's own `>=` (F8). **Trusted:** that a T's copy and `<=` run no code that throws or ends
(a T whose copy throws makes the constructor throw: F8's note): of the integer and floating types, so.

A class may take and make a value of such a template at an unsigned type and whole-number bounds
(`sample/strong/tank.h`): it is given the template's invariant at those bounds, and owes the
constructor's precondition where it makes one. What it may know of the value is the template's laws, at its
instance: a claim of every instance (`CLAIM_OF_EVERY`, `claims/bounded_of.claims.cpp`) is a law at
every instance, so `sample/strong/latest.h`, at `bounded<0, 2^62 - 1, uint64_t>`, rests on the range
claimed of every instance, and Tank, at its own, on the same claim (the range claimed of Tank's
instance alone was taken out, the owner, 2026-12-14). The names such a class is written with (a
`typedef`, a `using`, a `static const` number beside the classes) are read from their own files:
`from/C` says `needs FILE NAME` for each.

**Code that is not proved** cannot be shown to keep a precondition, so it may not call anything
that says one: a `pre` is only in `imp`, where callers are proved (REQUIREMENTS_v5 SHAPE-4). It
comes in by what expects nothing, and what it needs tested is tested by the type it hands over.
A type whose constructor expects something says a second way to make one, `static C checked( ... )
THROWS( E )`: its body tests, each `if ( condition ) { throw E(); }`, then makes one by the
constructor from what it was given, `return C( ... );` (`trusted/bounded.h`, `bounded_of::checked`;
the owner, 2026-12-04, of two ways to make one: "B. I would call the factory ::checked"). It is read
as one more constructor, which may throw: what is owed of it is owed for everything it is given, so
its tests are proved to be at least what the constructor expects. `sample/weak/outside.h` fills a
`Tank` with `Level::checked( n )`, and catches `out_of_bounds`. An exception is a class on
`std::exception` that allocates nothing, and says only what it is. `STRONG_CHECK`, which ended the
process, is refused (read under `STRONG_ABI=v4` only).

**The ABI says what it throws, and takes no raw pointer** (since 2026-12-05; REQUIREMENTS_v5
SHAPE-4). A public method, constructor or function that says no `pre`, outside a namespace `imp`,
is the ABI: code that is not proved may call it. The reader refuses one whose declaration says
neither `noexcept` nor `THROWS( E, ... )`, and one that takes or gives a raw pointer: a pointer's
type says nothing of how many bytes are there, and a window's does (`trusted/subarray.h`;
`sample/view/envelope.h`, `Checksum` in `sample/wire/frame.h`). A class another uses is asked this
where it is proved itself. A class read where it stands, in a program whose text is not shaped
here, says so in `from/C` (or `declares/C`), `stands WHY`: its ABI is that program's as written, so
each raw pointer in it is said, and not refused, and what is proved says it stands, and why (the
owner, 2026-12-05: the samples shaped as such code is, `Mark`, `Keeper`, `Label`, `Opener`, `Inbox`,
`Holder`, `Digits`, `frame_begins`, `Stamp`, are marked; the rest take a window). Nothing of this
is asked under `STRONG_ABI=v4`.

**What crosses the ABI: a value, or a borrow** (the borrow since 2026-12-13, `sample/borrow/`;
`docs/STRONG_DOMAINS.md`, *A domain's interface*). A parameter may be lent for the call: `const T&` of a number or of a value of
a proved class (read as the value), `T&` of a number, and a window that may be written
(`Strong::subarray<unsigned char*>`, by value or `const&`). A `T&` and a written window are a value
in and a new value out: the model gives each back after the result (`R × P1 × P2`), and the
comparison prints, after each call, what the C++ left in each beside what the model gives (a window's
bytes in hex). A written window is written by `set( i, byte )`, `put( i, window )` (a memmove;
owed: within it) and `swap( i, j )` (since 2026-12-13, `Prooc.Bytes.swap`; owed: both within it;
its law, `Prooc.Bytes.swap_perm`: a swap is a permutation), never by `data()`. **A post**
(REQUIREMENTS_v10, since 2026-12-13): `post( permutation( w ) )`, beside `pre`, w a window lent for
writing, says that what the call gives back of w is the bytes it was lent, each as many times, in
some order (`Prooc.Bytes.Perm`); it is owed of every call that gives a result (`NAME_post_w`), and
proved, never run (`trusted/subarray.h` declares `permutation`, and defines it nowhere). Any other
post, a post on a constructor, or on a method that may throw or end, is refused (not yet). Each is used by its own name only; refused, saying why: a
reference that is not a parameter (a field, a local, what is given back), a lambda, a `const_cast`,
the address of a lent name, a cast of one to a pointer or a reference, `&&`, a window by `T&`, a
window put into itself, a constructor lent something for writing. The lint's one-name rule holds
that no two names at a call are one thing, a written window counted as written. A call of one of the class's own methods (or of itself) that is lent
something for writing, as a statement of its own, is written back (since 2026-12-13): the caller
hands each such parameter a name of its own (a parameter or a local; a window whole), no name twice,
and takes back what the call leaves in each. A part of a window it is lent for writing, `w.sub( j, n )`,
may be lent on for writing (since 2026-12-13): the call can touch that part alone, by the borrow's
rule, and its bytes are put back into `w` at j when it returns (`Prooc.Bytes.put`, j taken before the
call). While a part of `w` is lent, the call is handed nothing else of `w`: not `w`, and not another
part (not yet: that two parts do not overlap is not proved). A window lent for writing, or a part of it, kept in a local is refused. Not
yet, each refused saying so: a call lent something for writing
inside an expression or of another class's method (a `T&` of a value of another class is read since 2026-12-30:
*The unit is the domain*, below). A claim may lend a function of the set an object it made
(`const T&`). The samples: `append`, `decimal_digits`, `append_number` (bytes and a number written
into a lent window at a lent place; `append_number`'s proof carries the window through its loop),
`pour` (two jars lent for reading, and a claim of them), and `Piece` (a write through a window: a
proved offset and length, queue item 45's (j)).

`ingress.py CLASS...` is the rule: every line under `SUBJECT` that is not one of the proved
classes is code that is not proved, and the program is refused if such a line makes a value whose
constructor says `pre`, or calls a method that does. It is part of proving, as a type error is part
of compiling. It reads words, not meanings (it says how in its head): it can refuse a call that is
another class's method of the same name, and cannot see a value made through a name it was not told.

**What is left to make strong is said.** Each run of `ingress.py` lists every line of code that is
not proved which names what is proved: "the point is to make it strong, and weak code is evident."
(the client, 2026-11-18) Each is a place still to be made strong. Under REQUIREMENTS_v4 these were
the `_checked` names, and no other name was let through; v5 has no `_checked` (`STRONG_ABI=v4` reads
a program written by v4's rule, as a consumer may be until it moves).

**Where what is proved stands.** With `STRONG=dir`, `ingress.py` also holds that what is proved is
under that directory and in the namespace of its name (`strong/`, `Strong`), and that nothing else
with a body is, but an exception that only says what it is: so where a line stands says whether it
is proved. `sample/strong/` is such a directory; `sample/weak/outside.h` is code that is not proved.

**What a proof takes as given of the program around it is looked for.** A class is proved alone,
one method at a time. That is all that is owed only if the rest of the program lets it be, and no
proof of the class can say so. `lint.py` (with `SUBJECT`, `STRONG`, and `INCLUDE` for where else
the program's `#include`s are) reads every file as Clang does, and refuses the program unless:
- **one name:** at a call of anything of the program's own, proved or not, what the call may write
  by reference or by pointer (or the object of a method that is not const) is not one thing with
  another argument or the object, or a part of it: non-const aliases are unique, and arguments
  that are only read may be one thing. At a call of what is proved, an argument that is not a name,
  beside anything the call may write, is refused: the caller hands a name, a copy where it may be
  the same (at a call of the system's such a pair is said, not refused);
- **one owner:** nothing that can be written is shared by every object and thread (a global, a
  static) under `STRONG`; elsewhere each is said, and a thread may be started only where there is
  none; a signal handler that is a function is said, each one;
- **own bytes:** outside `STRONG` a proved value's address is not taken, a pointer or reference to
  it is not cast, and it is not in a union: its fields are changed by its methods and nothing else;
- **a window:** a `subarray` is a local or a parameter, what a named one was made from is not
  changed while it is in scope, and outside `STRONG` nothing of one is called;
- **a pointer out:** a window's pointer (`data()`) is taken only in the files the program names
  (`WINDOW_POINTERS`), where a window is handed to what cannot take one (a C library); each place
  is said, and it is refused anywhere else, proved or not;
- **an aligned window:** an `aligned` window (said by its type to begin at a multiple of A, as SIMD
  code needs) is made only in the files the program names (`ALIGNED_MAKERS`), where its memory is
  allocated so; each place is said, and it is refused anywhere else, proved or not.
  `RULES="a domain,a pointer out,an aligned window"` (either of the last two may be left out) holds
  code that is not proved to those rules and its domains alone;
- **nothing leaves:** no public method of a class under `STRONG` gives back a pointer, a
  reference, a view or an iterator to its own object's state (of any other class it is said);
- **a context:** what a function recalls (`retain.hpp`) it needs retained, and so does whatever
  calls it, up to one that retains it first; `main` may not need one, and a function nothing of
  the program calls that does is said. A retain is a local, what is recalled is not kept or
  pointed elsewhere, and nothing under `STRONG` retains or recalls.

"the lint step is part of a full compile: c++ compile, lint, prove. ... in the end proofs should
only need to work out the correctness of a domain." (the client, 2026-11-19) So the order is the
compiler, then the generator's reading (`READ_ONLY=1 prove.sh`, which writes `gen/`), `ingress.py`
and `lint.py`, then the proofs. It reads what is written at the call: it does not see one thing
reached by two names, an argument that is not a name where nothing is written, bytes written over a
struct that has a proved value in it, or a reference into a container that then grows. A file it
cannot read whole is refused.

**A window.** A parameter of type `Strong::subarray<const unsigned char*>` is a byte view, read
by `at( i )` and `size()`: what is owed is that every index is below `size()`, as for a pointer
and its length. Its bytes are copied into one of the class's arrays by `copy( to, i, n )`, read as
memcpy from the view (owed: both within); and it is handed on by `sub( i, n )`, a window of its own,
or whole, to a method of the class's own or to a part's constructor, read as a view handed on
(owed: within it). A constructor may take one. A method may give one back, made of the class's
bytes or of a view, `const Strong::subarray<const unsigned char*> w( p, n ); return w;` (since 2026-12-08): owed that
its n bytes at p lie within the array (or the view). One that may be written (`subarray<unsigned char*>`) is
refused as what a method gives back (since 2026-12-18, the Fable review of 2cf947c, finding 8: what is given
back is not read, so the model left the class as it was, and its caller wrote the byte its invariant keeps
below 4); a window to write is lent to a method, not given back by one. What its caller does with one it
reads after is the caller's to keep: that the array is not
changed while it reads (`sample/outside/twice.h`). The samples `Checksum` and `Kept` (`sample/view/`)
are read so; and the program this was built for. A `Strong::fixed<N, of>` (the same `subarray.h`) is a window of N bytes by
its type: it is read only at an index written out below N, and any other index is refused, so its
reads cannot fail and nothing is owed of them; its `size()` is N. Whoever makes one keeps that the
N bytes are there (say, just after it has found the length to be N).

**A term** (since 2026-12-12, `sample/exchange/`: `Sender` and `Receiver`, the toy exchange's two
ends; REQ8/PRO-1). A `Strong::Term` (`trusted/term.h`) may be a field, a local, a parameter (by value
or `const&`) or a method's result, and is `Network.Term` in the model (`Network.lean`, which the
model then imports). A class whose file includes a `term.h` is read with the prover's own text of
it, written into the text read (`gen/C.subject.hpp`), whatever copy the file includes; a
`Strong::Term` of any other text is refused. A term is made, taken apart and told by term.h's
functions alone: `pub`, `key`, `pair`, `first`, `second`, `is_pub`, `number`, `seal`, `opens`,
`opened` (a seal's nonce a `pub`, its key the key or a `pub`, else `seal` gives `pub( 0 )` and
`opens` false: `Network.Ops.sealable`, since round 7), and (for a codec, which reads a user's value back from its bytes) `secret`
(`secret( 0 )` is `pub( 0 )`, never the key), `is_pair`, `is_secret` and `secret_number`, each read as `Network.Ops`'s of the same name (all total: nothing is owed of a call); and
it may be kept (`x = term;`, or `T x = term;`), handed to the class's own methods (and, by its name, to a part's: *A part's method handed a term*, above), and given back.
Anything else done to a term is refused, saying so: a term compared (`==`), its own `kind()`, `n()`,
`part()`, `make` or constructor, its address, and a function that is not term.h's handed one. A
field that is a term is assigned by each constructor, as any field. The comparison hands a method a
term as a word of the script (`p5`, `s0`, `P.a.b`, `S.k.n.p`; half the time the shape an end
sends: a number beside a term sealed under the key with it), made in the C++ by term.h's functions
(a secret other than the key by `Term::make`, as no end can), and both print a term given back the
same way. A constructor that takes a term is not yet read.

**A handle of the cipher** (since 2026-12-14, queue item 56, G4; the sample's two ends hold one). A
`Strong::Cipher` (`trusted/term.h`) is an opaque handle of a cipher library: the key is inside it, and
nothing of the class reaches it but `seal( n, body )` and `open( n, body )`, which seal or open a
term in place, with the count `n` as the nonce; `open` says whether it opened, and leaves the term as
it was if not. The cipher is perfect in the trusted part, as `Network.lean` says a seal is. It is
read as the key it holds (`cipher : Network.Term` in the model; `cipher = Strong::Cipher();` in the
constructor is `Network.Ops.key`), `h.seal( n, b );` as `b := seal key (pub n) b` and
`h.open( n, b )` as `b := opened_in key (pub n) b`, `Network.Ops.opened_in` being `opened` when it
opens and the term as it was when not; `bool ok = h.open( n, b );` also gives `opens key (pub n) b`.
Anything else is refused, saying so: a handle other than a field of the class (a local, a
parameter), one assigned other than by the constructor, any of its methods but `seal` and `open`,
a term lent to it that is not a local or parameter of the method's own, and `Strong::key()` in a
class that holds one, or that has a part that holds one (since 2026-12-15, and of a part since
2026-12-19: C++ does not stop it, as `key()` is public for the claims;
no claim rests on it, as the model reads `key()` as the key wherever it is called). Red case:
`sample/exchange/red/credulous.h`, a receiver that keeps what it lent its handle whether or not it
opened, proved false (`credulous_fails`). **Not yet:** the handle sealing or opening bytes in a lent
window (`Strong::subarray`): what it seals here is a term, lent in place by reference.

**Strong::Frames, held from 2026-12-15 until a review released it** (docs/reviews/2026-12-15-*-frames*.md,
six rounds; FINDINGS.md has each finding). Released by the fresh review of round 7
(docs/reviews/2026-12-15-fresh-review-frames-opaque.md): the bytes opaque to the trusted part, the frame
codec the adopter's to prove or assume (frames.h `Strong::Frames<C>`; the sample's
`sample/frames/framing.h`, `frames/Instance.lean`); the operation list proved sound of every merge of
users' values, so no end tells a value or whether two are equal (only a `pub` a nonce, only the key or a
`pub` a key); `Frames.Hides` a named K4 of each codec. Not checked by any tool: that an adopter's C++
codec is its Spec (prove.sh says PROVED of the ends' terms over any codec keeping the law).

**An end over Strong::Frames: the bytes around a cipher, proved once** (since 2026-12-15, the owner:
"yes, adopt it with the Codex review"; docs/QUEUE.md item 56, G4 as superseded). How a program puts
the terms of an exchange on the network as bytes, with its claims holding of the bytes, without a
line of its own that a person must read:

1. **Write the frame codec, and prove or assume it** (round 7: the bytes are opaque to the trusted
   part). A class `C` holding the key, with const `seal( n, p, out, len )` (the frame of the nonce n and
   the payload term p written into `out`, or false) and `open( in, scratch, n, p )` (`Strong::Opened::YES`
   with n and p, `NO`, or `FAILED`: the library failed, the step is refused): `trusted/frames.h` says
   the contract. Its meaning is a `Frames.Spec` (`frame`, `opn`) keeping `Frames.Laws` (a frame it
   wrote opens to what it sealed); that the C++ is that Spec is the adopter's to prove or assume, as any
   part of its program: the prover owes nothing of it. And two K4s are of it, stated by the adopter: the
   one K4 (the perfect cipher at its bytes), and `Frames.Hides` (its lengths tell nothing of a user's
   value). Only a codec may call `secret` and `secret_number` (term.h): an end, or a part of one, that
   does is refused. Sample: `sample/frames/framing.h`, an eight-byte head, a payload codec and a binding
   of a cipher, in layers (`frames/Instance.lean`, `Layers.laws`); its payload codec
   `sample/frames/fields.h`, two numbers then a fragment, proved a domain (`proofs/FieldsProof.lean`)
   and proved to be its `pe` and `pd` (`frames/FieldsPayloadProof.lean`, the sample's statement in
   `frames/FieldsPayloadOwed.lean`); over a stand-in cipher (`frames/Fields.lean`) and run
   (`frames/run.cpp`). It fails `Hides` (`fields_not_hides`).
2. **Write each end as an end of terms that never touches a frame.** A class with a constructor of
   no arguments and, for each of its two steps, a const method saying what the step gives back and
   one taking it (the wrapper asks, then commits: below): `Strong::Term receive_gives( uint64_t from,
   const Strong::Term& got ) const` and `void receive( uint64_t from, const Strong::Term& got )` (or
   both without `from`), `Strong::Term act_gives( const Strong::Term& given ) const` and
   `void act( const Strong::Term& given )`. The generator reads a step as the pair: what the const
   one gives back of the state before, and the state the other leaves. It is handed `got`,
   `pair( pub( n ), p )` when the bytes were a frame that opened under the key, its nonce n and
   payload p, or `pub( 0 )` when not; it gives back `pair( pub( n ), p )` to have p sealed under n
   and sent, or `pub( m )` to send nothing. It holds no key and no handle, and no byte window: a
   class that does is refused (`exchange.py --frames`, naming the rule: an end's bytes only through
   Strong::Frames). That no nonce seals two different terms is the end's to keep, and its claims to
   show (`w.sealed_once( Strong::key() )`). What its user gives it is a secret atom
   (`Term::make( Term::SECRET, k )`, k at least 1, as the model's `Network.given`); the wrapper's
   `act` refuses anything else. Sample: `sample/frames/sender.h` and `receiver.h`, the sender's
   payload in `Fields`' layout, run end to end through it (`frames/run.cpp`).
3. **Let the wrapper drive it.** The program holds a `Strong::Frames<C>` and hands each
   datagram to `take( end, from, in, out, len )`, each value its user gives to
   `act( end, given, out, len )`, and, when they give back true, sends the first `len` bytes of `out`
   (0: nothing). False is nothing to send, and a refusal: the step was not taken, the end is as it was.
   **Ask, seal, then commit:** the codec opens the frame, the end is asked what it gives back (const),
   the codec seals that into `out`, and only when each has said yes is the end's step taken. So nothing
   is undone, no copy of the end is made, and the codec is handed nonces only rising (a nonce not above
   every one handed before, or 2^64 - 1, is refused), so never one twice, even when it fails. **A codec
   that fails to seal ends the link** (since 2026-12-15): whether its library used the nonce is unknown,
   so every later `take` and `act` of that wrapper is refused and `ended()` says so; the program lets it
   go, and never lends that codec, its key, again (`frames/run.cpp`, seen red against frames.h before).
   **The codec is lent, not copied** (the same day; it holds the key, and no copy of secret data is
   made): `Strong::Frames<C> f( codec )` keeps a reference, a temporary codec is refused (deleted), and
   the program owns the codec, which outlives the wrapper and is lent to it alone (THE ONE K4). A
   call while another of the wrapper is under way (reentered) is refused. The wrapper keeps no copy of
   the plaintext: the codec seals into `out` and opens into it, wiped once opened. Nothing else of the
   wrapper is public. Lint with `FRAMED_ENDS=A:B` (the ends' classes; unset, the rule checks nothing):
   outside frames.h, naming a method of an end that is not const (a call, a member pointer,
   `operator=`), copying or moving an end, an unresolved `receive` or `act` in a template, and the
   wrapper driving an end not named are refused, naming the rule. Hold one wrapper and one pair of ends
   per key and session (the K4 says so; the lint does not see keys).
4. **Claim and prove as of any exchange.** `from/A_B` says `frames`; `claims/A_B.claims.cpp` is
   written as for any exchange (below), and is of the ends' terms over the wrapper
   (`Network.Frames.terms`; run small so, `-DPROOC_FRAMED`; a claim that calls an end's `receive`
   itself hands it the term as it is, not unframed). What is owed adds that every run of
   their bytes, over every frame codec that keeps the law, is a run of their terms
   (`Network.Frames.framed_reach`, proved once, for every such pair: drafted in one line). So each
   claim proved holds of the bytes, under the one K4 (What is trusted).

What it does not cover: the K4 itself (a real AEAD against a network that computes; how many
messages one key may seal); the codec being its Spec (the adopter's); lengths (`Frames.Hides`, the
adopter's K4) and timing; how the key got to the two ends and that it is theirs alone (the codec's); terms of other sessions (G6, assumed); and what else the program
sends: the claims are of what the ends send. The wrapper refuses a step it cannot finish (the codec
failing to open or to seal, an end giving back what is neither form, a nonce spent) by giving back false with the end as it was: a step not taken is no step, so
every run is still a run the model has. The payload, as a term, is the end's (handed to it, copied
with it, freed by term.h without a wipe): an end is of terms. Sample: `sample/frames/` (`FramedSender`,
`FramedReceiver`), its claims proved by Haiku agents from the draft, none by hand; red cases
`frames/check.sh` (a wrapper misframing, a byte end misframing, a sender that never moves its count
on, the rule's refusals).

**What is claimed of an exchange** (since 2026-12-12, `claims/Sender_Receiver.claims.cpp`;
REQ8/PRO-1 to REQ8/PRO-3). Two classes proved earlier in the run, each with a constructor of no
arguments and `Strong::Term receive( const Strong::Term& )` (or `receive( uint64_t from, const Strong::Term& )`, below) and `act( const Strong::Term& )`, are the
two ends of an exchange (`exchange.py` writes them as `Network.End`s, `gen/A_BExchange.lean`).
Neither end's `receive` or `act` (nor, in the forms below, `take`, `send`, `receive_gives`,
`act_gives`, nor a codec's `load` or `number`) may say `pre( ... )`: their callers are the network and
the end's user, who keep no precondition, and the model of a broken `pre` is a step not taken, which
the C++ takes (since 2026-12-18, the Fable review of 2c30391, finding 1: a sender whose `act` said
`pre( count < 255 )` was PROVED to seal no nonce twice, and sealed nonce 0 again at the 257th).
**What is claimed is of runs of the steps alone**, and the end's user may call anything public, or copy
the end: a public `rewind()` setting the count back, or a copy, sealed one nonce twice though what is
claimed was PROVED (the fresh review of QUEUE 97 to 102, F1). Since QUEUE 103 (2026-12-18) each is
refused, in two places. **The class rule (`exchange.py`, every form):** a public or protected method
(a class derived from the end calls a protected one) that is not const and not one of the end's steps (`receive` and `act`; a wire end's `take` and `send`; an end over
`Strong::Frames`'s `receive_gives` and `act_gives`) must leave the end as it was, but by calling its steps: its tree changes no field and calls no
method that is not const but a step or such a method (`model.changed_in`, what the model writes
`me := ...` by; a plain end's `take`, which calls `receive` and `write_head`, passes: its user may
call the step itself). Such a method hands a step only its parameters, literals and what steps gave
back: it reads no field of the end and calls no method but those, since the model runs `act` of what
the user hands it and `receive` of any term the network knows, any number of times in any order
(`Network.Reach`), but never `receive` of a term made of the end itself (red/rv103-take refused;
rv103-act2, `act` called twice, accepted). So `write_head`, writing only the window it is lent, passes, and `rewind()` is refused. Held of
every claim, not only the nonce's (a receiver's `forget()` taking a term again is refused alike). And
an end has no constructor that takes something: a run starts from the end as its constructor of no
arguments makes it. An end is read whole, never under `only`: a method `only` leaves unread is in no
tree, and no rule here sees it (since 2026-12-18, the Fable review of 2cf947c, finding 3: a `rewind()`
left unread). No public or protected method but a step seals or opens with the end's cipher or key, names
the cipher, or calls a method (of its own, or of a part holding a key) that does, const or not: what it
seals is in no run (finding 7: a const `stamp( n, t )` sealed any term under any nonce its user named, and
nonce 0 was sealed twice). **What the user hands `act`** (a plain or wire end; a wire end's `send` too) is,
in the model, a secret atom alone (`Network.given i`), as a consumer's contract has it of a handle
(`prover/FINDINGS.md`: "the end never reads, computes with or compares the handle beyond carrying it"). So
`act` and `send` may only carry it (`carries_only`): into a local, a pair, the plain text of a seal, what
they give back, or (`send`) a call of `act`; what holds it only sealed may be taken apart and asked of
(term.h's functions read nothing of a seal's plain text) but not opened; it is never asked of (`is_pub`,
`first`, `number`, ...), never a key or a nonce, never kept in a field (since 2026-12-18, finding 4: an
`act` that sent a public term without moving its count on was PROVED, as no run of the model hands one).
Then the end does the same whatever term it is handed: a run of the C++ is a run of the model with that
term put for the atom, and every claim of what the end does (its nonces, its state) holds of it. **Trusted
(a K4):** that what the user hands is a value the network does not know; a claim of what the network
knows of `given_a` rests on it. **The program lint (`lint.py`, `EXCHANGE_ENDS=A:B`, the ends' classes; `CLAIMS`,
the directories of the claims files):** nothing copies or moves an end, nor what holds one (a class
with an end as a field, an element or a base): no constructor of it handed one, no `operator=`, no
variable or braced list made from one that is there already, no structured binding or lambda that
copies one or is made of one by an init capture (`[c = s]`), no function template or member of a class
template's instance handed one (`std::swap`, the program's own `Cloner<E>::clone`), no system template
made of one (`std::optional<E>`), no class derived from one, an instance of the program's own class
template made of one (`Box<E>`) holding one as any class does (the last three since 2026-12-18, the Fable
review of 2cf947c, finding 6); but in the claims files, whose copies
say what a run holds. Unset, it checks nothing (`lint.py`'s head says what it does not see).
**Trusted:** one pair of ends to a key, in one session: two ends of one name each made fresh seal
from the same first nonce (seen by the fresh review of QUEUE 103; kept as stated trust, with no lint
rule: the owner, 2026-12-18, "agree."). Over `Strong::Frames`, `FRAMED_ENDS` holds
that and more. A copy is refused by the lint and not by the class, as the claims and their run small
copy ends; a class rule (`= delete`) would need a claims language that never copies, which was not
taken (FINDINGS). What
is claimed of every run the network can make of them is written as a test, `claims/A_B.claims.cpp`,
in the words of `model/runs.h`:

    for ( const Run<Sender, Receiver>& w : runs<Sender, Receiver>() ) {
      for ( const Strong::Term& t : w.handed_b() ) {
        for ( uint64_t from : all<uint64_t>() ) {
          Receiver r = w.b();
          r.receive( from, t );
          HOLDS( r.last() == w.b().last() && r.expects() == w.b().expects() && r.replies_to() == w.b().replies_to() );
        }
      }
    }

`prove.sh A B A_B` reads it with `exchange_claims.py` into what is owed
(`gen/A_BClaimsOwed.lean`: `∀ w, Network.Reach a b w → ...`), runs it small (`PROOC_RUN`: every
run of up to four steps the ends' own terms make), and proves and audits it as any claims file. To
what every such file owes is added `Network.Accepts` of the two ends (REQ8/PRO-2): an honest run
reaches a step where one end sends a term and the other, handed it next, changes. Ends that never
accept anything have every claim of what they keep hold, saying nothing; that one cannot be proved
of them, and their claims are refused (`sample/exchange/red/deaf.h`); an end changed only by what it
sent itself does not accept (`red/echoing.h`, since 2026-12-15). A
run has its ends (`w.a()`, `w.b()`, copies), what the network can make (`w.knows( t )`), whether a
key sealed two terms under one nonce (`w.sealed_once( k )`), and, as lists, what was sent, handed
each end, and given each end by its user. What `exchange_claims.py` does not read it refuses
(`test_prooc.py`, `exchange_claims_cases`); a method that changes an end made outside the loop it is
called in among them, since a loop here carries nothing from one round to the next. The red cases
are the same file said of the faulty ends of `sample/exchange/red/`, false run small and proved false
(`exchange/check.sh`).

**Every term the network knows** (since 2026-12-15, docs/QUEUE.md item 56, G12). A claim may loop over
every term the network can make of all it has seen, `for ( const Strong::Term& t : w.known() )`, read
as `∀ t : Network.Term, Network.Knows w.seen t → ...` (`exchange_claims.py`); `w.known()` is read only
so, never as a list (`has( w.known(), t )` is refused). Run small it is bounded: what the network has
taken apart and opened of what it has seen, `pub( 0 )`, and each pair of two of those (`model/runs.h`),
not the seals it could make nor deeper terms, which the proof covers. The sample's claim
`nothing_the_network_makes_is_kept_but_what_was_given`: whatever term the network can make, handed to
the receiver from any address, leaves it keeping nothing or a value the sender's user gave (its proof,
by a Haiku agent, is one step of `Network.Reach.to_b` and `only_what_was_given_is_kept`). Seen red: a
claim that every term known was sent, and one that none handed is kept, each false run small. A bool in
an exchange's claims is refused (not yet).

**Datagrams, and their codec** (since 2026-12-12; `docs/PROPOSAL_protocol-claims.md`, steps 3 and
4). What crosses the network is a datagram: a head of bytes in the clear, and a body, a term
(`Network.Datagram`). The network may write any head; a body it may send only if it knows it. A
codec (`Network.Codec`) reads a head as a number, or as none; an end of datagrams
(`Network.Wire`) is an end of terms read through it (`Codec.Is`) when, handed a datagram whose head
is a number `n`, it does what the end of terms does handed `pair (pub n) body`, and handed one
whose head is none, it changes nothing and sends nothing. Then `Codec.reach`, proved in
`Network.lean`: every world two such wire ends reach, their ends of terms reach, so every claim
proved of the exchange of terms holds of the exchange of datagrams. Seen red: an end that may
change its state on a head that is none, and the theorem does not go through. A head is a domain
as any class is: `sample/exchange/head.h`, a count's eight bytes most significant first, and
`claims/Head.claims.cpp`, the codec's two claims, a count written is read back, and any eight bytes
are the head of the count they are read as; proved, and seen red with one byte shifted wrong (false
run small). For that claim a HOLDS may hand a window to a const method (`test_prooc.py`,
`window_asks`). **A wire end read from C++** (since 2026-12-14): an end that also has
`Strong::Term take( Strong::fixed<N> head, const Strong::Term& body, Strong::subarray<unsigned char*> out )`,
handed a datagram, and `Strong::Term send( const Strong::Term& given, Strong::subarray<unsigned char*> out )`,
when its user hands it something, is a wire end (`Network.Wire`) when its exchange's file `from/A_B`
says `codec C`, C a class proved before it with `load( Strong::fixed<N> )` and `number()`
(`exchange.py --codec`). The codec reads a head of N bytes as C does and any other head as none; a
datagram whose head is none is not handed to the end. What a wire end sends is written by its own
code (since 2026-12-14, docs/QUEUE.md item 56, G1): the head it writes into `out`, N bytes lent for
the call (each 0 when lent), beside the body it gives back; so every byte an end puts on the network
is read from its C++. What is owed of the exchange then adds three statements (`exchange_claims.py
--codec`): each end is its end of terms read through the codec (`Codec.Is`: what it does handed a
datagram is what its end of terms does handed the datagram's term, and what it writes is, read
through the codec, what its end of terms sends), and an honest run of datagrams reaches a step where
an end accepts one (`Codec.Accepts`, REQ8/PRO-2); with `Codec.reach`, every claim of the terms holds
of every run of the datagrams. A wire end has nothing to say as a datagram as any other: the sample's
ends send `pair( pub( 0 ), pub( 0 ) )`, a count of 0 beside nothing, where they once sent `pub( 0 )`,
which no head of N bytes is read as. `sample/exchange/`: `Sender` and `Receiver`, whose `take`
reads the head itself, most significant byte first, and whose `take` and `send` are what `receive`
and `act` give, the head of its count written by `write_head` (a term local may be given by a method
of the object's own that changes it, `Strong::Term t = act( given );`, as `return act( given );` is),
and `claims/Sender_Receiver.claims.cpp`, with `codec Head`: proved. Seen red:
`sample/exchange/red/misread.h`, a receiver that reads the head least significant byte first, and
`sample/exchange/red/miswrite.h`, a sender that writes it so; what is owed of the datagrams of each
is proved false (`exchange/check.sh`). **Not yet:** a wire end that makes its codec as a local (a
local's method is handed numbers only, and a constructor no window: so `take` reads the head
inline, and `write_head` writes it).

**Where a datagram came from** (since 2026-12-14, docs/QUEUE.md item 56, G3). The network hands an
end each term, and each datagram, from an address, any it likes (`Network.End.receive` and
`Network.Wire.receive` take it, a `Nat`; an honest run's is any too, as a path rewrites it): so a
claim of where an end replies can be read, and must hold however the network readdresses. An end
that reads it has `Strong::Term receive( uint64_t from, const Strong::Term& got )`, and as a wire
end `take( uint64_t from, Strong::fixed<N> head, ... )`; an end of the first form is read as ignoring
it (`exchange.py`). The sample's receiver keeps the address of the last count it took, where it
replies (`replies_to()`), and its claims say a term handed again from any address moves nothing,
that among it (`for ( uint64_t from : all<uint64_t>() )`). Run small, each step hands from its own
number. Red case: `sample/exchange/red/roaming.h`, a receiver that moves where it replies before it
looks whether it takes the count, false run small and proved false (`roaming_fails`). **Not yet:** a
run's lists of the addresses handed each end, so a claim could say an end replies only where an
authentic datagram came from.

**An end compared whole** (since 2026-12-14, docs/QUEUE.md item 56, G5). An end whose class says
`bool operator==( const C& ) const noexcept = default;` may be compared whole in its exchange's
claims, `HOLDS( r == w.b() )`: every field the same, read as the model's `=` of the two states (the
reader takes the defaulted `operator==` and owes nothing of it; any other operator is refused, and so
is an `operator==` written out). A `Strong::Cipher` field compares as the key it holds (term.h gives
it an `operator==` for this alone; an end's own code that compares a handle is refused). Exchange
claims compile as C++20 (a defaulted comparison is C++20). The sample's claim that a term handed
again changes nothing is now said so, whole. Red case: `sample/exchange/red/noting.h`, a receiver
that counts every term it is handed in a field no method shows: what it keeps, expects and replies to
are as before, so a claim of those holds; compared whole it fails, run small and proved
(`noting_fails`).

**A closed set, and text with a bound** (since 2026-12-14, `sample/closed/tags.h`; docs/QUEUE.md item
45, gap k). A parser written as states: a base whose methods are all public, `virtual`, `const` and
`noexcept`, with no field, and the classes derived from it in the text read, each overriding a rule
(say, for the next character). That is the whole set: a class holds a value of it as a field or a
local `std::shared_ptr<const B>`, made only by `std::make_shared<const S>( ... )` of one of those
subclasses, or given by a method of a closed set; a value of one is never a parameter, never null,
and never comes from code that is not proved, so the set is closed by construction. Each subclass is
read as a class is (its fields numbers, its constructor's, its methods `const`, no loop, no call of
itself, nothing outside); the set becomes an `inductive` with one constructor of each subclass's
state, and `p->m( x )` the method of the subclass it is (`B.m`). Nothing is owed of a closed set
alone: its methods are proved where the class that holds it is. A character is a `wchar_t`, a code
point (read as a signed 32-bit number, as it is here), a parameter or a subclass's field. Text is a
`std::vector` of numbers or a `std::wstring`, a field, a `List` in the model: read by `size()` and
`f[i]` (`none` past its end), changed by `push_back`, `clear()`, `= g` (whole) and
`f.assign( g.begin() + i, g.end() )` (`Prooc.dropFrom`, `none` past its end; `g` another field than `f`:
a range of the text assigned to is undefined in C++, refused since 2026-12-19). The invariant must
say a constant bounds each (`f.size() <= N`), or the class is refused, "text with no bound"; it may
say something of every element, `for ( uint64_t i = 0; i < f.size(); i++ ) if ( !( ... f[i] ... ) )
return false;`, which is `f.all` in the model. The from/ line `closed FILE BASE` names a set the class
holds; its text goes into the subject. Seen red (`test_prooc.py`): a character kept past the bound,
a rule that keeps a `]`, the first element read with no test that there is one, and an element read
with no test of its index, each a proof that fails; and refused, a value that may be changed, one as
a parameter, text with no bound, a base with a field. **Not yet**, refused saying so: `std::string`
(a `char` is not yet a character), text as a local, a parameter or a result, a closed set's method
with a loop, a throw or a precondition, or called in the invariant, a set that holds a set, a closed
set in a class template.

**Not yet:** a class that uses a template at a signed or a floating type (the template is proved of
those; the classes that use it are read with unsigned numbers only); arithmetic on a T;
a precondition that reads an array or calls a method; a part of a class template, or in one,
and a part handed to a method or one of its methods handed a part or a view,
a reference parameter (so a function cannot
give back more than one number), a local array, bases and `virtual` but a closed set's, `switch`, `std::string`. A
class named as something of Lean's own (`Sum`, `List`) does not compile there, and fails loudly.

## What is claimed, written as a test that cannot be run

What is proved of a class was said only in `gen/COwed.lean`, which a person must read in Lean. "it
shoud look like C++ code but would be impossible to actually run ... this is how invariants should
be shown as auditable by humans"; "the goal is an auditable proof by a regular programmer" (the
client, 2026-11-19). So `claims/Gauge.claims.cpp` says what is claimed of `Gauge` as the test one
would write if a machine could run it:

    CLAIM( a_gauge_is_never_above_its_limit )
    {
      Gauge gauge;
      for ( uint32_t limit : all<uint32_t>() ) {
        gauge.setLimit( limit );
        HOLDS( gauge.getLimit() == limit );

        for ( uint32_t value : all<uint32_t>() ) {
          gauge.set( value );
          HOLDS( gauge.get() <= limit );
          HOLDS( gauge.get() == ( value <= limit ? value : limit ) );
          HOLDS( gauge.getLimit() == limit ); /* (the next round rests on it) */

(`PROOF` and `PROVE` are still read, as aliases of `CLAIM` and `HOLDS`, for one version.)

`model/forall.h` makes that C++: `all<T>()` does step through every value of `T`, so the compiler
checks every name and type against the class; run, the two loops are 2^64 rounds. `prove.sh`
compiles it, `claims.py` makes of it what is owed (`gen/GaugeClaimsOwed.lean`), and
`proofs/GaugeClaimsProof.lean` proves that, audited as any proof is. **To know what is claimed of
Gauge, a programmer reads the claims file, and no Lean.**

How a loop is read, which is the one thing to know. A loop over every value cannot be followed
round by round, so each loop is one statement: from any state the rounds before could leave,
every `HOLDS` in a round holds, and the round leaves such a state. What a round knows of the
rounds before is the class's invariant, and what the loop's last `HOLDS`es say without naming the
loop's own variable. So what a later round rests on is written as a `HOLDS` at the end of the
loop (the last line above); take it away, and the loop is not proved (`test_prooc.py` does).

**What is trusted for this, besides what is trusted above:** that `claims.py` reads the test
rightly. It is 300 lines, reads a small subset and refuses the rest. Nothing can run a claims file
whole, but it can be run small (since 2026-11-21): compiled with `PROOC_RUN`, `model/forall.h` takes
each loop over whole numbers at its first and last 8 values, and each over bytes at a fixed seeded
sample, and a false `HOLDS` says which and where. `prove.sh` runs it so, with the byte view checked
and under the sanitizers, after `claims.py` has read the file (what it does not know is refused, not
run) and before Lean: a claim that is false when run is not proved, and fails in a second. That sets the reading against a run; it does not prove the reading.
**Run small is a test, not a proof:** it checks the compiled C++ against the claims at the edge
values, and may refuse (a veto), but PROVED never rests on it; only the kernel passes (SE1/U10: a
proxy may veto; only the judge may pass). From 2026-12-17 to QUEUE item 82 it also took up to 1,024
seeded values between the ends (item 69); they were taken out because, the owner: "the small values
thing is another kind of fuzzing; certainly not a proof, which retires a fear without reducing the
risk" and "fuzzing is tests. proofs are proofs" (SE1/P4), and because in the proving step their
counts multiplied in nested loops (a consumer's claim with three nested whole-number loops: about
195 times the rounds, a run small of under a minute held past an hour; `prover/FINDINGS.md`, row 37).
Sampling between the ends belongs to a separate fuzz lane that can only report (QUEUE item 83).

A class read from another program has its claims file in that domain (`claims/C.claims.cpp`, which
includes the program's own header). And a loop may be over every sequence of bytes there is,
`for ( const std::vector<unsigned char>& b : every_bytes() )`, handed on as a window
(`W( b.data(), b.size() )`): that is what a fuzzer samples, said of all of it. Or over every
sequence of n bytes, `every_bytes( n )`, the only thing a fixed window of n is made of in a claims
file (`W( b.data() )`); each round may rest on the length.

A method may be handed what a const method of the same object gives (`gauge.set( gauge.get() )`),
and a loop inside another knows the bounds of the one around it (both since 2026-11-19: the
second had been left out, which made a statement ask more than the file said, never less).

**Claims of a set** (since 2026-11-22). A domain is a set of classes and functions, the simplest
one of either: "make the prover bend, not the world" (the owner). So a claims file is of the class
whose file it is and of the members of its domain proved before it in the run: it may make objects of any of
their classes, each once, and call their functions (`sample/set/`, the domain `Jars`: `claims/Jar.claims.cpp`
makes two jars and calls `fits`). Each class and function's own statements are still owed one at a time; the
claims file is where what they do together is claimed. A claim may also name a class or function of
another domain, and is then owed over that one's laws alone, or refused where it states none (the next
paragraph). (Until 2026-12-30 the set was every name proved before it in the run, of any domain, held by a
list read after: `allowlist.py --of`. The reader is still handed all of them: docs/QUEUE.md item 154.)
A function is called in a condition or to make what a method is
handed, not as a statement, since what it gives would be kept nowhere; but see the next.

**The unit is the domain** (since 2026-12-30; the owner: "the point of a strong domain is isolation of
reasoning", and "checks should not be allowed outside a domain as a lint; it should be a constraint").
A domain is a namespace: the classes and functions `from/` names in it (`FILE class Jars::Jar`,
`FILE function Jars::fits`), an exchange of two of them, and what stands under its `imp`
(`Measure::imp::greater` is inside `Measure`). A name in no namespace is a domain of one ("the simplest
one class or one function", docs/STRONG_DOMAINS.md): the names at file scope are not one domain together.
No word declares the set: the namespace is the declaration.

- **Inside**, a domain's text is one text: a member's claims may name any member, and its proofs see
  every member's model.
- **From outside**, a user (`uses U` in `from/C`, U of another domain) reasons from U's laws alone
  (`gen/ULaws.lean`), never from its model or a proof. A U that states no laws is refused there.
  A claim is a user too: what a claims file says of a class or function of another domain is owed over
  that one's laws (`claims.py --outside`; `sample/hello-laws`: spread's claims call `max`, and their
  proof rests on `max_is_the_larger` alone), and refused if it states none.
- **A constraint, not a list read afterwards.** For each name `prove.sh` stages a directory
  (`build/.domain.*`, removed after) holding: the domain's members reached so far in the run (their
  generated Lean and proofs, compiled), the law file alone of each outside domain it uses, and the
  prover's library. The seal hides the checkout (`capped.sh`, `SEAL_HIDES`), and Lean, the audit and
  `leanchecker` run there: an import of anything else is `unknown module prefix`. Each run says what
  was there: `ALONE C: its Lean, audit and kernel ran where only these were: the domain D (members), in
  full; the laws alone of U; and the prover's library`. Its keys, `build/`'s and the store's, are
  taken of that directory's text (`replay.py --staged`).
- **Laws over laws.** A domain with laws that uses another keeps them over every state of that one that
  keeps its laws (`gen/DLawsOwed.lean`: `∀ U_S [U.ABI U_S] [U.Laws U_S], ...`), never over its model.
- **A domain lent another's value has laws** (since 2026-12-30, branch `lent-domain`; the owner: "domains must allow
  other domains as parameters, but reasoning about them it limited to the abi claims"). A domain whose ABI is lent
  a value of another domain U to read (a `const U&` of a public method; `sample/borrow/pour.h`, lent two jars)
  states laws: its ABI is over its own state and a state of U (`class ABI (S : Type) (U_S : outParam Type)`,
  `call : S → U_S → ...`), and its laws speak of that value in U's own ABI words (`U.ABI.Inv`, `U.ABI.level`),
  of every state of U (`gen/pourLaws.lean`, which imports `JarLaws` and nothing else of Jar). A user of it names U
  too (`uses U`), and is proved of every state of U that keeps U's laws and every state of the domain that keeps
  its own over that one (`(U_S : Type) [U.ABI U_S] [U.Laws U_S] (A_S : Type) [A.ABI A_S U_S] [A.Laws A_S U_S]`).
  A function of the set may be handed such a value by the caller's own name of it (a parameter or a local of
  that class), lent on. Refused, each saying so: a value of another domain given back or taken by a constructor;
  one of a member of its own domain (its laws would name that one's model); a class template so lent.
  **Lent for writing** (`U&`, the same day; REQ19/DOM-5; `sample/lent/pull.h`, `Tap::pull( Kegs::Keg& )`): the
  value is changed only by U's own public methods, each a statement of its own, and the model gives it back after
  the result (`R × U_S`). Owed once, `NAME_lent_P`: what comes back keeps U's invariant, shown from U's `_inv`
  laws and never from its model. The comparison asks the value's getters after each call, of the C++ and of the
  model. **A claim may lend an object to a function for writing**, as a statement of its own (`pull( t );`). This is
  the claims reader reading one more form of C++, not a new word of the claims language (cxx.CallDo's
  `objects`): after it the object is what the call gave back, and what the function gives is dropped.
  **Proved code may call such a function**, a statement of its own, lending on by its own name a value it is itself
  lent for writing, or a local it made (cxx.FnDo; `sample/lent/pair.h`, proved from Tap's laws of what the keg
  answers after): the name is then what the call gave back. Not yet, each refused saying so: such a call in a
  loop, in a branch of more than one statement, or of a function that may throw; a number or a window so
  written back; a method of another class lent one. A value of another class assigned whole
  (`keg = Kegs::Keg();`) is refused, saying that it is changed only by its own class's methods. **Two domains
  that name each other** (each `uses` the other) are refused by prove.sh, saying so (REQ19/DOM-5, point 6).
  The samples are `sample/lent` (Keg; holds and its user serves; pull and its user pair), and their red cases
  say REQ19/DOM-5 (`test_prooc.py`).
- **A domain over a set of laws with no code** (since 2026-12-30; REQ19/DOM-5, point 5; `sample/lent`: Source, ready,
  Vat, Keg_fits_Source, Vat_fits_Source, prep). Three words of `from/NAME`:
  - `FILE vocabulary NS::V`, and `laws`: **a vocabulary**. Its class declares its words, each a public `noexcept`
    method with no body, one constructor, private, of nothing and never written (`private: V();`; `= delete` is
    refused, since C++17 still makes one by `V v{}`), and nothing else (no field, invariant, static or friend; a word that says
    `pre` or `post` is refused, not yet). Its claims file
    says what is claimed of them. `gen/VLaws.lean` is written as a class's is (`V.ABI`, with no constructor, and
    `V.Laws`: what each word's declaration owes, and each claim), and compiled where only it is. It has no model:
    nothing is proved of it, compared or run (`VOCABULARY V: ... conditions, not facts ...`). The text is C++17 (no concept).
    A definition of its constructor, destructor or a word, in any file read for it or for a domain that reaches
    it, is refused (`over.py --sweep`). That does not say no value of V can be made: C++ makes one from bytes
    (`std::bit_cast`) in code that is not read. What is true: its laws are conditions, and nothing is proved to
    hold of any value until a class is shown to fit.
  - `over S V`, of a function that says `uses V`: **a domain written over V**, `template <class S> R f( ... S& s ... )`.
    It is proved once, of V's laws alone, so it is read once, where S is V: `over.py` writes its file again with
    the template's head taken out and each `S` the name of V's class (`gen/NAME.over.hpp`), and that is read as a
    function lent a value of V is. Its model, what it owes, its claims and its laws are over every state that keeps
    V's laws (`∀ (V_S : Type) [V.ABI V_S] [V.Laws V_S]`), in a stage where no class is, and each of its verdicts
    says so: `PROVED NAME, for every S that keeps V's laws (no S is shown here to keep them): ...`. Refused
    (`over.py`): another function of its name anywhere in the translation unit its file makes (an overload, a
    specialization, an explicit instantiation, a using-declaration), and a text at V that does not compile.
    That the function means at each S that fits what its text means at V is argued below (*Why the text means at
    S what it means at V*), and what the argument needs is refused where it fails. There
    is no code at V, so its model is NOT COMPARED with the C++ and its claims are NOT RUN, and both are said.
  - `fits S V`, `uses S`, `uses V`, a name of its own (`S_fits_V`): **that the class S fits V**. `fits.py` writes what is
    owed from the two trees (`gen/NAMEOwed.lean`): S's ABI as V's, each word of V bound to S's own of that name
    (refused where S lacks one), and V's laws of it, over every state of S that keeps S's laws.
    Before that, Clang is asked of the C++ itself (`fits.py`, `exactly`): each word of V is, in S, the one member of
    its name, a public method of S's own, not static, virtual or a template, of exactly V's C++ type (the canonical
    type of each parameter and of the result, so `unsigned long` is not `unsigned long long`; const; the reference
    qualifier; `noexcept`; no default argument), and S has no base class.
    Its proof (`proofs/NAMEProof.lean`) is checked where only the laws of S and of V are, and audited (`FITS NAME`).
    When it is proved, what it was proved of is written by content (`build/NAME.fitted`, taken away when the proof
    starts): a user in another run of prove.sh (`PROVE_AFTER`, judge.sh's runs side by side) takes the fit only
    by that mark, and is refused where the fit failed, was not run, or was proved of other texts.
  - **A user at a class** (since 2026-12-31; `sample/lent/prep.h`, `from/prep`: `uses Vat`, `uses ready`,
    `uses Vat_fits_Source`; no new word). A domain that calls a function written over V with a value of a class
    S names S's fit (`uses N`, from/N: `fits S V`), which must be proved earlier in the same run. The function
    is then read for that user as the same text with S that class (`over.py --at`, under build/), the call is
    held to bind, where the user's file stands, to the template at its own place and to no other function of
    its name (`subject.py`, `over.py --seen-from`), and the user's model imports what is owed of the fit
    (`gen/NOwed.lean`: S's ABI as V's), so the function's laws, said over V, are had at S's state. Its stage
    holds the laws of S, of the function and of V, and what is owed of the fit; never a model or the fit's
    proof. Its model is NOT COMPARED (the function has no model at a class to plug in; not yet); its claims
    do run small, on the real C++. Every file read for the user, its claims file too, is swept (`over.py --sweep`, below).
    Refused: no fit named for V; a fit not proved in the run; more than one fit
    for V (not yet); a call at another class; a claim that calls the function at a class the domain names no
    fit for.
  **Why the text means at S what it means at V** (2026-12-31, after two reviews that each PROVED a false claim by
  making C++ bind a call differently at S; an argument to attack, each step held by a refusal). The function is
  proved of its text read where S is V. It runs where S is a class that fits. The two mean the same because:
  (1) *A word has one type.* `fits` holds, by Clang's canonical types and not by widths, that each word of V is
  in S the one member of its name, with exactly V's type (above). So `s.word( args )` has the same type and the
  same value category at S as at V, when its arguments do.
  (2) *The template does nothing with an S but call words on the one it is lent* (`over.py`, `only_words`). `S` is
  spelled only as a parameter's type, `S&` or `const S&`. A lent parameter is named only as the object of a call
  of a word (`s.word( ... )`): not handed on, copied, measured, its address taken, in a type (`decltype`), in a
  lambda, or by a macro (no macro is used in the function at all).
  (3) *So every expression has the same type at V and at S,* by induction on the text: an expression that names
  no lent value does not depend on S, and C++ binds it where the template is written, as it binds the text read;
  one that does is a word call (1), or is built from such by an operator or a call. Every expression that holds a
  word call is held to be of an arithmetic type or void, and every argument of a call that holds one to be
  arithmetic too. So an operator on them is the language's own, and a call's candidates are those found where
  the template is written: lookup by an argument's type, which C++ does again where the template is used, adds
  nothing for arithmetic types. The same candidates and the same argument types choose the same function.
  (4) *The call of the template is the template.* In every file read for a domain that reaches the function (its
  own file and its claims file; the function's; the vocabulary's; a fit's two classes), each declaration named as
  the function is the template at its own place, and each call of that name is bound to it, by Clang's own name
  of the declaration (its USR): an overload, a specialization, an explicit instantiation or a using-declaration
  of the name is refused, and no two names of `from/` may be that function.
  **Not covered by the argument, and said:** code that is not read (it can make a V from bytes, or specialize
  the template in a file no proved domain includes); a function the template calls with arithmetic arguments is
  bound alike at V and at S, and what that function is, is the prover's ordinary question of a call (two names
  of `from/` that are overloads of one name, not over a vocabulary, are not refused by this rule).
  **The trust base of a vocabulary.** A vocabulary's claims file is a set of conditions, witnessed only by a
  fit. Nothing checks that they can be kept at all: a vocabulary whose laws contradict each other proves
  anything written over it, and the lines say PROVED, for every S that keeps them. What makes that harmless is
  that nothing of it reaches a real object except through a `fits` proved in the run, and a fit is a proof,
  from the laws of a class whose model keeps them, that the conditions hold of that class: no class fits a
  contradiction. judge.sh's count says how many of its PROVED are on such a condition, and the REVIEW line and
  the bundle of each say it.
  **Not yet:** a user of such a function at two classes; a function over a vocabulary that hands its S on;
  a vocabulary's word that expects something (`pre`), may throw, or takes or gives another domain's value; a
  class template or a function over more than one vocabulary; a fit of a class whose ABI is lent another's value.
- **An exchange** is a member of its ends' domain, since its claims name both: two ends (and their
  codec) of two namespaces, or of none, are refused.
- **The comparison is a test, not a proof.** It runs the model beside the C++, so it needs each used
  domain's model plugged in (`UInstance`): it runs in a second directory, the first with those added,
  where no proof runs.

The prover's own samples: `Jars` (`fits`, `Jar`; `pour` uses `Jar` from outside, through its laws),
`Measure` (`imp::greater` and `greater`, over the laws of `Bounds`), `Post` (`Head`, `Sender`,
`Receiver` and their exchange, `sample/exchange/`), `Framed` (`FramedSender`, `FramedReceiver`, their
exchange and `Porter`, `sample/frames/` and `sample/porter/`); every other sample is a domain of one.
Red cases: `test_prooc.py`, "the domain alone:" (a proof importing a model of another domain, a user
importing a model beside the laws, a used class of another domain with no laws, an exchange across two domains,
a claim that names another domain's function with and without laws).
The tools take the domain as their unit by the same reading (`domains.py`: `list`, `members`, `run`,
`users`, `touched`; held to `prove.sh`'s by `domains_agree`): `judge.sh DOMAIN...`, `tools/check.sh DOMAIN...`,
`test_prooc.py --domain NAME...` (the red cases that name a member), and `tools/touched.sh` for what a diff touched.
Not held by the constraint, and said (docs/QUEUE.md item 154): `draft.py`'s tries run in `build/`,
where every name's compiled Lean is (what it writes is then checked in the stage); the readers are
handed every class before in the run; the seal hides the checkout, not other files of the machine.

**A claim lends a written window** (since 2026-12-13, `claims/quick.claims.cpp`; QUEUE item 55,
part 2). A loop that gives its sequence by value, `for ( std::vector<unsigned char> b : every_bytes() )`,
owns those bytes, and may lend them for writing to a void function of the set called as a statement:
`quick( Strong::subarray<unsigned char*>( b.data(), b.size() ), 0, b.size() );`. The call owes that it
ends with no memory error; after it, `b` is what the call gave back, and a loop inside the rest knows
it (the call's result is said beside the loop's bounds). A sequence a call in a loop's body may write
(at any depth) is, at each round and after the loop, any sequence of the size it had before the loop
(a window cannot change a vector's size), of which, where an object is made, what the loop's last
HOLDS carry holds, as an object is any state its invariant keeps: never what it was before the loop
(until 2026-12-18, QUEUE 89, a byte ticked in a loop was owed as ticked once, in every round). So too
in a loop over every value of a class, `for ( D d : all<D>() )`, in its body and after it (until the
fresh review of QUEUE 89, 2026-12-18: after it, a byte was owed as it was before it). `b[ i ]`
reads a byte of it, owed in it where the C++ reads it: the side of an `&&` or `||` that may go unread
owes its reads there alone, so `!( i < j && j < b.size() ) || b[i] <= b[j]` says "in order" over every
two places, of every sequence. Not under `!`, nor in `?:`'s condition: there "read there alone" (`∃ v,
read … = some v ∧ …`) is false where the read fails, and so true under the `!` (QUEUE 90: a read
outside the bytes, and a call that throws, made a HOLDS true); so there every read, and every call
that may throw, is owed with the rest, as though C++ made it always. More is owed than C++ reads,
never less: write `!a || !b` for `!( a && b )` to keep the guard. Of quick's claim: what each call
of quick keeps outside its side is the borrow's (it is lent that side alone), and of its side, its post. Refused, saying
why: a sequence lent twice to one call, a window lent for writing to a method or in a condition, and
a function so called that gives something or is lent a number for writing (not yet).

**A call that may throw, in a claim** (since 2026-12-07, `claims/Pile.claims.cpp`). A claim may call
a method, or a function of the set, that may throw: it owes that the call gives, and does not
throw, as a claim that is run fails where a call throws. So `p.least()` is claimed where a number
was given first; claimed of a new `Pile`, it is not proved. What is thrown, and when, is not yet
said in a claim (no `try` is read).

**A bool in a claim** (since 2026-12-15, `claims/Lamp.claims.cpp`; docs/QUEUE.md item 56, G13). A
claim may make a value of a class whose constructor takes a `bool`, hand a method one, and loop over
every bool, `for ( bool on : all<bool>() ) { Lamp lamp( on ); ... }`: a byte that is 0 or 1, as in
the model, so the loop is over 0 and 1 alone (`∀ on : BitVec 8, 0#8 ≤ on → on ≤ 1#8 → ...`), and run
small it is both. `true` is 1, and a loop's bool stands alone in a condition (`HOLDS( on || ... )`).
Run small, `all<D>()` of a class with no constructor of nothing is D as it is made of each bool,
`D( false )` and `D( true )` (of 0 and 1, where it takes a number), as with one it is `D()`.
**A claim that held nothing fails** (since 2026-12-15): run small, a claim none of whose HOLDS was
reached (a loop over no value: `all<D>()` of a class made neither of nothing nor of a bool, an empty
`all<T>( a, b )`) ends the run with a failure that names it, as a false HOLDS does: such a run set
nothing against the C++, and a pass would have said so silently. It found three of `Mark`'s claims
(`claims/Mark.claims.cpp`, over `all<Mark>()`) that had run over nothing since they were written;
they now run over `Mark( 0 )` and `Mark( 1 )`. Seen red (`test_prooc.py`): a claim false at one
bool, a claim of every Lamp false at `Lamp( true )`, and a claim over `all<uint32_t>( 1, 0 )`. Not
yet: a bool in an exchange's claims (refused, saying so).

**A changing call's result kept** (since 2026-12-15, `claims/Lamp.claims.cpp`; docs/QUEUE.md item 61).
`bool now = lamp.toggle();` (or any unsigned type): a method of an object made, which may change it,
called as a statement of its own, and what it gives kept as `now`, which the rest reads as a number
(`∃ lamp2 now3, Lamp.toggle lamp1 = some (lamp2, now3) ∧ ...`, a name with a `'` no C++ name has, read only in the rest of the chain it is kept in). Kept as the type the method gives, and
of nothing but such a call (each refused, saying so). Seen red: a toggle giving what the lamp was,
its state as before, so only the result kept differs, false run small.

**Not yet:** arithmetic in a condition; a class with floats
(`sample/bottle/bottle.claims.cpp` is such a file, compiled and not proved: queue item 20).

## Another program's classes, read where they stand

A model written again by hand from another program's code is one more text to audit, every time
that code changes. So the generator reads the class where it is:

```sh
echo stats/histogram.h > from/Histogram                    # the file, under SUBJECT
SUBJECT=prover/sample ./prover/prove.sh Histogram
```

It finds `class Histogram` in that file, and takes its text, not one character changed, with
`<cstdint>` and `<cstring>` before it and its namespaces around it (`gen/Histogram.subject.hpp`).
The file need not compile alone, and what else is in it is not read. The class's text must compile
alone, with no error. What the text read carries of the program is paired with the same text where it
stands (`subject.bound_as_it_stands`): each use binds to the same declaration in both, and each macro
expanded in one is expanded in the other, a system header's of the same words (since 2026-12-19, the Fable
review of ba540b1: a name that was `<cstdint>`'s macro behind the prover's headers and the program's own
constant where the class stood was in neither check, finding 2; and a file that did not compile where it
stood was not paired at all, finding 10: it is now, each use that binds there; one that binds to nothing there, as what rests on a header not found does, is
not seen, as before). Everything owed is derived from that text, the comparison runs that text, and
the bundle names the file, its hash and the commit it was read at.

Such a class may say no invariant (`--invariant-may-be-absent`): it cannot be changed from here.
Then nothing is claimed of its state, what is owed is memory and ending alone, and `prove.sh` says so.

**Trusted here, and not shown:** that the class means alone what it means in its file. A macro
defined by another header, or a name the class takes from one, could change that; a name it needs
and does not have fails to compile, and is refused.

`DOMAIN=/path/to/dir prove.sh C` proves classes listed in another project: `dir/from/C` or
`dir/model/C.hpp`, with `dir/proofs/CProof.lean` (and `dir/scripts/C.py`), and `gen/` and `build/`
written there.

The spike's real case is kept that way, outside this repository, because it is written from
another project's code: a parser of STUN answers, bytes from anyone on the Internet. Proved of it,
for every sequence of bytes of any length: `parse` ends; it reads nothing outside the bytes and
writes nothing outside its 16; what it keeps is nothing, IPv4 or IPv6; and an IPv6 address it keeps
is never of one link alone (`fe80::/10`). 144 lines of C++, 388 of proof, checked in 9 seconds.
What that found is in `docs/FINDINGS.md`.
