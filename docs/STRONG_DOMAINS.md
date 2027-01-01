# Strong domains: a shape held by design, test and proof

*A draft, by Claude Fable 5.2, 2026-11-19, asked for by the owner: "look at the domain based design
fundamental shape in software engineering exemplars, and write ... the shape of strong domains as a
design / test / prove approach, and how an iterative approach develops the prover. write guidelines
as to how to develop this way."*

It follows the form of the guide's exemplar for domain-driven design
(`software-engineering`, branch `shape-choice`, `exemplars/shapes/domain-driven-design/`), which
follows SE1/D14 (a draft, not released). Unlike the exemplar, the problem here is real: gosh. The
shape items are lettered so nobody reads them as requirements: this project's own are
REQ1/SHAPE-1 to 5 in `REQUIREMENTS_v2.md` (unchanged since v1), in the owner's words, and this document changes none of
them. Where a sentence is the owner's it is quoted; the rest is the agent's reading *(inferred)*.

**What this rests on:** one subject, one owner, three days (2026-11-17 to 19), agents of one
family. Six domains of gosh are proved, on a branch of gosh that is not merged or released. See
*How this was checked* at the end.

## Safe ⇒ Strong

**The K4, first: every line of code is safe.** It commits no memory error, it ends, and it
touches nothing of what calls it beyond what it is lent. Safe, not correct: it may compute the
wrong thing. This is not proved. It is chosen knowingly, stated here, and checked by other means:
tests, fuzzers, sanitizers, review, a language that holds it, a run-time check that ends the
process. "every line of code is safe, not neccesarily correct. a domain can be strong next to code
that is safe but incorrect. that lets you reason about that code. safety first." *(owner,
2026-11-22)*. With it go the environment's K4s: the machine, the kernel, the tools, enough memory
and stack, and who may change or view the process (*What a proof rests on*).

**Given that, strong is proved.** Each strong domain is isolated, so it is reasoned about alone,
and its invariants are proved for every input. A wrong answer from code beside it is one more
input, so a strong domain stays strong next to code that is safe but incorrect, and that code can
be reasoned about in turn: whatever it does, it cannot reach the domain's state. A program's claim
has this form: *if every line is safe, these domains are strong.* For gosh: assuming ssh, mosh's
core and gosh's weak code are safe, every domain under `src/strong/` is strong. That gosh also
accomplishes what it promises rests on more: that ssh and mosh's core are safe and correct, "they
accomplish what they claim safely" *(owner, 2026-11-22)*; that is a claim about the program, not
about its domains.

## The problem

gosh reads bytes from anyone on the Internet, on a machine its user logs in to. Its boundaries were
tested and fuzzed. A test shows the inputs tried; an attacker needs one that was not. And the code
is now written faster than it can be read: "white hat agents can write code at an unauditable
pace"; "nothing is deployed that cannot be proven secure before full contact" *(owner, 2026-11-18)*.

So the scarce thing is a person's reading. The shape exists to make what must be read small: a
statement of what is proved, a few lines of invariant, and a short list of what is assumed.

## Forces

SE1/D14's seven questions, asked of this problem.

| Ask of the problem | Here | Present? |
| ------------------ | ---- | -------- |
| Does anything change state, and who owns it? | A counter window, a parsed answer, a datagram's head: each small, each with a rule that must always hold. | Strong |
| Is the model ours, or someone else's? | The logic is ours. Socket addresses, byte order, mosh's core, ssh and the cipher are someone else's. | Ours; foreign edges all round |
| Do many cases differ only in data? | The meetup's five kinds of message differ in a mark and a length. | Weak |
| Are there rules people argue about? | The other side of the argument is an attacker, and the argument is over every input at once. | Strong |
| Does a word change meaning somewhere? | "Length", "counter", "pointer": outside, a number somebody sent; inside, a number that is true of the bytes. | Strong |
| More than one surface, or source? | Four kinds of sender: anyone, a key's holder, the host, this machine (`MAP.md`). | Strong |
| Is history a requirement, or will outsiders extend it? | No. | Absent |

One force the table has no row for: **who reads it.** A proof is checked by a machine and trusted
for nothing; what a person reads is the statement. The shape is chosen so the statement is short
and in the programmer's own language.

## Why this shape, and what it shares with domain-driven design

Domain-driven design draws two kinds of border. A **bounded context** is where a word changes
meaning. An **aggregate** is a consistency boundary: state and the logic that guards it, reached only
through its root, its invariant holding whenever no change is under way, and another aggregate
referred to only by its identity (Evans, 2003; Vernon, 2013). A strong domain is the aggregate's
border, made something a program refuses to let be broken. And this shape adds a third axis that
domain-driven design has not got: **what may be relied on**, strong or weak. Outside, a length is
a claim; inside, it is a fact.

| Domain-driven design (the exemplar) | Strong domains | In gosh |
| ----------------------------------- | -------------- | ------- |
| An aggregate: it alone guards every change to itself, reached only through its root | A domain: a set of classes, functions and state that alone guards that state, reached only through its ABI; the simplest one class or one function (SHAPE-B) | `CounterWindow`, `StunAnswer`, `MeetupHeader`: each a domain of one class |
| Another aggregate referred to only by its identity | A domain carried only as an opaque handle that only it opens, fresh or already open *(design)* | not yet: no strong domain is handed another to change (queue items 53 and 158) |
| The invariant holds outside a transaction; one transaction changes one aggregate | The invariant holds outside an open; a second open of one instance is told so *(design)* | each method of a one-class domain, from any state its invariant allows |
| A bounded context: where a word changes meaning | Each domain is its own: inside, a length is a fact about the bytes | the meetup's messages; the STUN reader |
| (no counterpart) | Strong and weak: where what may be relied on changes | `src/strong/`, namespace `Strong`; everything else |
| What crosses between contexts is chosen by a context map, often a domain event | What crosses the ABI is a value whose type says what holds, or a reference lent for the call and kept by no one | `bounded`, `Datagram` (a `subarray`), plain numbers |
| Rules live in one place that touches nothing | The logic touches no socket or clock; other threads only by a method marked `volatile` or by isolated work; state only the domain's own | every file under `src/strong/` |
| An anticorruption layer: a foreign model's spelling stays at one edge | A weak edge beside the logic | `stun_parse` makes the socket address; `meetup_read_header` copies the ticket out |
| Judged from the imports and where a diff lands | Judged by the check, which refuses | `tools/check.sh` |

**Not events.** Isolation by a boundary that only messages cross, each a copy, private state
answering only messages and sending only messages, is the actor model (Hewitt; Erlang) and the
event-driven style of integration, not domain-driven design as such: there the root's methods are
ordinary calls, and events between aggregates came later (Vernon; event sourcing). This shape
gets the isolation of a message without its copy: a reference lent for one call and kept by no one.

The difference is in the last row. The exemplar's items are judged by a person at a review. Here
each item is either made impossible to break (design), refused by a program (lint, proof), or on a
list of what is assumed. Nothing is held by care.

**The neighbours.**

- *seL4.* The nearest ancestor, and far older: the C that ships is the source, in a subset; the
  kernel was reshaped to be proved; what is assumed is a published list. It claims much more (the
  code does what a specification says) at much more cost. `ALTERNATIVES.md` sets the two side by
  side.

- *Actors and event-driven integration.* The same isolation: state nobody else reaches. Bought by a
  copy at every crossing, and often an allocation; here a borrow buys it for nothing, which is
  what code that must be fast, embedded code included, needs.
- *Functional core, imperative shell.* The same split of logic from I/O. It does not say what is
  true of the core, or what may cross. If "for every input" is not the claim you need, it is
  enough, and this shape is accidental complexity (SE1/D8).
- *Design by contract, tested when the program runs.* The same words (`pre`, invariant). But a
  contract that is tested fails in front of the user, and at an Internet boundary a failed test is
  an attack that worked. Here: "contracts are proven at compile time - they can be ignored at run
  time" *(owner, 2026-11-18)*.
- *A verified language or compiler for the whole program.* Refused here on purpose: mosh's core and
  ssh stay as they are, named as assumed. The shape is for a program that is partly someone else's.

**It stops fitting** where there is little logic and much arranging of the system (the map's rows
for "this machine"), where the state is a library's container the prover does not read, and where
the arithmetic is floating point (queue item 20). There the code stays weak and is called weak.

## The shape

**Strong** means three things together: "strong means isolation, simplified reasoning, and proof
of invariants." *(owner, 2026-11-22)*. *Isolation:* what is true of a domain follows from its own
code, the statements of what it calls and the obligations of its callers, relative to a boundary
of stated K4s. *Simplified reasoning:* so that is all a reader, a person, a proof or an agent,
must hold, and it does not grow as the program does. *Proof of invariants:* what is always true
of the domain's state is shown for every input, by a machine, and audited. The items below hold
one or more of the three.

A template; the blanks are a subject's. Each item names its force, what it refuses, and how it is
judged.

- **SHAPE-A** Two kinds of code, told apart by where a line stands. Strong: under ___, proved.
  Weak: everything else, assumed safe (a K4, checked by other means), including what is assumed
  by decision: ___. Force: a memory error anywhere
  goes past `private`, so a reader must know which kind a line is without reading it. Refuses: a
  proved class anywhere else; anything under ___ that is not proved, beyond the trusted files named
  here: ___. Judged by the check.
- **SHAPE-B** A strong domain is a set of classes, functions and state (their fields,
  thread-locals, retained contexts) that alone guards that state; the simplest is one class or one
  function. Its implementation is the inside, reached only through its ABI, the boundary; what is
  always true of its state is written as its `invariant()`, in the program's language. "a strong
  domain is not a class, is a set of classes, functions, state (thread local/retained). abi is the
  boundary, imp is the inside." "the simplest strong domain would be a single function or class."
  *(owner, 2026-11-22)*. In the code it is a namespace, and `Domain::imp` its inside (since
  2026-12-30; `prover/README.md`, *The unit is the domain*). What is in the namespace and not under
  `imp` is the ABI, its public constants with their values among it: a user that says `uses` has
  them, and nothing outside names the inside. "that is a statement of namespace -- not ::imp is abi"
  *(owner, 2027-01-01; held: `prover/sample/lent/slate.h`; a constant the domain's own `from/` file
  does not name is not yet held, docs/QUEUE.md item 163)*. A domain may also **have** other
  domains as parts (*A domain of domains*, below); the rules that span them are then its own, and
  proved there. And it may **name** other domains at its boundary, taking or giving their values,
  each opaque to it as a part is (*Another domain's value*, below; REQ19/DOM-5; agreed 2026-12-30,
  held in part, the rest queue item 158). Force: the state
  has a rule (___) that must hold after any input.
  Refuses: a pointer, reference, view or iterator into its state given out ("no ghosts in the
  machine to haunt later"); a pointer kept; writable state that is not the domain's own. Judged by
  the generator and the lint.
- **SHAPE-C** What is owed is derived from the code, and from nothing else; a proof is a hint,
  audited. Force: whoever writes proofs (an agent, at a pace nobody reads) is not trusted. Refuses:
  a model written by hand; a statement the proof's author could change; "proved" because of who
  said so. Judged by the audit, and by the proofs made to cheat that it is seen to refuse.
- **SHAPE-D** What a domain expects of its caller is a type first, a contract second, and never a
  test. Strong code calls what says `pre(...)`, and each call is proved; a `pre` is only in `imp`.
  Weak code calls the ABI, which expects nothing: where a type's constructor expects something,
  weak code makes one by the type's `checked`, which tests once and throws a declared exception
  (REQUIREMENTS_v5 SHAPE-4; until v5, names ending `_checked`, and a failed test ended the process).
  Every place weak code names what is proved is printed by the check. Force: ___ is sent by someone
  who may lie. Refuses: a bare pointer and length; a run-time test as the guarantee where a type can
  carry it; a failed test returned as an answer. Judged by the check's list, which should only shrink.
- **SHAPE-E** What a proof takes as given of the program around the class is held of the whole
  program, before anything is proved: one name for what a call may write, one owner for anything
  writable, a window that does not move, a context that is retained. Force: "in the end proofs
  should only need to work out the correctness of a domain." Refuses: a proof that reasons about
  its callers; a rule that holds only of the strong part. Judged by the lint, in the full compile:
  compile, lint, prove.
- **SHAPE-F** Someone else's model stays in a weak edge beside the logic, and the subject is
  reshaped to put it there. Force: ___ (socket structs, byte-order macros, a library's types) is
  not ours and cannot be claimed to be read rightly. Refuses: teaching the prover a foreign thing
  so the subject need not change; a strong class that names ___. Judged from the generator's
  refusals and the diff.
- **SHAPE-G** Everything is proved, assumed, or not yet, and a map says which. Force: "proved" is a
  strong word, and what is left out is where the flaw will be. Refuses: "proved" without its text,
  its statement and its assumptions; an assumption found only by reading code; a hidden input
  (open/close, retain/recall, a system or library call) not stated at the boundary. The program's
  claim names that boundary: "strong, assuming ___ is strong". Judged by a person, reading the map
  against the check's lists.
- **SHAPE-H** A domain is a directory, and each function of its ABI has files of its own: its
  header, its code, its claims (`prover/sample/stats/`: `strong/stats/min.h`, `min.cpp`,
  `min.claims.cpp`; `domain.h` names the ABI). This is ceremony, and ceremony is carried
  complexity (SE1/D12), so it is kept only for the fears it retires (SE1/P4), in the owner's words:
  "merge conflicts and large reasoning. it also makes tests faster because unchanged code does not
  trip a re-test." *(owner, 2026-12-04)* Force: two people, or two agents, changing one domain at
  once; a reader, or a proof, that must hold a whole domain to change one function; a check that
  grows with the program, not with the change. Refuses: two ABI functions in one file; a file that
  reaches into another function's inside. Judged by the lint (not yet), and by the check's time
  for a one-function change. **The third fear, held per domain** (issue #7, step 3): the prover's
  cache (`prove.sh`) keys a user on what its proof may see of a domain with laws, that domain's
  ABI and laws (`gen/U.abi`, `gen/ULaws.lean`), never its code. A change inside `MinMax` that leaves
  its ABI and claims as they were proves `MinMax` alone again, and a change to its claims proves its
  users again (`test_prooc.py`, `contract_cache_cases`). A user of a domain with no laws is still keyed
  on that domain's own key, and so on its code. **Not yet held:** the key is per domain, not per
  function, so a change to one function of a domain proves all of that domain's users again.
  Queue item 49.

## A domain's interface: its vocabulary, its ABI and its claims

"domain = abi + claims"; "a domain is trust in contract, and a desire that the contract simplifies
reasoning"; "a strong domain has proven claims. a domain has claims to reason about; they might
not hold, but a k4. strong is k0 given other k4's." *(owner, 2026-12-02)*. That is a Claim-Boundary Domain
(REQUIREMENTS_v4; SE1/D15). A user of a domain may know three things about it, and nothing of its inside:

- **The vocabulary**: the few words its claims are written in, each with one meaning (a *ticket*, the
  *line*, *served*). If the words will not settle, no claim in them can be tested. They are its own
  nouns and the nouns of the domains it names (*Another domain's value*, below).
- **The ABI**: its public operations, as the C++ declares them: names, parameters, results, and
  what each requires of its caller (a type first, `pre(...)` second; SHAPE-D). A parameter is a
  value, copied in, or a **borrow**: a reference to the caller's own state (`const T&` to read,
  `T&` or a window that may be written, to write) lent for that one call. The domain uses it only
  by the lent name and keeps none of it after the call (not stored, not captured, not given back,
  not by its address), and no two names at one call are one thing. So it isolates as a copy does,
  with no copy: actors and messages get their isolation by copying at each crossing. A written
  borrow is a value in and a new value out. Nothing goes out of the ABI as a reference, pointer,
  view or iterator. Held since 2026-12-13 (*Calls, handles and threads*, which says what holds it
  and what is not yet).
- **The claims**: statements of what holds, said only through the ABI. Three kinds:
  - an **invariant**, true of every value between calls (`invariant()`, in the C++);
  - a **contract** of one operation: what it requires and what it ensures;
  - a **law** between operations, over every value that keeps the invariant: what one gives back
    after another (`serve` after `add` gives the first ticket held; `decode(encode(x)) = x`).
    Users rest mostly on laws.

A claim names what the operations give back, **never a field**. That is what lets the inside
change. Add a field, use a different array, write a faster loop: no user's proof moves, as long as
the claims still hold. For a small domain the laws restate its behaviour through its getters; they
hide the fields, not the behaviour, and that is the ABI's meaning.

**A collection's claims are said of its view.** A domain that holds many things, such as a line of
tickets in a fixed array, has a view: what it holds, in order, as a `List`. Its laws say what each
operation does to that list. `add` leaves the view as the old one with `t` at its end, or
unchanged. `serve`, from `x :: rest`, gives `x` and leaves `rest`. Its order is the list being
`Pairwise (· < ·)`. The prover generates the view and the bridge from the invariant's loop over
neighbours (item 45 (f); `prover/sample/made/line.h`). So a proof works with the lemmas of `List`
and never splits a count: 64 places cost what 8 did.

**Strong means the claims are proved.** A strong domain's claims, and what it owes, are proved of its
code (K0). A claim is not a proof: the claim says what holds, the proof shows it (REQUIREMENTS_v4). A
domain whose claims are not proved can still be used: its claims are then K4s of each domain that
uses it, listed beside what is proved, and the user is strong *given* them. Either way, a user's
proof reads the same: it rests on the claims, not on how they were reached.

**A user's proof sees only the claims.** A proof about a domain sees its own model, and of the
domains it uses only their ABI and claims, never their models. Lean's module system holds this,
with no new trust:
- each model is a `module` whose bodies are not exposed;
- only a domain's own proof says `import all` of its model;
- a user imports the model and the claims, and Lean refuses to unfold a used body ("Expected a
  definition with an exposed body").

So the audit has one line to check: who says `import all`.

*Tried on the strong-coffee example's branch `experiment-claims`, 2026-12-02.* The machine's 20
statements and its claim went through from its three parts' laws alone, at about the same length.
Its earlier proof, which reached inside its parts, is refused by the seal 21 times. Not enough on
its own: `attribute [irreducible]`, which an explicit `simp [f]` still unfolds.

**Superseded, 2026-12-14, by the domain's laws** (issue #7, step 2; the owner, 2026-12-14: "yes,
kotlin is committed", and a Haiku test of the shape, 7 of 7 statements proved). The seal above hides
a used model inside one language's Lean; it cannot let one user's proof stand for a domain written in
another language, which Kotlin being committed asks for. So a user does not import a used domain's
model at all. The prover writes, from the domain's code and its claims and nothing else:
- `gen/D.abi`, D's ABI in neutral words (`MinMax.add(u32) -> void`), and `gen/DLaws.lean`: `D.ABI S`,
  D's operations over a state `S` no user sees, and `D.Laws S`, everything D owes and claims, said of
  that ABI alone;
- `gen/DLawsProof.lean`, that D's model keeps its laws, from D's own proofs (generated and audited);
- each user's model, what it owes and what it claims, over a variable `D_S` with `D.ABI D_S` and
  `D.Laws D_S`: proved once, for every implementation that keeps D's laws, in any language.

The audit's line to check is now: no proof imports both `DLaws` and `DModel`, unless it is D's own.
A claim over every value D's invariant keeps is written `for ( D x : all<D>() )` (the same `all` as
of numbers), so a law is generated from the C++, never written in Lean by hand (SHAPE-C).

**What the claims language reads** (the owner, 2026-12-14: "yes, add arithmetic and template claims
before the batch"): objects of the set's classes, made or over `all<D>()`; loops over `all<T>()` and
`all<T>( a, b )` of unsigned numbers and of `bool` (0 and 1, since 2026-12-15, docs/QUEUE.md item 56,
G13) and over `every_bytes()`; calls of their methods and of the set's
functions; and `HOLDS` of comparisons, `&&`, `||`, `!`, `?:`, `invariant()` and a const method giving
a bool. Of numbers it reads `+ - % &` on one unsigned type of 32 bits or more, as C++ computes them
(modulo 2^w; `%` by a number written out that is not 0, since by 0 C++ is undefined), and refuses a
narrower one (C++ makes it an int first). A claim of a class template is said of one instance, its
parameters written out (`bounded<0, 100, uint32_t>`), or of every instance: `CLAIM_OF_EVERY( name,
( typename T, T A, T B ), ( uint32_t, 0, 100 ) )` is a function template, read for every T whose values
compare and every A and B, and its law is of every instance too (the last is the instance a run small
takes). The name is the owner's (2026-12-14: keep `CLAIM_OF_EVERY`), and a claim of one instance that
one of every instance covers is taken out (bounded_of's range of Tank's). Why (2026-12-14): a law of one instance helps no user of another, and the laws batch left gosh's
CounterWindow, at `bounded<0, 2^62 - 1, uint64_t>`, unable to prove `take_ends` over bounded_of's laws;
`sample/strong/latest.h` is now that user, proved in the narrow check. Of a T it reads only `<=` and
what follows from it (`>=`, `==`, `!=`), as the template's own proof knows nothing more of T.
`prover/claims.py`'s docstring says it in full.

**Another domain's value is opaque, wherever it stands** (REQ19/DOM-5; agreed 2026-12-30; held in
part, and each position below says which part). The owner, 2026-12-30: "domains must allow other domains as
parameters, but reasoning about them it limited to the abi claims. without this this, not complex
domain can be factored. this is a failure in the definition of a strong domain." And, to the six
points below: "yes, write it into STRONG_DOMAINS.md and start the toy". Until then this document had
one rule for a part, another for a local, and for a parameter or a result only a refusal. It is one
rule, and where the value stands does not change it. The points' words are the principal's, approved
by the owner.

1. **One vocabulary.** A domain's vocabulary is its own nouns and the nouns of the domains it names.
   Another domain's value may appear anywhere in it: as a part, as a local, as a parameter, or as a
   result. Wherever it appears it is the same thing: opaque. The domain's code touches it only
   through that domain's ABI, and the domain's proof knows of it only that domain's laws.
2. **Laws in the other's words.** A domain's laws may speak of another domain's value only in that
   domain's own ABI words. "After `apply( s, d )`, `s.equals( target )`" is a law of the one that
   applies; what `equals` means is the other's.
3. **Proved for every state that keeps the laws.** A domain is proved for every state of each domain
   it names that keeps that domain's laws. So no proof of it changes when the inside of one of them
   does.
4. **Lent or given.** A value crossing a boundary is lent for one call or given for good; never
   both, and never kept while lent. A lent value that may change comes back changed only by its own
   domain's operations, so its invariant still holds: nobody has to prove that again.
5. **Over laws alone.** A domain may be written over a domain it does not name, only a set of laws
   it must keep (`sync<S>`, for any `S` that keeps the `state` laws). A set of laws with no code
   is a vocabulary others may fit.
6. **One direction.** Domains name each other in one direction only. A rule spanning two that do
   not name each other is a claim of whichever domain holds both, proved from their laws.

This is of a value of another domain. Two classes of one namespace are one domain, not two: inside
it every member's model is seen (REQ18/DOM-4; `prover/README.md`, *The unit is the domain*).

The one rule, in each position, and what the prover holds of it today:

- **A part** (held since 2026-12-14; REQ18/DOM-4; the owner, 2026-12-14: "a domain should only expose the
  abi to it's container, even if it's contents are another domain. i think this is what you are asking
  and what allows domains to scale inward as well."). A domain held as a part, a field of another, is
  seen by its container through its ABI and laws, never its model, exactly as a used domain is seen by
  its user: the container's state is of each part's state (`Station Water_S Tray_S`), and its invariant
  may ask a part only what the part's ABI answers. So a domain is reasoned about the same way whether it
  is used or contained, and a domain of domains is proved one boundary at a time, inward as well as
  outward. **Which states** (the rule the prover held for a class's own file, said and held everywhere
  since 2026-12-31; queue item 159): a class's model takes one state `U_S` for each domain U that it sees through U's laws and has as a part (a field of U's class), and for each such U that a part it sees by its model (a member of its own domain) takes, however deep; each once, however many parts are of it, in the order of its `uses`; a part's type is of its states in the part's own order, whatever its container's is (`Stock::Vault` has a `Stock::Cellar`, over a keg's state and a water tank's, the two files in opposite orders). A domain it sees through its laws only as a local or a parameter gives its type no state (its definitions are given `U_S` all the same; a member of its domain that calls it hands that state on, and says `uses U` too: `Stock::spare`). That state is carried wherever the class's type or an
  operation of it is named: what it owes, a claim of every one (`all<D>()`) or of one made, its laws,
  and the model of a class of its own domain that has it as a part (`prover/sample/lent`: `Stock::Bay`
  has a `Kegs::Keg`, `Bay Keg_S`; `Stock::Aisle` has a bay, `Aisle Keg_S`, and states laws). A class of another domain that has, as a
  part, a class with laws whose own model is over a state is over that part's state alone, and says
  `uses` of what the text it is read with names (`Yard::Depot` has a `Stock::Rack`, which has a keg:
  `Depot Rack_S`, and in the comparison `Depot (Rack Keg)`); a class with laws that has a part of its
  own domain with none (Aisle, its Bay) is not usable from outside, as its text names that part. An
  exchange whose ends are such classes is an exchange of every such state, and what is claimed of it
  is owed of every one that keeps U's laws (`Stock::Asker` and `Stock::Teller`, each with a bay,
  `def asker {Keg_S : Type} [Keg.ABI Keg_S] : Network.End (Asker Keg_S)`). So too through
  a codec of the ends' own domain (`Stock::Slip`: each wire end reads datagrams through it, of every
  such state). Each end has its own state of U, with its own operations
  and laws: two programs, related by nothing but what they send. Not yet: such ends over
  Strong::Frames (refused, saying so).
- **A local, or a call of another domain's function** (held; a constraint since 2026-12-30). A user
  reasons from the used domain's laws alone, and one that states no laws is refused
  (`prover/README.md`, *The unit is the domain*). A domain with laws keeps them over every state of
  what it uses that keeps its laws (point 3; `gen/DLawsOwed.lean`), never over its model.
- **A parameter or a result.** Held: a `const T&` of a value of a proved class, lent for one call
  and read as the value (since 2026-12-13, *The ABI is a borrow*); a value handed in by value, the
  method owed only for values that keep that class's invariant; and, of another domain's class, a
  proof that sees its laws alone, as for a local. Agreed 2026-12-30 (queue item 158; the toy,
  strong-coffee's stage 8, 2026-12-30), and of it:
  - **held since 2026-12-30** (`prover/sample/lent`, and the red cases of `prover/test_prooc.py`
    that say REQ19/DOM-5): the laws of a domain whose ABI is lent another domain's value, as a
    parameter (points 2 and 3). They are over that domain's state too (`class ABI (S) (D_S)`), say
    of its value only its ABI's words, and are kept over every state of it that keeps its laws
    (`holds`, lent a keg to read; `serves`, its user, proved from the laws of both). Seen refused: a
    proof of either that imports the keg's model; a law that names the keg's field; the keg kept by
    a reference. **Not yet held**: a value of another domain given, as a result, or taken by a
    constructor; one of a member of the domain's own; a class template so lent. Each is refused,
    saying so;
  - **held since 2026-12-30** (the same samples): a `T&` of a value of a proved class, lent to be
    changed (point 4). It is changed only by its own class's public methods, each a statement of its
    own, or lent on to a function of the set, a statement of its own; what comes back is a new value
    beside the result, and the domain owes one statement, that it keeps that class's invariant,
    proved by that class's laws (`pull`, and `pair`, which lends its keg on to `pull` twice and is
    proved from Tap's laws of what the keg answers after). Seen refused: the keg assigned whole, its
    address taken, a draw whose precondition is not shown, a proof of `pair` that imports `pull`'s
    model. **Not yet held**: such a value lent on inside a loop or a branch of more than one
    statement, or to a method of another class; one whose function may throw (also queue item 45's
    (l));
  - **not yet held** (queue item 158): a domain written over a set of laws with no code (point 5).
    Its seed is held: a claim of every instance of a template (`CLAIM_OF_EVERY`, above) reads of a
    `T` only `<=`, and a user's proof is already made for every state that keeps the used domain's
    laws. No C++ says "any `S` that keeps these laws" yet. A first build (a class of words with no
    body, a function template read where `S` is that class, a class fitting by a proof from its own
    laws) was broken twice in independent review (2026-12-31) and is not on main: both times C++
    bound a call in the template, or the call of the template, at the fitting class to something
    other than what was read at the laws' class (an overload, a specialization, a word's type equal
    in width and not in C++), so a false claim was PROVED;
  - **held since 2026-12-30**: a refusal that says so of two domains that name each other (point 6;
    `prove.sh`: "Keg and holds name each other", in either order). An exchange across two domains
    is refused. A call that comes back into a domain is refused by point 6 until the handle is
    built (*Calls, handles and threads*; queue item 53).

**What is in a domain's laws** (the batch, 2026-12-14). A domain that uses another inside, as a local
or a part, has laws all the same: its ABI is over its own state alone, and in `DInstance` its model is
plugged in over the models of what it uses, which keep their laws (`DLawsProof` takes each one's).
Its laws hold only what is said of D alone: a claim that names another member of its domain (Jar's, of
`{Jar, fits}`) is a claim of the set, proved of the models (`DClaimsProof`), and not one of D's laws.
That a domain's laws may speak of another domain's value, in that domain's ABI words (point 2), was
agreed on 2026-12-30 and is held since then for a value it is lent as a parameter
(`prover/sample/lent`; queue item 158 for the rest): until 2026-12-30 this paragraph said only "has
no laws yet", with no design and no queue item.
A view of its own bytes lent for one call (Mark's `data()`) is an operation of the ABI
(`data : S → Vector (BitVec 8) N`), and an invariant that reads only lent arrays is a law (`Inv_is`),
so Keeper and Opener copy from Mark through its laws, not its model.

**A precondition is a law** (the batch, 2026-12-14). Each `NAME_pre` is stated as
`NAME_pre_is : NAME_pre ↔ condition`, the condition over the call's arguments and the ABI's own
operations. A precondition may call a getter (a const method of the class that takes nothing and is
`return value;` alone), read as that value, and in the law as what the ABI's getter gives; a
precondition that reads the state any other way is refused, so it is written with getters first
(Water's `take` reads `level()`, Tray's `add` reads `room()`, Bounds' `least` and `greatest` read a
new public `any()`, which changes Bounds' ABI).

**What a method does is a law, where the getters can say it** (2026-12-14). For a method that changes the
state and is a sequence of `field = value;` alone, each getter gets a law `after_M_G`: after M, G gives
its value with M's assignments put in, each field read written as what a getter gave before
(`after_add_held`: after Tray's `add( n )`, `held()` gives what it gave plus n). A getter whose value
after would read a field no getter gives alone gets none, and so does a method with a branch, a call
or a loop. These laws are what a container needs to keep an invariant that spans what a part's getter
gives (Station's `tray.held() == shots * DRIP`).

*Not yet merged* (branch `laws-spike`, issue #7): `prover/laws.py` and the writers; samples in
`prover/sample/hello-laws/` (MinMax and spread, max and max3).

**Versions follow the claims.** With the ABI unchanged, a claim added or made stronger is a patch:
no user's proof can break. A claim weakened or removed, or the ABI changed, is breaking.

**Not yet held:**
- Claims are claims and proofs are proofs, but a domain's laws are still stated inside its proof
  file (`proofs/DProof.lean`), beside their proofs. They belong in a claims file of their own, which
  the proof file proves and a user imports, so that a user reads claims and never a proof.
- The claims are written in Lean by hand. A C++ `CLAIM( name ) { HOLDS( ... ); }` speaks only of
  values it makes, not of every value that keeps the invariant. It would need
  `for ( T x : every<T>() )`, read as such, and the prover would generate the laws' statements from
  it.
- The prover does not yet generate models as modules (queue item 46).

## Design, test, prove: where each claim is held

Every claim about the program is held one of three ways. The work is moving claims leftward.

| Held by | What it is | What it can hold | In gosh |
| ------- | ---------- | ---------------- | ------- |
| **Design** | A type, a place, or a lint rule that makes the claim impossible to break, or unnecessary to say | Things true of the whole program, by its form | `private`; a `bounded` number; a `Datagram` in place of a pointer and a length; a head that keeps positions, not pointers |
| **Proof** | A statement derived from the code, shown for every input, audited | What one class does: no memory error, every loop ends, the invariant holds, and what a claims file says | the six domains; `StunAnswer.claims.cpp`, `MeetupHeader.claims.cpp` |
| **Test** | A run, on the inputs tried | Only what nothing else can reach yet, and whether the other two instruments work | weak code and its fuzzers; speed; the generator's reading, compared with the running C++; the red cases |

Prefer them in that order. A claim held by design costs every later proof nothing. A proof costs
once per class. A test is paid for on every change and still says nothing of the input not tried:
"'does not move' is not provably testable, almost nothing interesting is ... at run time"
*(owner, 2026-11-19)*.

**The working rule:** "whenever you feel nervous 'i should test this' think 'i should prove this'
and what makes reasoning about proving this cleaner" *(owner, 2026-11-19)*. In practice it is a
loop, and the proof is the part that pushes back:

1. Say the worry as a statement over every input. A claims file is the form: C++ that compiles and
   could never be run (`for ( auto& b : every_bytes() )`), with `HOLDS( ... )` where a test would
   assert.
2. Try to prove it.
3. What blocks the proof is a finding about the design, not about the prover. Reshape the code
   until the statement is easy: move the foreign thing to an edge, make a number a type, split a
   method, keep positions instead of pointers.
4. Prove it, then break the code on purpose and watch the proof fail.
5. Whatever is still only tested, say so, at the head of the claims file and on the map.

Four times this happened here, each in `FINDINGS.md`:

- **The STUN reader.** Its result was a socket address written through a reference. Reshaped as a
  class keeping its own numbers, with an edge that makes the address. The prover was not taught
  socket structs.
- **The counter.** A replay counter had a class and a proof of its own. Made a `bounded` number, the
  class and the proof were deleted, and an assumption about the caller became a type.
- **The window.** A pointer and a length became `subarray`. Its first shape tested its count at run
  time; the owner removed the test, and what it expects is held by the lint.
- **The meetup's head.** Five `if`s in a row gave the proof 32 paths and it ran out of steps. Two
  small methods, each proved in three lines, and the rest took four seconds. The code a proof finds
  easy is code a person finds easy, for the same reason.

**What a test is still for:** weak code, until it is made strong; the system; speed; and the
instruments themselves. The generator's reading of C++ is not proved, so it is compared with the
compiled class on the same inputs. Every proof is broken and seen to fail; every lint rule is seen
to refuse; the audit is fed proofs made to cheat. A check that has never been seen to say no has
not been seen to work (SE1/U3).

## What a proof rests on: its K4s, and who may change or view

A proof is a statement about a text, and it holds only under falsehoods chosen knowingly: K4s
([SE1/U4](https://github.com/wmacevoy/software-engineering/blob/v1.9/guide/02-unknowing.md#u4)),
each a place the proof is load-bearing, and each named with what breaks when it comes due. "These
are the K4's. 'change or view' --- that is a security principle. This belongs in the idea of
proof." *(owner, 2026-11-21)*

**The environment** is everything a proof rests on and does not prove:

- the hardware and its firmware (and its faults: a bit that flips);
- the kernel and its drivers;
- the loader and the runtime, which run before `main` and touch everything;
- every library the program links against;
- the program's own unproved code, other threads among it: it shares the process, and it is
  assumed safe (no memory error, it ends, it touches nothing of what calls it beyond what it is
  lent), checked by other means: tests, fuzzers, sanitizers, review;
- the tools that built it: the compiler, the assembler, the linker;
- **anyone with the rights to change or view the program or its memory, before it runs or while it
  does**: a person or process that can write the binary, set its environment (`LD_PRELOAD`), attach
  a debugger, read or write `/proc/<pid>/mem`, or is root;
- and the method's own: the prover's reading of the C++ (compared with the running class, not
  proved), `claims.py`'s reading of a claims file (run at small bounds, not proved), the hand-read
  primitives (`subarray.h`, `fixed`, `caller.h`, the byte view), Lean's kernel and three axioms.

**Unsafe: what the program around a domain may not do** *(owner, 2026-12-18; QUEUE 103)*. Each of
these makes a proved domain unsafe, whatever its proof says; a program that does one has no claim of
that domain:

- **Code injected into a domain.** A specialization of a domain's template, or of a member of one,
  written outside the domain (`template <> bool kept_of<uint32_t, 0, 100>::least() ...` in another
  header): C++ runs it in place of the text that was proved. "this is injecting code into the domain
  --- that must be unsafe and should be listed as so" *(owner, 2026-12-18)*. The prover refuses one
  it sees (where the domain's file or a claims file sees it, QUEUE 98); one in a header the domain's
  file does not include is not seen, and is unsafe, not trusted.
- **An antagonistic build.** The build is assumed not antagonistic: it compiles the files as they
  were read, and no definition, header, include path or flag changes what the text read means
  (redefining `int32_t`, a `-D` of a name the text tests). "The compiling also must be constrained:
  redefining what int32_t means has the same effect. security model is assuming there is no
  antagonistic build; it can always be made unsafe." *(owner, 2026-12-18)*. This is a line of the
  environment above (the tools that built it, and who may change the program before it runs). The
  prover's checks of the compiler's macros and the target's widths stay: they catch a build that
  differs by accident, not one that differs on purpose.
- **An assert in a domain.** `assert` is not a check a domain may rest on: a build with `NDEBUG`
  compiles it away, and what followed it rested on a test no longer made. A domain says what it
  needs with `pre( ... )`, or tests it and throws (`THROWS`); the prover refuses `assert` in a
  proved class and in its claims, however it is spelled.

Input is not on the list. Bytes that come in through the program's interfaces are what the proofs
are about: every input, from anyone. What is assumed is that nothing reaches the state *around*
those interfaces.

**Hidden inputs are on the boundary, not holes in it.** What a method depends on beyond its
parameters and its own state crosses at a place this list already names, and is a K4 stated
there, plainly: open and close (between them a window's bytes are there and stay: whoever makes
one keeps it), retain and recall (a context is retained by a caller: `retain.hpp`), and each
system or library call (that it does what it says). None is a gap in reasoning about a domain
alone; each is a line in the claim. So a program's whole claim names its boundary: gosh is
*strong, assuming ssh and mosh's core are strong*. "hidden inputs as plainly stated k4's. This
handles open/close, retain/recall, and system/library calls as part of the assumption boundary.
for gosh: strong assuming ssh and core are strong." *(owner, 2026-11-21)*

**Change or view.** That is the access-control question, and it is the same line as the proof's:

- **Change** is integrity. A proof is about the state as the class's own methods leave it. Anyone
  who can change that state from outside makes every statement about it void. So who may change
  the process is the proof's boundary.
- **View** is confidentiality, and a proof says nothing about it at all. A key held by a proved
  class is proved used rightly, and is no secret from a debugger, a core dump, or root. Proving
  code does not hide its state.

So the two kinds of work meet: **shrinking who may change or view the process is shrinking the
proof's K4s.** Running a part as its own user, refusing to be traced or dumped, and holding a key
in a process apart are security measures and they are proof measures, for the same reason.

**A cipher's bytes (queue item 56, G4).** The cipher is taken as perfect in the trusted part
(`Strong::Cipher` in `prover/trusted/term.h`, an opaque handle that seals and opens a term). Its
limit, a cipher that seals bytes in place in a lent window, was decided by the owner, 2026-12-14
("yes to G4 as recommended", on 91973cf), in two halves:

1. the body stays a term at the model's line: the trusted part does not become bytes all the way
   down (`PROPOSAL_protocol-claims.md`, refused);
2. a program whose cipher seals bytes in place gives `Strong::Term` and `Strong::Cipher` bodies of
   its own over its windows, read by a person.

**Half 2 superseded, 2026-12-15, by the owner** ("yes, adopt it with the Codex review", of the
spike `docs/spikes/2026-12-15-cipher-bytes.md`). The reason, new since G4: the lines that turn a
term into bytes in a window are not particular to one protocol, so they can be written and read
once, as one generic trusted piece, `Strong::Frames` (`prover/trusted/frames.h`), with its meaning
and theorem in `prover/Frames.lean` (`Frames.reach`, `Frames.is`, `Frames.framed_reach`); and a
fault of framing that no claim of terms sees (a misframing sender) becomes a proof that fails. An
end over the wrapper never touches a frame's bytes, so it is read as any end of terms; the rule, an
end's bytes only through `Strong::Frames`, is held by `exchange.py` and the lint
(`rules/through_frames.py`). Per adopter, a person reads only the binding of a cipher library, once
per library. The K4 it adds, the cipher's delivery and confidentiality for one key and session, is
stated at the head of `Frames.lean`. Reviewed before merge: `docs/reviews/2026-12-15-codex-frames.md`.
Changed the same day, on three defects an adopter's spec side found: the payload's codec is a
parameter (the adopter's plaintext layout, a domain proved to keep the codec's laws), Frames keeps
no copy of the plaintext (it seals in and opens into the caller's window, wiping what it opened: the
owner's rule of 2026-12-07, a pointer, not a copy), and it refuses a step it cannot finish by
returning, the end as it was, rather than ending the process; reviewed again by Codex (same file).
Half 1 stands; half 2 still holds of a program that does not use `Strong::Frames` (term.h's comment
says so).

## Calls, handles and threads: the design, not yet held (queue item 53)

Today a strong method calls only its own class's methods and the public const methods of another
proved class's value it is handed, and the prover refuses a pointer or reference anywhere (byte
windows, which are hand-read primitives, aside); so nothing a strong domain calls can reach back
into it. This section is the design for what comes next, agreed with the owner
on 2026-11-22. Nothing in it is checked yet; where the lint holds part of it, that is said.

**A domain is not a class** (SHAPE-B): it is a set of classes, functions and state, the simplest
one class or one function. Its invariant is over all of that state, and its parts are read
together, as one text. Since 2026-12-30 the prover's unit is the domain, a namespace: each member's
Lean runs where only the domain, the laws of what it uses and the prover's library are
(`prover/README.md`, *The unit is the domain*). What each member owes is still stated one class or
function at a time; one invariant across several is design. A domain has two sides, and each has one rule.

- **The ABI is a borrow.** "the abi callers can pass in references to their state, but that must
  be ephemeral, none is kept" *(owner, 2026-11-22)*. A caller may lend references to its own state
  for the length of one call; the domain uses them only through the lent names and keeps none.
  Actors and event-driven designs get isolation from a boundary only messages cross, each a copy;
  a borrow gives the same isolation for reasoning with no copy: nothing kept after the call (for a message:
  nothing shared once sent), and nothing lent for writing has a second name during it (nobody
  changes a message while it is read). The second is the lint's one-name rule, held today.
  **Held since 2026-12-13** (branch `batch-borrow`, queue item 45's (l)), at a domain's ABI, by the
  prover's reader (`prover/README.md`, *The ABI is a borrow*): a `const T&` (a number, or a value of
  a proved class), a `T&` of a number, and a window that may be written are read as parameters lent
  for one call; each is used by its own name only, and a reference kept (a field, a local reference,
  a lambda, given back), its address, a `const_cast`, a cast of it to a pointer or another
  reference, `&&`, and a window by `T&` are each refused, saying why; the lint's one-name rule
  covers the written window too. A `T&` and a written window are a value in and a new value out:
  the model gives each back beside the result, and the comparison with the C++ checks what each is
  left. Since 2026-12-30 (REQ19/DOM-5; `prover/sample/lent`): a `T&` of a value of a proved class,
  changed only by its own class's public methods, and a call from proved code of a function of
  the set that is lent one, a statement of its own (the write back at a proved caller). Not yet,
  each refused saying so: the write back of a number or a window, or in a loop or a branch of
  more than one statement (queue item 45's (l)). The toy, strong-coffee,
  shows it first (its stage `6-borrow`: the copies across the ABI counted before and after).
- **The implementation is opaque: a handle only the domain opens.** "domain imp is opaque outside
  domain; so the domain must unhide itself --- this leaves room for globals, thread-locals and
  retained values, but only the domain can unwrap it, and at that point know if it is an alias
  (which is required to be allowed)." *(owner, 2026-11-22)*. Every open has two outcomes, and the
  domain's code handles both: **fresh** (its state, the invariant holding) or **already open**
  (the instance is open further up the stack, is another argument of this call, or is open on
  another thread; the fact, and no access). It is domain-driven design's rule that another
aggregate is referred to only by its identity, made a type and given the alias check. A call that comes back into a domain lands in
  *already open* and cannot see its state half-made, so the invariant need hold only where the
  domain is entered and left; and `x.merge( x )` is a case the domain gives a meaning, proved like
  any other input. It is not a trap: a flag that aborts is a run-time test standing in for a
  proof, and *already open* is part of the meaning. It costs a bit per instance and a branch per
  open.

**No cycles through the ABI** is the property: no domain is used again while one of its calls
runs, or a reference lent as "fill in here" could come back to its owner as another "fill in
here", an alias across frames that no single call site shows. The handle holds it locally, so
nothing is proved about the call graph. Recursion inside an implementation is not such a cycle:
"recursion is ok, it is the same restriction as a method call: there is no gaurantee it will
complete or be an out of memory error: this must be a k4, the machine has enough resources to
execute." *(owner, 2026-11-22)*. Enough memory and stack joins the environment's K4s.

**Two kinds: strong, and assumed safe.** "the only way to reason about it is assume code is
either safe or strong. i think we are down to two categories again, the not-strong code is assumed
safe: clear k4, checked by other means." *(owner, 2026-11-22)*. A middle tier, safe code proved
at a cheaper rank, was considered and dropped: for code with state, memory safety rests on the
invariant, so proving safe is most of proving strong, and the expensive part, isolation, both need.
So code that is not strong (weak code, libraries, system calls) is **assumed safe**: it commits no
memory error, ends, and touches nothing of its caller's beyond what it is lent. That is a K4, and
it is checked by other means: tests, fuzzers, sanitizers, review, a language that holds it, a
run-time check that ends the process. A strong domain calls it and stays strong when the call
lends and keeps nothing, and the result is taken as input (strong code already holds for every
input). And **safe code can only carry opaque structure:** "never move, clone,
read, or write" *(owner, 2026-11-22)*. A handle, or anything else it is lent without being shown,
it passes on by reference. The type holds this: copy and move deleted, nothing public, the domain
its only friend. A handle that never moves has its address as its identity, so two opens of one
instance are always seen as one. Where a handle is kept (a global, a thread-local, a retained
context, a callback), how long it lives is open and close, a K4.

**Threads: as if single-threaded.** "the rules allow multiple threads generally, but the reasoning
for non volatile references must be as-if single threaded." and "strong code can run/have
threads, but must call thread safe methods (marked with explicitly volatile args), or call
isolated work." *(owner, 2026-11-22)*. A lender guarantees that no other thread touches what it
lent while the call runs, as it guarantees no second name; that is the C++ memory model's own
bargain (a program without data races behaves as if its threads took turns), made an obligation
on callers, so every proof stays single-threaded. Strong code reaches another thread only by:

- **a thread-safe method,** marked by explicitly `volatile` arguments, so the declaration says
  what other threads may touch. Inside it each read of a volatile argument is an input, any value
  of its type, as a callee's result is;
- **isolated work:** a thread handed only what is its alone, which shares nothing.

A handle two threads can reach opens by an atomic test-and-set, acquire on open and release on
close, so the open is also where the state passes between threads; *already open* on another
thread takes the same branch and does not wait (whether a wait ends is liveness, a K4). A handle
that never crosses threads keeps a plain bit. A volatile reference to something outside the
program, a device register, is a hidden input at the boundary. Today the lint's one owner refuses
a thread started beside state every thread shares, and says each other start, so that a person
reads that what each thread is handed is its alone.

**What is not built**, and where it is queued: of the borrow, the write back at a proved caller of a
number or a window lent for writing (queue item 45's (l): the rest of it held since 2026-12-13, and a
`T&` of a value of a proved class since 2026-12-30);
calls that may change another domain or come back, the handle
and its open, and the `volatile` mark (queue item 53). Until 2026-12-13 none of it was queued, so
this section read as held three weeks after it was agreed. Since 2026-12-30 (*Another domain's
value*, points 4 and 6; REQ19/DOM-5): a call that changes another domain's value it is lent does not
wait for the handle, since the value comes back changed only by its own domain's operations (held
since 2026-12-30 for a value lent as a `T&` parameter, `prover/sample/lent`; queue item 158); and
domains name each other in one direction only, so a call that comes
back is refused until the handle is built (queue item 53).

## How the prover grows

The prover was not designed and then used. Each step was pulled by one class that could not be
proved without it.

| What was tried | What it pulled into the prover | What it pulled out of the subject |
| -------------- | ------------------------------ | --------------------------------- |
| Two toy classes | a class read by Clang, one statement owed, an audit | |
| gosh's STUN reader, written again by hand | loops with a bound as a hint, a byte view, the invariant in the C++ | the reader wants bytes as one value and its result as its own state |
| The owner: no model by hand | a class read from the subject's own file, where it stands | |
| The STUN reader itself | functions as well as classes | the reader reshaped, with an edge |
| What a caller owes | `pre(...)` read; calls between proved classes | the counter as a type (`bounded`) |
| Weak code must get in somehow | `_checked` ways in, proved to test before they take | `src/strong/`; every crossing listed |
| A proof assumed things of its callers | a lint, between the compiler and the proofs | 36 calls changed; 4 globals gone; the session a context |
| Bytes as a pointer and a length | a window read as the byte view | `subarray`, `Datagram` |
| "auditable ... by a regular programmer" | claims files: C++ read as statements | a fuzzer's two claims proved |
| The prover too big to reason about | itself, taken apart: a reader, a tree, writers | |

What stayed the same through every step, and is the method:

- **Refuse by default.** The prover reads a small subset of C++ and refuses the rest, with the
  line. A construct it has not been taught is never guessed at.
- **At each refusal, decide who moves.** If the construct is someone else's model or hard to read
  rightly, the subject is reshaped (SHAPE-F). If it is ordinary C++ a programmer would write anyway
  and reshaping would make the code worse, the subset grows by that one construct.
- **Each thing the prover learns comes with a class of the prover's own that uses it,** a refusal
  for what is just outside it, and a way of breaking it that is seen to fail. The subject's
  classes are not the prover's tests.
- **What it writes is committed and compared.** `prover/judge.sh` proves the prover's own classes
  and fails on one changed byte of output. That is what let five agents take it apart without
  changing what it writes; on its first run it found the committed output was already stale.
- **What is trusted shrinks.** One part asks Clang and refuses; what it read is plain data; the
  writers hold no cursor. The question "did it read rightly?" has one place to be asked.
- **The prover is weak code, and says so.** Its reading is tested, not proved, and that is on the
  list of assumptions. It is held to the shape it enforces where it can be: parts that each answer
  for one thing, with data between them.
- **A lint rule grows the same way:** it first only lists, over the whole subject, so the size of
  the change is known; the subject is migrated; then it refuses.

## Guidelines

For a person or an agent making part of a program strong. Each has its reason; where a reason
does not hold, say so.

**Choosing what to make strong**

1. Start from the map of where bytes and calls come in, nearest the stranger first. That is where
   a flaw costs most.
2. Take one small thing with a rule: a parser, a counter, a table. Not a subsystem.
3. Leave what is someone else's weak, by decision, and write it on the list.

**Shaping a domain**

4. Write the invariant first, as code in the domain (in its class, where it is one). If you cannot
   say what is always true, there is nothing to prove yet. A comment or a requirement is not an invariant.
5. Keep numbers and positions, not pointers. "Inside the datagram" is then a comparison.
6. Take what a call reads by value or by `const T&`, bytes as a window, and what it writes by `T&` (a
   number) or a window that may be written: each lent for the call and kept by no one (held since
   2026-12-13). Give nothing out that points in.
7. Put the socket, the clock, the environment and the library's types in an edge beside the class,
   a few lines long, so it can be read.
8. Use unsigned arithmetic where a value can overflow; signed overflow has no meaning to prove.
9. Prefer small methods with one decision each. A proof walks every path, and so does a reader.

**Crossing**

10. Say what a method expects as a type. Use `pre(...)` only for what relates two arguments, or an
    argument to the object.
11. Weak code calls the ABI, which says no `pre`; what it hands in that must be tested, it makes by
    the type's `checked`, once. Every crossing is listed.
12. What may throw says `THROWS( E )`, and everything else `noexcept`. An exception allocates
    nothing. Weak code catches what it can be given; proved code is proved never to throw what it
    does not declare. Never `assert` in a domain: a build with `NDEBUG`
    compiles it away (refused since 2026-12-18).

**Proving**

13. Write the claims file before the proof. It is what a person will read.
14. In a loop that changes an object the next round sees, end the loop with a `HOLDS` of what is
    carried from round to round.
15. Never write the model or the statement by hand, and never edit what is generated.
16. No proof by compiled code. It is shorter, and it can be swapped.
17. A proof file is a program. Do not check a stranger's outside a sandbox.

**When the proof is hard**

18. Change the C++ first. Ask what would make the statement obvious to a programmer.
19. Change the prover second, by one construct, with its sample, its refusal and its break.
20. If neither is right today, leave the code weak and say so. Do not write a test and call the
    matter closed.

**Testing what remains**

21. Call a test a test. Say at the head of a claims file what is still only tested.
22. Watch every instrument refuse once: each proof, each lint rule, the audit, the check's start.
23. Keep a fuzzer until every claim it makes is proved, then say which claims are left to it.

24. While working, check only the domain in hand (`tools/check.sh DOMAIN` here; `--lite PART`
    in gosh), and leave out a test of what is proved, marked as such where it stands. A merge and
    CI are held to the whole check, which runs those tests too: a proof rests on the prover's
    reading, and that is only tested. (Here, since 2026-12-13, a merge of the prover is held to
    the narrow check, `tools/check.sh --narrow NAME...`: every sample read again with no Lean, the
    suite's cases with no Lean, and the proofs and red cases of what changed; the full check runs
    when gosh moves its prover pin: the owner, "yes, narrow check per merge, full at pin moves".)

**Growing the prover**

25. Run the judge before and after any change to the prover. A changed byte is a decision to make.
26. Do not edit the prover while its suite runs.
27. When a part cannot be held in one reading, take it apart, judged by bytes, changing nothing it
    writes or refuses.
28. A fault found and not fixed is written in the queue the same day.

**Working with agents**

29. Give an agent the exact shape, what must not change, and a judge it can run. The cheaper the
    agent, the more exact the brief.
30. Trust nothing an agent returns: run the judge again yourself.
31. Change the subject on a branch of its own, which passes the subject's own check before
    anything is proved of it.

**Saying what is shown**

32. "Proved" names the text, the statement and the assumptions, every time.
33. Every domain tried ends in a finding: what it suggests about the subject's shape, what it
    cost, and what is not shown.
34. The lists the check prints (crossings, shared state, things assumed) are the work left. They
    should shrink; if one grows, say why.

**Learned from gosh's meetup messages** (2026-11-21: REGISTER, TIME, REGISTERED and PASS, each
read where the cipher left it, in gosh `strong/main` 5091dc7 and 7330cf7)

35. When a text has one length, make the length its type (`fixed<N, Of>`), read only at indices
    written out below N. The reader then has no case on the length and no read to prove; the
    proofs of TIME and REGISTER lost their length cases, and REGISTERED's proved on the first try.
36. Find the length once, where the window is made, for every kind (gosh: `Unsealed<T>::read`
    takes N from the reader's own signature). That one line is now trusted, not proved: list it,
    as the edge it is, rather than leave a check in every reader.
37. Tag a window with the class that reads it (`Opened<Register>`), so that the compiler keeps
    one kind's text from another's. The proofs read every window alike, so the tag costs nothing
    to prove.
38. Read bytes where they lie; let one owner keep what an edge gave back, and copy only into
    what is sent on. The owner: "for performance it is crucial that data is not copied just
    because." A copy made to fit a type or a rule is a sign the boundary is in the wrong place.
39. Keep only what the caller needs (a family, a length), not the bytes. A reader that keeps
    numbers proves in a few lines; what the caller compares, it compares in place.
40. Break a construct in a red case, not one spelling of its argument: a case that looked for
    `CounterChecked( counter )` failed when a correct change passed `opened->counter()`.

**Where things stand**

41. The approach and the prover live here; a program's proofs live in the program, beside the
    classes they prove, and run in its own check (gosh, since 2026-11-21: `tools/proofs.sh`).
    This project's check runs that program's proofs by this prover, so that a change here is seen
    on a real program before the program takes it.
42. Name a proof's K4s by who may change or view the program's state, and treat shrinking that set
    as security work: it is the same set. A proof holds against what can change the state only
    through the class; it says nothing of who can view it.

**A domain of domains**

Since 2026-11-25 a domain may have other domains as parts: a field whose type is another proved
class, made in the constructor's list and changed by that part's own methods alone, never copied
or handed on (`prover/README.md`, *A part*). The owner: "the two most important limitations is
not reasoning between several classes. this can be a single class with a has-a relation to the
classes in question" (2026-11-24). The worked example is strong-coffee
(https://github.com/wmacevoy/strong-coffee), whose branch `6-parts` is a coffee machine that has a
credit, a pod rack and a water tank.

43. When a rule spans several domains, give it a home: a domain that has them as parts. Left in
    the weak code that calls them, the rule is not proved, and every part still is: in
    strong-coffee's `5-strong`, the edge could forget to take the pod on a sale, and all four
    domains stayed proved.
44. Keep each part ignorant of the whole. A part is proved alone and knows nothing of the domain
    that has it; that it keeps its own rule is taken from its proof, not proved again. The domain
    that has it proves only what is its own: the rule that spans the parts, and its invariant,
    which comes after each part's (strong-coffee's machine: the credit and the change not yet given
    back are at most 10.00 together).
45. A part's methods that change it are statements, so their answers cannot steer the domain. Ask
    the part first, by its const methods, then change it: strong-coffee's machine tests
    `rack.podsIn_checked( slot ) == 0` before it calls `rack.take_checked( slot )`.

## Five likely changes, and where each lands

Written after three days of changes, not before any (see below).

1. **A wire format gains a field or a kind.** The strong class, its invariant, and its claims file.
   The weak edge changes only where it copies bytes out; the compile-time comparison of the
   numbers said twice fails until both agree. As hoped.
2. **A new source of bytes** (another socket). A weak edge makes a `Datagram`, and the check's list
   of crossings grows by a line. No proof changes. As hoped.
3. **gosh starts a thread.** The lint refuses while anything writable is shared, and 85 such
   things are listed today, all in tests, fuzzers and the test library. They go first. This is the shape's
   price: a rule held of the whole program is paid for by the whole program. Strong code itself may
   run threads by the design (*Calls, handles and threads*): reaching another thread only through a
   method whose `volatile` arguments say so, or by isolated work.
4. **A domain needs floating point,** or a library's container (`Registrations` keeps a map).
   Awkward. The prover reads neither. The class is reshaped to arrays and whole numbers, or the
   prover grows, or the class stays weak. The shape has no answer but those three.
5. **A strong domain must call another, or be handed its own kind.** Calls that say `pre` are
   read. One that keeps another as a part is proved, since 2026-11-25 (*A domain of domains*): the
   rule between them lands in the domain that has them, and each part is unchanged. A method
   taking a value of its own class crashes the generator today (queue item 33). The subset is the
   limit, and the limit is found by trying. One that takes or gives another domain's value sees it
   through that domain's ABI and laws, as a part is seen (*Another domain's value*; REQ19/DOM-5): its
   own laws, and a value lent to be changed, are held since 2026-12-30 for a value lent as a
   parameter (`prover/sample/lent`); a value given, and a domain over a set of laws with no code,
   are not yet held (queue item 158). A call that may come back waits for the handle (*Calls, handles and threads*; queue item 53).

## Tells

Signs the name is being used without its purpose.

- A class under `src/strong/` whose `invariant()` says nothing its callers rely on.
- A `_checked` test that a datagram from outside can make fail.
- A claims file whose `HOLDS` restates the method's body.
- A model written by hand "for now".
- The prover taught a socket struct so the subject need not change.
- "Proved" with no statement beside it.
- The list of trusted files under `src/strong/` growing (two today: `caller.h`, `subarray.h`).
- A lint rule that lists and never refuses, and a list that does not shrink.
- A test kept because the proof was hard, and not called a test.
- A strong class nobody weak calls: proved, and guarding nothing.

## How this was checked, and what would show it wrong

- **Run:** the check (`tools/check.sh`: six domains of gosh proved, 22 ways of breaking them each
  seen to fail), the prover's suite (160 cases), its judge (16 classes, output unchanged). gosh's
  own check passes on the branch the proofs read.
- **Not done, and SE1/D14 asks for it:** no rival shape was written by someone who had not seen
  this one. The five changes were written afterward, so they predict nothing yet; the next real
  change is the first that can be tagged against them. `ALTERNATIVES.md` sets this shape beside ten
  other ways to hold a design by proof; it is by the same agent, so it is not that rival.
- **Not shown:** that any of this is what gosh releases (the branch is not merged); that the
  generator reads C++ rightly beyond where the comparison reaches; that a claims file is read
  rightly (nothing can run one to compare); that the cost of a domain falls as the prover grows
  (it was not measured); that the shape holds for a second subject, a second owner, or a second
  family of agents.
- **Wrong if:** a flaw is found in a strong class inside what its statement covers; reshaping for
  proof makes gosh slower or harder for its owner to read; the lists stop shrinking; or the prover
  grows faster than what it proves, so that what must be trusted got larger, not smaller.
