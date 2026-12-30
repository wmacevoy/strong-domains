# Requirements — v19

What must be observably true, and what is not being built. Changes only with the client; a change in
meaning is a new version (`REQUIREMENTS_v20.md`); a spelling or lint fix is not. See
[SE1/R1–R11](https://github.com/wmacevoy/software-engineering/blob/v1.9/guide/04-requirements.md).

Client: Warren MacEvoy, who is also the owner of gosh and of oopc · Date sent: 2026-11-18; v2, 2026-11-21; v3, 2026-12-03; v4, 2026-12-03; v5, 2026-12-04; v6, 2026-12-06; v7, 2026-12-06; v8, 2026-12-11; v9, 2026-12-13; v10, 2026-12-13; v11, 2026-12-14; v12, 2026-12-14; v13, 2026-12-16; v14, 2026-12-18; v15, 2026-12-30; v16, 2026-12-30; v17, 2026-12-30; v18, 2026-12-30; v19, 2026-12-30 ·
*Tell us what is wrong with it.*

**v19 (2026-12-30)** *(not yet read back to the owner)* DOM-5, new, says what a domain may see of
another domain's value: the same wherever the value stands in it, as a part, a local, a parameter or
a result. The owner, 2026-12-30, verbatim: "domains must allow other domains as parameters, but
reasoning about them it limited to the abi claims. without this this, not complex domain can be
factored. this is a failure in the definition of a strong domain."; and, to the definition the
principal then wrote: "yes, write it into STRONG_DOMAINS.md and start the toy". Until v19 the
requirements said how a part is seen (DOM-4, since v12) and that an ABI entry may take and give
strong values (SHAPE-4, since v5), and nothing of how a domain reasons about a value it is handed;
the prover gave a domain whose ABI takes or gives another domain's value no laws. DOM-5's six points
are the principal's words, approved by the owner as a definition; they are not yet read back to the
owner as a requirement. What of it is held and what is not is said in DOM-5 (`docs/QUEUE.md` item
158). The glossary's *domain* and *laws* each gain a sentence pointing to it. DOM-4 keeps its words
and its version, and so does every other requirement.

**v18 (2026-12-30)** *(not yet read back to the owner)* DOM-4 says what is now held of a domain of
several classes and functions: inside it, a member's proofs see every member's model and any member's
claims may name any member; from outside it is reasoned of through its laws only, and refused where it
states none. The owner, 2026-12-30, verbatim: "the point of a strong domain is isolation of reasoning.";
"checks should not be allowed outside a domain as a lint; it should be a constraint."; "I thought a
claims members were in the domain (all of it, except Domain::Imp from outside the domain)."; "Yes fix
the prover." v17's DOM-4 said, as not yet held, that the prover proves each class alone and that what
several do together is claimed only in a claims file of the last of them; and *Deferred* said a claims
file may call any domain proved before it. Only those two sentences change, to what the prover does
since this version's merge (`docs/QUEUE.md` item 154); that no invariant spans two classes is kept, as
not yet held (queue item 51). The sentences' words are the agent's and the principal's, from the
owner's four; every other requirement keeps its words and its version.

**v17 (2026-12-30)** The glossary gains *green*, a word v16's CON-2 and its scope decision already
use of a commit and of the branch that marks one. The owner, 2026-12-30, of the word: "green is fine."
The row's words are the principal's. Nothing else changes: every requirement keeps its words and its
version.

**v16 (2026-12-30)** CON-2 holds main by prediction, and a consumer's pin by proof: a merge to main is
made on the change's own cases; main is checked after it, at that commit, without the merger waiting
(the narrow check, and each consumer by content where `prover/` changed); a commit where that passes
is marked green, and a consumer's pin moves only to a green commit. The owner, 2026-12-30, verbatim, of
a merge's checks (measured that day on make: the narrow check 12 minutes, the consumers' 4): "there is
the branch prediction idea: assume they pass, and patch if not."; and, the day before, of checks that
had been seconds: "what lets coders move on instead of sit on their hands?" The record
(`CONTRIBUTING.md`, *Check it*): about 160 merges to main from 2026-11-18 to mid-December, the checks
before a merge caught 3 things, each cheap to patch after; and nothing reaches a consumer until it
moves its pin. v15's CON-2 held the merge itself; its reading by content stands, and is now made
between the last green commit and this one. Only CON-2's words change, and the scope decision that
cites it; every other requirement keeps its words. CON-2's words are the principal's, from the owner's
answer; they are not yet read back to the owner.

**v15 (2026-12-30)** CON-2 holds a merge that changes `prover/` by content: each consumer's classes at
its pin are read by the prover before the change and after it, and that consumer's proofs are run only
where what is generated, or how a reading ended, differs. The owner, 2026-12-29, verbatim, to the
principal's proposal to amend CON-2 so: "yes, amend con-2 by content once the store is in" (the store,
`PROOF_STORE`, merged at `93415e1`), and "write 2 & go with it once measured, or lighten the constraint
so it is less litigious." Measured 2026-12-30 on make (2 cores), `docs/QUEUE.md` row 148: a
reading-only pass of goshlib's parts at its pin 137 s and of gosh's domains 98 s; neither consumer keeps
its generated text, and reading one twice and comparing needs nothing from it; v13's CON-2 ran every
consumer's proofs at every such merge, about 52 minutes of 16 cores for the longest (gosh's lane, the
gate at `fce47cf`). Only CON-2's words change, and the scope decision that cites it; every other
requirement keeps its words. CON-2's words are the principal's, from the owner's two answers; they are
not yet read back to the owner.

**v14 (2026-12-18)** A destructor allocates nothing, so that a key's wipe runs when memory runs
out. The owner, 2026-12-18, asked about the trusted `term.h` ending the process on a failed
allocation, verbatim: "can there be an out-of-memory exception? strong domain new requirement:
destructors cannot allocate memory. this allows for key erasure before process exit. unreasonable?"
The principal proposed three parts, and the owner answered "accept.":

1. **WIPE-1** (new): a destructor allocates nothing and throws nothing; the prover refuses one that
   might, that is, one that calls anything not known to allocate nothing.
2. The trusted `term.h`: a failed allocation throws `std::bad_alloc`, in place of ending the process,
   and the step leaves the end as it was ("ask, seal, then commit"); a step that may allocate says
   `THROWS( std::bad_alloc )` (SHAPE-4's declaration).
3. Stated now, and linted later by the program lint: every thread that holds a strong domain has a
   top-level handler (*Assumptions*), because g++ does not unwind when no handler is found, and
   without unwinding no destructor, and so no wipe, runs.

Why: `abort()` runs no destructors, so a key's wipe never runs, and the key stays in memory until the
process exits, and in a core dump; unwinding runs the wipes; and a destructor that allocates during an
unwind for an out-of-memory could throw again and end the process mid-unwind. Parts 2 and 3 are how
WIPE-1 is held, not requirements of their own. SHAPE-4's rule that an exception a domain throws
allocates nothing is unchanged: a `std::bad_alloc` is made without allocating. Every other
requirement keeps its words. Drafted by the agent from the three parts the owner accepted; v14's words
are not yet read back to the owner. Queue row 114.

**v13 (2026-12-16)** The prover serves programs other than gosh, as *consumers*; gosh stays the
mission's subject. The owner, 2026-12-16, verbatim: "yes to all three questions in the
two-contributors proposal" (`docs/PROPOSAL_two-contributors.md`, *Decided*). Until v13 the scope said
"The subject is gosh alone", while goshlib already proved its classes by this prover (its
`tools/prover.commit`), and lwext4 is next, with a principal of its own. The three answers:

- **Question 1**, scope: the prover serves consumers (goshlib now, lwext4 next), and gosh is still
  the mission's subject. The glossary gains *consumer* (new), and **CON-1** (new) makes a requirement
  of what the owner had said only in conversation: no consumer's names, parts, reasons or code enter
  the prover. *Scope decisions* names the consumers; *People this touches* gains their principals.
- **Question 2**, the gate: **CON-2** (new): a merge that changes `prover/` passes every consumer's
  proofs at that consumer's pin. It supersedes, for those merges only, "yes, narrow check per merge,
  full at pin moves" (the owner, 2026-12-13, in `CONTRIBUTING.md`); every other merge keeps the narrow
  check. Why (the proposal's evidence): gosh's lane was red from `566e504` to `5c3ac32` and no one
  saw; and a batch that refused `volatile` passed gosh's lane and would have broken goshlib, which has
  no lane.
- **Question 3**, lwext4's principal: **CON-3** (new): files queue items here, and holds no part of
  the prover's shape; the owner holds it (*Fundamental shape*).

MISSION-1, SHAPE-1 to SHAPE-5 and every other requirement keep their words. Drafted by the agent
from the owner's answers; **accepted by the client, 2026-12-18: "accept v13."**, asked whether he
accepts v13's words as they stand, including CON-3's extension to every later consumer's principal.
An acceptance, not a new version: no requirement's words change.

**v12 (2026-12-14)** DOM-4 says how a part is seen. The owner, 2026-12-14, answering DOM-4: "a
domain should only expose the abi to it's container, even if it's contents are another domain. i
think this is what you are asking and what allows domains to scale inward as well." v11's DOM-4 said
a domain's "invariant and claims may relate the state of any of its parts", which could be read as
reaching inside a part; now a part that is itself a domain is seen by its container through its ABI
and laws alone, as any user sees a domain it uses. The prover holds it on branch `laws-spike`
(issue #7). Nothing else changes. Drafted by the agent; **accepted by the client, 2026-12-14:
"accept v12"**.

**v11 (2026-12-14)** The glossary gains *laws*, and the row *claim* says what `all<D>()` is. Issue #7,
step 2: a user's proof sees a used domain's laws, said of its ABI alone, and never its model, so that
one proof of a user holds over any implementation that keeps them, in any language. The owner,
2026-12-14, of the words: "yes, laws and all<D>()" (so no *contract*, which `STRONG_DOMAINS.md`
already uses for one operation, and no `every<T>()`: the claims language already says `all<T>()` of
numbers). REQ1/SHAPE-1's "C++ is the source" is not changed here. The requirements run ahead of the
code: the prover holds them on branch `laws-spike` (issue #7). Nothing else changes. Drafted by the
agent; **accepted by the client, 2026-12-14: "accept v11"**.

**v10 (2026-12-13)** The glossary gains *permutation* and *post*. The client, 2026-12-13, of how
quicksort (queue item 54) says that it keeps the bytes it is lent: 'why not "permutation" with "<="
as a new invariant?', then "yes". A permutation relates two states, the window as lent and as given
back, and *invariant* keeps its one-state meaning; so the fact is said as a *post*, what a call
guarantees when it returns (the client, that day: "post"), and the prover holds it (queue item 55,
part 3). A swap of two bytes of a window keeps a permutation (the client, that day: "add swap to the
window"). Nothing else changes. Drafted by the agent; **accepted by the client, 2026-12-13: "post,
accept v10 with it"**.

**v9 (2026-12-13)** The glossary gains *borrow*. The client, 2026-12-13: "add borrow to the
glossary", so that gosh's requirements (its v32), which copy this glossary's words with a link to
each, can point to an original here; until now the word was defined only in `STRONG_DOMAINS.md`,
*Calls, handles and threads*. Its meaning is the client's of 2026-11-22, with the client's words of
2026-12-13: "const or non-const is fine ---- how else could a place here work?", and "only accross a
domain boundary, within or to imp more subtle reasoning is fine". What the prover holds of it is
queue item 45's (l). The *ABI* row says it too, since a borrow is not a separate idea but how a
reference crosses an ABI (the client, 2026-12-13: "borrow should be early. it is not a new concept;
it should be just part of the abi; not an afterthought."). Nothing else changes. Drafted by the agent;
**accepted by the client, 2026-12-13, in those words.**

**v8 (2026-12-11)** Claims about an exchange, proved against the network.
gosh's REQUIREMENTS_v30 (accepted 2026-12-11) asks for the transport's security, its SEC-1 to SEC-4,
to be "proved by strong-domains' prover in a symbolic model, where the cipher is taken as perfect"; the
client, that day: "it's ok to change mosh to get security", "yes to the rest", and of this
version: "draft strong-domains v8". Nothing in v7 lets a claim speak of two ends and what lies
between them: every claim is of one domain's state between two calls to its ABI. v8:

- the glossary's *exchange*, *run*, *the network*, *knows*, *the perfect cipher* and *protocol
  claim* (new);
- **PRO-1** (new): a protocol claim is proved for every run, against one network, fixed;
- **PRO-2** (new): a protocol claim is proved with a run that reaches what it is about, so that an
  exchange that never runs proves nothing;
- **PRO-3** (new): the network and the perfect cipher are the prover's, trusted and general; a proof
  cannot bring a weaker one;
- **SHAPE-3**, for the client to change or refuse: mosh's core is no longer wholly outside. Its
  transport's security against the network is proved as an exchange; its memory errors stay as
  they are, proved where gosh's seam makes the core domains;
- *Non-goals*: "not proving ... mosh's core" said so since v1, and has been untrue of what gosh
  proves since gosh's v22 (the core factored into domains by the seam, its readers proved). It now
  says what is still not proved: ssh, the cipher's own workings, the kernel; and a proof of the
  cipher's strength (a computational proof) and side channels are new non-goals;
- a fault a protocol proof finds in the subject is not written here, in public (*Security, law, and
  ethics*);
- new assumptions to read back; the operating envelope's time for a protocol proof; and one
  question, answered on acceptance: Lean alone (*Scope decisions*).

Drafted by the agent; **accepted by the client, 2026-12-12: "accept v8, lean alone"**, SHAPE-3's new words and the
narrowed non-goal with it. The assumptions v8 adds stay to be read back, as v7's do.

**v7 (2026-12-06)** A domain is not a class. The client, 2026-12-06, of v6: "they are certainly
not 'single classes...'", and "yes, draft v7 that way". Until v7 the glossary, SHAPE-1 and DOM-1
said a domain was one C++ class, its boundary its public methods and its invariant that class's own,
which is what the prover did, not what the client had said on 2026-11-22: "a strong domain is not a
class, is a set of classes, functions, state (thread local/retained). abi is the boundary, imp is the
inside." "the simplest strong domain would be a single function or class." v7 writes that down:

- the glossary's *domain*, *ABI* (was *boundary*), *imp* (new), *invariant*, *model* and *owed*;
- SHAPE-1: the boundary is the domain's ABI, as v5's SHAPE-4 already has it; `private` bounds a class
  inside a domain;
- DOM-1's words: a domain's proof stands beside the domain's code, not "beside the class";
- two *Deferred* items that were done: `bounded` and `subarray` (queue items 18 and 19), and calls
  from one domain to another (the client, 2026-12-06: "yes, fix the two stale items in v7 too");
- **DOM-4** (new): a domain of several classes and functions is proved as one. Not yet held: the
  prover proves each class alone (queue);
- the read-back on what a class means alone, asked now of a domain.

A domain as a directory with files for each ABI function (`STRONG_DOMAINS.md`, SHAPE-H) stays design:
it is ceremony kept for the fears it retires, not something seen from outside. Drafted by the agent;
**accepted by the client, 2026-12-06: "accept v7".**

**v6 (2026-12-06)** The Foundation is SE1.9 (was SE1.8), on the client's word, "the vendoring of
SE1.9 into strong-domains and gosh", as the guide's release says a copy does. v1.9 adds F6 (a toy
for a hard problem) and F7 (gravity put back), and changes F4 and D15 (a change checked in three
rings). No requirement here changes with it. Drafted by the agent; accepted with v7.

**v5 (2026-12-04)** No `_checked`. Code that is not proved calls a
domain by the same ABI as proved code, and that ABI is safe for any caller by the types it takes; the
check a weak caller needs is made once, where a strong value is made; `pre` is only in `imp`; a
throw is declared by `THROWS( E, ... )` in the declaration; and `STRONG_CHECK` goes, a proved `noexcept` in its place. It changes the meaning of SHAPE-4 alone, at the client's word
(2026-12-04; queue item 48). Everything else is v4's, unchanged; v4 is kept.

**v4 (2026-12-03)** Claims are claims, and proofs are proofs (the client, 2026-12-03:
"claims are not proofs. claims are claims, proofs are proofs."). Until v4 the glossary called a proof
"claims", so the word meant the opposite of what SE1 means by it. v4 changes only words: the glossary's
*claim*, *proof*, *the audit*, and a *strong domain*; and AUD-1, LRN-1, the agents, the inputs table and the
note on running a proof, where "claims" meant proofs. No requirement's meaning changes. The prover's files and
its C++ words follow in the prover, not here (queue).

**v3 (2026-12-03)** records what the client said that day: this repository is named strong-domains and is
public; a model written from the subject is not a derived work; "domain" means Claim-Boundary Domain; and
the guide moves to v1.8. Each requirement keeps its words and version. v2 is kept.

**v2 (2026-11-21)** changes two requirements' meaning, as the client accepted them: DOM-1 ("accept the
DOM-1 wording"): a program's proofs stand in the program, no longer under `domains/` here; and RED-1
("update RED-1 the same way"): the cases that break them are the program's too. And it
records an answer the client gave the same day (Scope decisions: Lean in gosh's check and CI), and
says where the prover's own suite is now (AUD-1). Everything else is v1's, unchanged; v1 is kept.

**Accepted** by the client, 2026-12-03: v3 ("accept v3"), and v4 ("accept v4"). And v5, 2026-12-04 ("accept v5"); v6 and v7, 2026-12-06 ("accept v7"), drafted by Claude Opus 5.5 from what the client said that day and from trying it on `hi/`. Written by Claude Fable 5.2 from what the client said on 2026-11-17 and 18, in the
sessions where the spike was made. v8, drafted by Claude Opus 5.5 on 2026-12-11 from gosh's REQUIREMENTS_v30 and the client's words that day, accepted 2026-12-12 ("accept v8, lean alone"). The client's words are quoted; everything else is the agent's
reading, and is marked *(inferred)* until the client confirms it. The marks are kept, as where each reading came from.

## Glossary

| Term | Meaning |
| ---- | ------- |
| the subject | gosh, the program whose boundaries are being proved. Private. Read by the check as it is committed on a named branch; changed only on its `strong/...` branches |
| consumer | *(since v13)* a program that pins the prover (names the commit of it it uses) and has its domains proved by it: gosh, goshlib; lwext4 when it pins. The subject is one consumer, the one the mission names; another consumer is not a subject, and its boundaries are not on the map. Its names, parts, reasons and code never enter the prover (CON-1) ("yes to all three questions in the two-contributors proposal", the owner, 2026-12-16) |
| green | *(since v17)* of a commit of main: the narrow check and the consumers' check passed there (`tools/green.sh`, REQ16/CON-2); also the branch on origin that marks the latest such commit. It says nothing of proofs the narrow check does not run ("green is fine.", the owner, 2026-12-30) |
| domain | a Claim-Boundary Domain: a small precise vocabulary, a boundary, and claims in that vocabulary about that boundary (client, 2026-12-03; [SE1/D15](https://github.com/wmacevoy/software-engineering/blob/v1.9/guide/05-design.md#d15)). Here it is a set of classes, functions and state (their fields, thread-locals, retained contexts) that alone guards that state; the simplest is one class or one function (client, 2026-11-22). A domain may have other domains as parts. *(Since v19)* It may also take and give other domains' values at its ABI; each is opaque to it wherever it stands (DOM-5). *Until v7: one C++ class whose fields are all `private`* |
| ABI | a domain's boundary: its public functions, constructors and methods outside its `imp`, the only way in to its state, and what any caller, proved or not, may call (SHAPE-4). A reference crosses it only as a borrow: lent for one call, none kept (*since v9*). *Until v7, "boundary": the public methods of one class* |
| imp | a domain's inside: what only its own ABI and `imp` may call, and where a `pre` may stand. "only abi can use imp" (client, 2026-11-18) |
| borrow | *(since v9)* what crosses a domain's ABI by reference: "the abi callers can pass in references to their state, but that must be ephemeral, none is kept" (client, 2026-11-22). A caller may lend references to its own state, `const` or not, for the length of one call; the domain uses them only through the lent names and keeps none, and nothing lent for writing has a second name during the call. Nothing comes out of the ABI that points into a domain's state. Inside a domain, and into its `imp`, its proof decides (client, 2026-12-13). Held by the prover from queue item 45's (l) on; until then the design (`STRONG_DOMAINS.md`, *Calls, handles and threads*) |
| permutation | *(since v10)* of a window lent for writing, and the window as it was lent: the same bytes, each as many times, in some order; a swap of two of its bytes keeps it ('why not "permutation" with "<=" as a new invariant?', client, 2026-12-13) |
| post | *(since v10)* what a call guarantees when it returns, beside the `pre` it expects of its caller: it may relate what the call gives back, or leaves in what it was lent, to what it was lent at its start, as `post( permutation( w ) )` does. Not an invariant, which is of one state ("post", client, 2026-12-13) |
| invariant | the claim a domain makes of all of its state between any two calls to its ABI. Written in C++, as each strong type's `bool invariant() const` and the domain's own claims. *Until v7: one class's `invariant()`* |
| model | what the generator writes from a domain's own code: each function and method as a function, in Lean. Generated, never written by hand *(the client's word, 2026-11-18)* |
| rewrite | the subject's code written again by hand so that the generator can read it. One more text to audit: allowed only until the generator reads the code itself, and always named as one *(inferred)* |
| the generator | `prover/prooc.py`: reads a domain's code, refuses a boundary that leaks, and writes the model and what is owed |
| owed | the one statement generated from a model: no function or method of the domain commits a memory error, every loop ends, every exception it throws is one it declares, and every call to its ABI leaves its invariant true |
| claim | a statement in a domain's vocabulary about its boundary, that could be false: its invariant, a `CLAIM` (in C++, with `HOLDS` for each thing that must hold), or a law between its methods ([SE1 glossary](https://github.com/wmacevoy/software-engineering/blob/v1.9/GLOSSARY.md)). What is owed is the claims the generator writes for every domain. A claim is not a proof, and says nothing of whether it holds. *(since v11)* `for ( D x : all<D>() )`, with D a domain, says: for every value of D that its invariant keeps |
| laws | *(since v11)* the claims a domain makes of every value its invariant keeps, and what it owes, said of its ABI alone. Written in C++ as a `CLAIM` over `all<D>()`; generated as one Lean structure over its ABI (`D.Laws`, `gen/DLaws.lean`), never written by hand (SHAPE-1). A user's proof sees a used domain's laws, and never its model, so any implementation that keeps them, in any language, may stand under it. *(Since v19)* Where a domain takes or gives another domain's value, its laws speak of that value only in that domain's own ABI words (DOM-5; not yet held) |
| proof | the Lean that shows what is owed and what is claimed, written by a person or an agent. Trusted for nothing: it counts only when the audit accepts it. Until v4, "claims" |
| strong domain | a strong Claim-Boundary Domain: a domain whose claims, and what it owes, are proved. A domain whose claims are not proved can still be used; its claims are then assumptions of its users, named |
| the audit | what is asked of a compiled proof before it counts: a theorem of exactly what is owed, on the standard axioms only, accepted by the kernel when asked again |
| assumption | something the proof rests on and does not show (a K4, [SE1/U4](https://github.com/wmacevoy/software-engineering/blob/v1.9/guide/02-unknowing.md#u4)): named, never silent |
| the product | the bundle a proved domain leaves: hashes of the texts, Lean's version, what the audit found |
| the map | the list of the subject's boundaries: each proved, assumed, or not yet looked at |
| exchange | *(since v8)* two or more ends, each a domain or a set of domains, that send each other messages through the network: the subject's client and server, sending datagrams. An end's steps are calls to its ABI, read from its code like any model (SHAPE-1) |
| run | *(since v8)* a single course of an exchange, from its start: its ends' steps and the network's, in any order and any number, each step taking only what the ends and the network then hold |
| the network | *(since v8)* the adversary of every protocol claim, one and the same for all: it is given every message any end sends, and may drop, hold, reorder and send again any of them, and send any message it can make from what it knows; it opens or makes a sealed message only with the key and nonce it was sealed with. Often called Dolev-Yao's |
| knows | *(since v8)* what the network can make from everything it has been given in a run: by taking apart, putting together, and opening what it has the key and nonce for; not only what it was sent in the clear |
| the perfect cipher | *(since v8)* the sealing a protocol claim takes as given: a sealed message tells the network nothing without the key, and cannot be made or changed without it, so long as no key and nonce seal two messages. A claim that rests on it owes that last condition too. Assumed, never proved here (SHAPE-4); that the subject's own cipher is as good is the subject's assumption |
| protocol claim | *(since v8)* a claim about every run of an exchange: what the network never knows (a key, a plaintext), what an end accepts and from whom, what an end does on a message sent again, what is never sealed twice |

## Mission

- **MISSION-1** *(since v1)* *(judged)* "the goal is to learn from proving the boundaries of gosh,
  which might change its shape." *(client, 2026-11-18)* Judge: Warren MacEvoy, on the findings and
  the map, whenever a domain is finished. Veto: a proof that says more than it shows.

## Fundamental shape

Held by: Warren MacEvoy. The holder proposes a change; the client makes it, in a new version.

- **SHAPE-1** *(since v1)* *(judged)* **What is owed comes from the code, and nothing else.** "What
  needs to be proven needs to be derived from the code. Hints on the proof can be guided, but it must
  be automatically auditable against the code." *(client, 2026-11-18)* C++ is the source, and
  the domain's ABI is the boundary: "abi is the boundary, imp is the inside." *(client, 2026-11-22)*
  Inside a domain, `private` bounds each class: "privacy controls boundaries as well, so boundaries
  are easier to reason about." *(client, 2026-11-17; until v7, `private` was the boundary itself)* And the code is the subject's own, where it stands: "the goal is
  the generator can generate the model --- ow the model must be audited each time as well."
  *(client, 2026-11-18)*
- **SHAPE-2** *(since v1)* *(judged)* **The product is the proof.** "the product is the proof."
  *(client, 2026-11-17)* The generator writes what must be proven, "or break[s] on any domain
  boundary break"; it writes nothing that ships.
- **SHAPE-3** *(since v1; wording since v8)* *(judged)* **Security first, correctness second; memory errors by
  domain.** "The goal here is proof of security (first) and proof of correctness (second)."
  "the point is to control memory error by domain, and then the memory error is proved in every
  domain. (except ssh and mosh core in this case, which is exactly where we want it)." *(client,
  2026-11-17)* *(Since v8; client, 2026-12-12: "accept v8, lean alone")* **and security against the
  network, by exchange.** Where the subject's ends talk across a network, what the network can learn
  and make them do is proved of the exchange (PRO-1), with the cipher taken as perfect. Of mosh's
  core this takes back part of the exception above: its transport's security is proved, while ssh,
  the cipher's own workings and the kernel stay outside. "it's ok to change mosh to get security"
  *(the client, 2026-12-11, in gosh's REQUIREMENTS_v30)*. And the core's memory errors are already
  proved where gosh's seam makes the core domains (gosh's REQUIREMENTS_v22, SHAPE-1), which this
  exception never caught up with.
- **SHAPE-4** *(since v1; wording since v5)* *(judged)* **Assumptions are named.** "k4: the compiler is correct, the
  machine is correct, it is called correctly. derive: no memory corruptions, it makes correct calls,
  etc." *(client, 2026-11-18)* What is assumed is listed where the proof is, and nothing else is.
  "Called correctly" is assumed only where bytes enter the program. Inside it, what a method
  expects of its caller is said in the code, by the type it takes or by a contract, and is proved:
  "can't that be part of the type? it doesn't have to be checked; it just has to be proven."
  "contracts are proven at compile time - they can be ignored at run time." *(client, 2026-11-18)*
  *(Since v5.)* **Code that is not proved calls a domain by the same ABI as proved code, and the
  ABI is safe for any caller by its types.** An ABI entry takes and gives only strong values (of a
  strong domain's type, whose invariant is proved), values assumed strong (primitives, the standard
  library), and references to them; no raw pointer (a strong window, such as `subarray`, instead);
  it has no `pre`; and its declaration says what it throws: `noexcept` where it throws nothing, and
  otherwise `THROWS( E, ... )` in the same place, naming each exception it may throw and no other
  (`uint32_t least() const THROWS( NoDataException );`). C++ has no such declaration of its own (its
  `throw( E )` was removed in C++17), so `THROWS` is a macro: it expands to a `noexcept( false )` that
  makes the compiler check each name is a type derived from `std::exception`; the lint reads the list;
  and the prover owes that nothing else is thrown. A throw is declared there and nowhere else, and
  when each is thrown is said by the domain's claims. The check a weak caller needs is
  made once, where a strong value is made: its constructor makes the invariant hold, or throws an
  exception it declares. `pre( condition )` is only in `imp`, where every caller is proved: "pre() is
  only in imp, where they can be proven." A relation between arguments that no type carries is a
  declared throw at the ABI and a `pre` in `imp`. `STRONG_CHECK` goes: "yes i think it goes away."
  What would end the process in its place is C++'s own: a throw out of a `noexcept` is
  `std::terminate`. So each `noexcept` is owed a proof that nothing is thrown out of it, and with
  that proof nothing ends the process. An exception a domain throws allocates nothing, so that
  making it cannot throw (a `std::exception` whose `what()` gives a literal); otherwise any throw
  could be a `std::bad_alloc` as well. Where two references may be one object, "hard, but the
  linter can at least find them." *(client, 2026-12-04)* Why: "a real difference is the vanishing of
  _checked. It stopped making sense, and the intermix with constructors was too noisy. I think
  domain abi can only used strong/assumed strong (std, primitive) values and references I think it
  gets the same place as the _checked, without all the duplication and constructor/type
  explosion." "The _checked principle hit the wall at _checked constructor." *(client, 2026-12-04)*
  And the lint holds the ABI to it: each entry with any other type, a `pre`, or a throw not declared
  so is refused; an override of a standard base's method (`what()`) is the standard's interface, and
  is let through *(the agent's proposal, (4); client, 2026-12-04: "yes, that's the rule"; how a throw
  is declared, the proved `noexcept`, and the exception that allocates nothing are the agent's, from
  trying the rule on `hi/`; client, 2026-12-04: "fold 1-3 in"; `THROWS`, the client's: "could it be
  a macro for the linter THROWS(...)?", and "yes." to the agent's form of it)*. And the proving
  enforces it: "the compiler with the prover can. that is the new 'compile' step." *(client,
  2026-11-18)* And where what is proved stands: "strong domains are in the Strong namespace", and
  "the goal is only strong domains (mosh and [ssh] must be weak in the gosh model as a k4)."
  *(client, 2026-11-18; he wrote "scp" and corrected it: "sorry ssh")* Of a domain's own parts, two
  since v5, imp and abi: "only abi can use imp. this simplifies reasoning." *(the same day)*
  *(Until v5, code that is not proved came in only by a `_checked` name, which tested for itself
  and ended the process when a test failed: "add bounded_checked -- this allows ingress into a
  bounded domain -> but creates runtime fails, an unchecked domain can only used _checked versions,
  a compile-time checked domain does not."; "strong domains ... may not call any _checked abi";
  "there could be imp,abi,abi_checked"; "a failed run-time check is a process kill with a single
  caller stack trace (who called this) --- not a catchable exception."; "the point is to make it
  strong, and weak code is evident. any call to _checked better not need it."; "weak domains can
  only call _checked versions, even if those versions cannot fail." (client, 2026-11-18). Superseded
  by the client, 2026-12-04, for the reason above.)* And of what a proof may take as given of the code around it:
  "references are as-if single threaded for the duration of the reference, distinct parameters are
  never aliases"; "the lint step is part of a full compile: c++ compile, lint, prove. add lint
  steps that simplify proving, such as domain boundaries. in the end proofs should only need to
  work out the correctness of a domain." *(client, 2026-11-19)* And of tests when the program runs: "that
  the problem with run-time tests and why we are trying to remove them. 'does not move' is not
  provably testable, almost nothing interesting is ... at run time." And: "no domain structure
  leaves it (no imp reference leaves through abi). no ghosts in the machine to haunt later."
  And of threads: "an instance of a class can be used by as many concurrent threads as useful
  (single owner). this means no writable global state or thread-safe access of global state."
  And of a context that is needed and not handed over: "look at github.com/wmacevoy/retain_recall
  .. not sure how to mix this with domain reasoning -> required context with single owner."
  *(the same day; the agent's answer, which the client had built: a context is a precondition
  kept by scope, the lint follows it up the calls, and what is proved never recalls.)* And of how
  what is proved is read: "write a compile-time test for bottle: for (float maxvalue in
  [0,max_float]) { for (value in [0,max_float]) { ... } it shoud look like C++ code but would be
  impossible to actually run. } this is how invariants should be shown as auditable by humans."
  *(the same day)*
- **SHAPE-5** *(since v1)* *(judged)* **This project learns; gosh decides.** What a proof finds
  about gosh's shape is written here as a finding. A change to gosh's shape for the sake of a proof
  is made in gosh on a branch named `strong/...`: "make changes to gosh in strong/* branch."
  *(client, 2026-11-18)* Such a branch passes gosh's own check before anything is proved of it,
  and whether it becomes gosh's main is the owner's to say, under gosh's own requirements
  *(inferred)*.
- **Foundation:** SE1.9
- **Says no to:** generating C to prove ("The gen would not generate C", client, 2026-11-17);
  trusting the text of a proof because of who or what wrote it; a claim of "proved" with an
  assumption left out.
- **Exceptions:** none.

Judge of each: the holder, when a domain is finished.

## The pain

In the client's words *(2026-11-18; the figures are as the client heard them, and are not checked)*:
"white hat agents can write code at an unauditable pace". "The agents against you means this must be
done, because any flaw will be found and exploited." "A number I heard is now 5 hours between an
exploit being discovered and it being deployed. By next year it will be 1 hour, and the correct
security model is 0 --- nothing is deployed that cannot be proven secure before full contact."

gosh reads bytes from anyone on the Internet, on a machine its user logs in to. Today its
boundaries are tested and fuzzed, and none is proved.

## People this touches

- **The client,** who owns gosh, oopc and this project, and reads every statement that is called proved.
- **gosh's users** (students, on machines they do not administer), who are never in the room: a flaw
  at a boundary is theirs to suffer.
- **gosh's reviewer,** not yet named (gosh's queue), who would read a map and a bundle instead of the code.
- **Agents,** who write proofs, and are trusted for none of them.
- *(Since v13)* **Each consumer's principal** (goshlib's; lwext4's, when it pins), who meets the
  prover's gaps in their program, files them here as queue items, and moves their own pin (CON-3).

## Requirements

- **DOM-1** *(since v2; words since v7)* Each domain proved stands in its program, beside the domain's code, and is run by
  the program's check; this project's check runs them by its prover. *(client, 2026-11-21: "accept
  the DOM-1 wording"; until v2, *(inferred)*: each domain was named under `domains/` here.)* Each
  is proved with `PROVED` and the domain's name printed, and the model is generated from the
  subject's own file, read where it stands when the check runs (SHAPE-1).
- **DOM-4** *(since v7; words since v18)* A domain of several classes and functions is proved as one: what it owes
  holds of all of its state together, and its invariant and claims may relate the state of any of its
  parts. *(since v12)* A part that is itself a domain is seen by its container through its ABI
  and laws alone, never its model, as any user sees a domain it uses: what relates it is what its ABI
  answers. Seen from outside: a domain of two classes whose invariant spans both is proved; and the
  program's check breaks the relation between them (RED-1) and sees the proof fail. *(since v18)* Held: inside a
  domain, a member's proofs see every member's model, and any member's claims may name any member;
  from outside, a domain is reasoned of through its laws only, never a model or a proof, and a use of
  one that states no laws is refused. *Not yet held:* no invariant spans two classes (queue item 51).
- **DOM-5** *(since v19)* Another domain's value is opaque to a domain, wherever it stands in it.
  "domains must allow other domains as parameters, but reasoning about them it limited to the abi
  claims. without this this, not complex domain can be factored. this is a failure in the definition
  of a strong domain." *(client, 2026-12-30)* In six points *(the principal's words; client,
  2026-12-30: "yes, write it into STRONG_DOMAINS.md and start the toy")*:
  (1) A domain's vocabulary is its own nouns and the nouns of the domains it names. Another domain's
  value may appear anywhere in it: as a part, as a local, as a parameter, or as a result. Wherever
  it appears it is the same thing: opaque. The domain's code touches it only through that domain's
  ABI, and the domain's proof knows of it only that domain's laws.
  (2) A domain's laws may speak of another domain's value only in that domain's own ABI words.
  (3) A domain is proved for every state of each domain it names that keeps that domain's laws, so
  no proof of it changes when the inside of one of them does.
  (4) A value crossing a boundary is lent for one call or given for good; never both, never kept
  while lent. A lent value that may change comes back changed only by its own domain's operations,
  so its invariant still holds, and nobody proves that again.
  (5) A domain may be written over a domain it does not name, only a set of laws it must keep. A set
  of laws with no code is a vocabulary others may fit.
  (6) Domains name each other in one direction only. A rule spanning two that do not name each
  other is a claim of whichever domain holds both, proved from their laws.
  Seen from outside: a sample domain lent another domain's value states laws in the other's ABI
  words and is proved for every state of the other that keeps its laws; and the check sees refused
  (RED-1) a proof of it that reaches the other's model, and a law of it that names the other's
  state. *Held:* a part and a local are seen so (DOM-4; a use of a domain that states no laws is
  refused); a value of a proved class is lent for one call to be read, or handed in by value.
  *Not yet held* (queue item 158): the laws of a domain whose ABI takes or gives another domain's
  value, which the prover refuses to write; a value of a proved class lent to be changed; a domain
  written over a set of laws with no code; a refusal that says so of two domains that name each
  other. A call that comes back into a domain is refused by (6) until the handle is built (queue
  item 53).
- **PRO-1** *(since v8)* A protocol claim is proved for every run of its exchange, of any length,
  against the network; not for runs up to a bound, and not for the runs a test tried. Each end's
  steps in the exchange are its domains' ABI as their models are generated from the code (SHAPE-1);
  where an end is not yet a domain the generator reads, it is a rewrite, and DOM-2 says so. Seen from
  outside: a protocol claim of a sample exchange of two ends is proved; and the check breaks the
  exchange in each way its claims prevent (a nonce sealed under twice; a message accepted unsealed;
  a message sent again that changes what an end holds; a key sent in the clear) and sees each proof
  fail (RED-1).
- **PRO-2** *(since v8)* A protocol claim is proved together with a run that reaches what it is
  about: the ends, the network passing everything on, reach the step the claim speaks of (an end
  accepts a message; a message is sealed). A claim whose exchange cannot reach that step proves
  nothing, and is refused, and is seen refused: a sample whose ends never accept anything has its
  claims refused.
- **PRO-3** *(since v8)* The network and the perfect cipher are written once, in the prover's
  trusted part, in Lean and in words, read by a person as the trusted headers are, and name no
  program. A proof uses those and no other: one that brings its own network, or a cipher that
  promises more, is refused by the audit, and is seen refused (AUD-1).
- **DOM-2** *(since v1)* *(inferred)* Where a domain is still a rewrite, the map says so in those
  words, and the rewrite is compared with the subject's own code in the check: the same inputs to
  both, the same answers. Until it is, the map says "a rewrite is proved; that it is gosh's code is
  not shown here". A rewrite is a debt in the queue, not a way of working.
- **DOM-3** *(since v1)* *(inferred)* The check says which commit of the subject it read, and
  whether the subject had changes not committed; the product names the file, its hash and that
  commit. A rewrite names the commit it was written from, and the check says so when the subject's
  file has changed since.
- **RED-1** *(since v2)* For each proved domain, the program's check breaks it in the ways its proof
  is there to prevent, at least one for each thing owed, and sees each proof fail; this project's
  check runs those cases by its prover. *(client, 2026-11-21: "update RED-1 the same way"; until
  v2, *(inferred)*: this project's check broke each model here.)*
- **AUD-1** *(since v1; words since v4)* Proofs that cheat do not count: an axiom of their own, a proof left out, a
  proof by compiled code, a theorem of another statement, a proof the kernel was told not to check.
  Each is refused, and is seen refused. *(This is the prover's own suite, `prover/test_prooc.py`, run by this project's check.)*
- **MAP-1** *(since v1)* *(inferred)* The map lists every boundary of the subject where bytes or
  calls come in from outside it, and for each: proved (and of which model, at which commit), assumed
  (and why), or not yet.
- **LRN-1** *(since v1; words since v4)* *(inferred)* Every domain attempted, proved or not, ends in a finding that
  says what it suggests about the subject's shape, and what it cost: lines of model, lines of
  proof, and how much of the proofs a change to the model made untrue.
- **CON-1** *(since v13)* The prover is general: no consumer's names, parts, reasons or code enter
  it, and each consumer's specifics stay in that consumer. The owner had said it of gosh, in
  conversation only (the proposal's rule 4 gives it in his words, from a principal's record, not
  from the repository), and of every consumer on 2026-12-16 (the
  proposal's rules 4 and 8, under question 1). Why: a consumer's specifics in a shared prover raise
  every other consumer's carry and make it read as one program's; and the licences differ (*Security,
  law, and ethics*). Seen from outside: no file under `prover/` that is read or run (its code, trusted
  headers, samples, claims, suite) names a consumer or one of its parts. A consumer is named only in
  history, where a source must be checkable: `prover/FINDINGS.md`, `prover/CHANGELOG.md` (a changelog
  is history, and CON-2's announcements name the consumer: the principal, 2026-12-17), `docs/FINDINGS.md`,
  `docs/reviews/`, `docs/QUEUE.md`, proposals and commit messages; never in the prover's code,
  samples, tests, trusted files or `prover/README.md` (the owner, 2026-12-17, asked whether a note of
  a case's origin may name its consumer: "yes, history only, do it"). *Held since 2026-12-17:* the
  notes that said a case came from gosh say "a consumer", their origins in `prover/FINDINGS.md`
  (2026-12-17), and `tools/consumer-names.sh`, run by `tools/check.sh`, fails when a consumer's name
  appears under `prover/` outside `prover/FINDINGS.md` and `prover/CHANGELOG.md` (QUEUE row 68).
- **CON-2** *(since v13; words since v16)* Main is held by prediction, and a consumer's pin by proof.
  A merge to main is made on the change's own cases; after it, on the prover's side and without the
  merger waiting, main is checked at that commit: the narrow check, and where `prover/` changed, each
  consumer by content (its classes at its pin read by the prover at the last green commit and at this
  one; where what is generated and how each reading ended are the same, its proofs are as they were;
  where they differ, its proofs at its pin are run). A commit where all of that passes is marked
  green. A consumer's pin moves only to a green commit, and work branches from green. A red check is
  patched forward or reverted on main, by whoever merged or the principal, before anything else merges
  on top of what it touches. Why: the owner, 2026-12-30: "there is the branch prediction idea: assume
  they pass, and patch if not"; about 160 merges from 2026-11-18 to mid-December and the checks before
  a merge caught 3 things, each cheap to patch after; and the reason of v13's CON-2 stands, that a
  break is found on the prover's side straight after the change and not by the consumer at its pin
  move. It supersedes v15's CON-2, which held each merge that changes `prover/` to the same reading
  by content before the merge, and every other merge to the narrow check before it. Seen from outside:
  origin's branch `green` is at a commit only if the narrow check and the consumers' check passed
  there (`tools/green.sh`); a pin move to a commit that is not an ancestor of green, or green itself,
  is refused by the consumer's own pin check where it has one, and is otherwise a rule of
  `CONTRIBUTING.md`. Not held by it, and said: classes of a consumer that cannot be read without
  building the consumer (checked at the consumer's pin move and at the whole check before a release);
  and between a merge and its check, main may be red.
  *Held since 2026-12-30:* `tools/check.sh --consumers` (gosh and goshlib; it names each run the
  classes it does not read). *Not yet held:* lwext4, until it pins (QUEUE row 67).
- **CON-3** *(since v13)* lwext4's principal files queue items here (`docs/QUEUE.md`) and holds no
  part of the prover's shape; the owner holds it (*Fundamental shape*), and a third principal holds
  any only if the owner says so. The same holds for the principal of any consumer that
  pins after lwext4 *(until 2026-12-18, (inferred); accepted with v13: "accept v13.")*. Why: one person holds the shape and says no (SE1/D9); two principals pulling on
  the prover meet in its queue and findings. Seen from outside: every change to `prover/` traces to a
  queue item, and no document gives a consumer's principal a say in the prover's shape.
- **WIPE-1** *(since v14)* A destructor of a strong domain allocates nothing and throws nothing, so
  that it runs to its end during an unwind for an out-of-memory, and a key it wipes is wiped before
  the process exits. The prover refuses a destructor that might: one that calls anything not known to
  allocate nothing. A failed allocation in what the prover trusts throws `std::bad_alloc` and leaves
  what it was changing as it was, rather than ending the process, which would run no destructor. Why:
  "this allows for key erasure before process exit" (the owner, 2026-12-18). Seen from outside: a
  destructor that allocates is refused, as a red case; the trusted `term.h`, its allocation made to
  fail, throws `std::bad_alloc` and leaves the end unchanged; `prover/README.md`'s *What is trusted*
  names the top-level-handler assumption (*Assumptions*). *Not yet held:* queue row 114.

## Inputs: absent, late, wrong, lying

| Input | Absent | Late | Wrong | Lying |
| ----- | ------ | ---- | ----- | ----- |
| a model | the check fails, naming it | — | outside the subset, or a leaking boundary: the generator refuses, with the line | an invariant that says too little still proves: the invariant is read by a person (it is a few lines of the C++) |
| a proof | the check fails | — | a proof that does not hold: Lean refuses | made to cheat: the audit refuses (AUD-1) |
| Lean | the check refuses to start, and says where to get it | — | another version than the one pinned: the check refuses to start | a broken kernel: not found here; it is an assumption |
| the generator (oopc) | the check refuses to start | — | a wrong reading of the C++: found only where the comparison reaches | the same |
| a protocol claim | the map says the exchange is not proved | — | a claim no run reaches: refused (PRO-2); a claim of one end alone: an ordinary claim, not this | a claim that says too little (that an end accepts only sealed messages, and not whose) still proves: the claim is read by a person, beside the subject's requirement it is for |
| the network, the perfect cipher | the check refuses to start | — | a network that can do less than the glossary says: the red cases that need it (a replay, a forgery from parts) stop failing, and the check says so | a perfect cipher that promises more than the glossary: found only by the person who reads the trusted part (PRO-3) |
| the subject's source | the check refuses to start, and says where it looked | — | no longer in the subset: the generator refuses, with the line; a line a red case breaks is gone: that case fails, and says so | changed since a rewrite was written: DOM-3 |

## Operating envelope

- **Scale:** the subject's boundaries: tens, not hundreds *(invented)*. Not designed for a program
  that is not written as domains.
- **Speed:** the check in under 5 minutes on the client's server *(invented)*; one domain's proof in
  under a minute, so that a fix can be proved again in the time it takes to write it. *(Since v8)* one
  exchange's protocol claims in under 5 minutes *(invented)*, and the check's 5 minutes do not move.
- **Recovery:** nothing runs. Everything but the sources is rebuilt by the check.
- **Availability, resources, interruption:** not applicable; the check is safe to stop at any instant.

## Security, law, and ethics

- No data about people is collected or kept.
- *(Since v13)* The prover is MIT (`LICENSE`); no consumer's code goes into it (CON-1): gosh is
  GPL-3.0-or-later; goshlib MIT (its `LICENSE`); lwext4 said to be BSD, not checked here (each file's
  header is read at its pin).
- The subject is private, and is GPL-3.0-or-later (its `LICENSE-GOSH`). A model written from it is not a
  derived work, and may be kept here, in public — client, 2026-12-03: "these are generalizations on
  proving and parsing, not a duplication of concept" (spelling corrected). This replaces v2's rule,
  which was an agent's reading.
- A proof file is a program: Lean runs what it says while checking it. Proofs from a stranger are
  checked in a sandbox, or not at all.
- "Proved" is a strong word. Each use of it here names the model, the statement and the assumptions.
- *(Since v8)* **A fault a protocol proof finds in the subject is not written here** until the
  client says it may be: not in a finding, a red case, a commit or an issue. This repository is
  public, and the fault would be a way into every copy of the subject's protocol. It is reported as
  the subject's own requirements say: for gosh, an issue in its own private repository (gosh's
  REQUIREMENTS_v30, *Scope decisions*). What is written here is what the prover lacked or gained.

## Assumptions (K4s), read back to the client

- "The compiler is correct, the machine is correct, and the domain is called correctly." — the
  client's own, 2026-11-18; and the same day, of the third: it is to be proved, not assumed
  (SHAPE-4). It is still assumed wherever a caller is not yet a proved domain: the map says where.
- "all const references are const for the lifetime of their use in state and memory (.c_str() on
  a const string ref will return the same pointer for the entire method call)." "all references
  not declared volatile are changed only by the method at hand." "the burden of proof moves to the
  caller." — the client's own, 2026-11-18. *(The agent's reading: a method is proved as if nothing
  else touches what it is handed while it runs. That is false where two arguments are the same
  object, where another thread or a signal handler writes, and where the method calls out to code
  that holds another reference; in each, it is the caller that owes that it is not so.)*
- "We're assuming every part of a program is either a proved domain or on the list of what is
  assumed, since a memory error anywhere else goes past `private`. True?" — not yet answered.
- "We're assuming the generator's reading of C++ may be trusted where the comparison has reached,
  until it is itself proved or replaced. True?" — not yet answered.
- "We're assuming Lean's kernel, its library and its three standard axioms. True?" — not yet answered.
- "We're assuming a model may be gosh's code written again in the subset, rather than gosh's code
  itself, for as long as this project is learning. True?" — answered, 2026-11-18: no. "the goal is
  the generator can generate the model --- ow the model must be audited each time as well."
- "We're assuming a domain means alone what its own files say: the generator reads its code with
  only the standard headers, and the ABIs of the domains it uses, before it. True?" — not yet
  answered. *(Until v7 asked of a class and its file.)*
- "We're assuming a class of gosh's that says no invariant claims nothing of its state, since it
  cannot be changed from here. True?" — not yet answered.
- *(Since v8)* "We're assuming a protocol claim proved against the network, with the cipher taken as
  perfect, says what matters of the real exchange: that what lies between the perfect cipher and
  the real one (how likely a guess or a forgery is) is the cipher's assumption, and the subject's to
  sign, and not this project's. True?" — not yet answered.
- *(Since v8)* "We're assuming the network is the only adversary of a protocol claim: what can be done
  from either machine (another user, a debugger) is the subject's threat model's, and not proved by
  an exchange. True?" — not yet answered.
- *(Since v8)* "We're assuming an exchange starts with its ends already sharing a key no one else
  has, and how they came to share it (for gosh, ssh) is assumed and not proved. True?" — not yet
  answered.
- *(Since v14)* "Every thread that holds a strong domain has a top-level handler, since g++ does not
  unwind an exception no handler catches, and without unwinding no destructor runs and no key is
  wiped (WIPE-1)." — the owner's, accepted 2026-12-18 ("accept."): stated now, and checked later by
  the program lint. Until then a thread without one is read by a person.

## Scope decisions

- **Lean is part of gosh's check and CI** (client, 2026-11-21: "the proofs and prover should be
  here, next to tests"; the check runs them "when the tools are there"; and of CI, not to install
  Lean "every time": "set up the image in strong-domains"). This project owns the prover's tools and
  the image a program's CI runs its proofs in.

- The subject is gosh alone — the mission names it. *(Since v13)* The prover also serves other
  programs, as **consumers**: gosh, goshlib; lwext4 when it pins (the owner, 2026-12-16: "yes to all
  three questions in the two-contributors proposal"). A consumer other than gosh is not a subject:
  MISSION-1, the map and the findings on shape are of gosh. Each consumer is checked, by content,
  behind a prover change, and moves its pin only to a commit marked green *(since v16)* (CON-2); lwext4's principal files queue items only (CON-3).
- Lean 4, one pinned version — the spike used it, and its checker ships with it. *(inferred)*
- **Protocol claims are proved in Lean alone** *(since v8)*, by this project's prover, and not by an
  established protocol prover (Tamarin, ProVerif) beside it — client, 2026-12-12: "accept v8, lean alone". Why, the
  agent's: one prover to trust, the ends' models generated from the code as every other is, the
  audit unchanged; such a prover's models are written by hand apart from the code, and it is a
  second tool to trust. Its cost: the network and its proofs are this project's to write, likely the
  largest prover change yet *(inferred)*.
- The generator lives in this project, in `prover/` — client, 2026-11-19 ("move the proof project to the strong-domain-driven-design project where you can commit and push as you see fit (private repo)"). Until then it was a subproject, oopc's (client, 2026-11-18).

- **gosh's boundaries may be public here**, the map of what is not proved among them — client, 2026-12-03: "yes,
  public is ok".

## Non-goals

- Not changing gosh's main from this work: only its `strong/...` branches — SHAPE-5.
- Not proving ssh, the cipher's own workings or the kernel — they are assumed, and that is "exactly
  where we want it" (client, 2026-11-17). *(Until v8, "ssh, mosh's core, the cipher or the kernel";
  the core's readers are proved since gosh's REQUIREMENTS_v22, and its transport's security is
  proved as an exchange since v8, SHAPE-3.)*
- *(Since v8)* Not a proof of the cipher's strength: no bound on a guess or a forgery, no
  computational proof. The cipher is perfect by assumption (the glossary).
- *(Since v8)* Not timing, power or cache side channels: a run has no clock.
- Not a verifier for C++ in general — only for code written as domains, in the subset.
- Not proving the compiler or the machine — SHAPE-4.

## Not yet answered

Guesses nobody has agreed to.

- Does a proved model replace the subject's code, so that gosh ships what was proved? — the client.
- ~~When is oopc's branch pushed, and under what licence?~~ — answered by the client, 2026-11-19: the
  generator is moved here; oopc is not pushed ("do not push oopc", 2026-11-18).
- *(Since v13)* lwext4's licence, file by file, at its first pin — whoever moves its lane.
- Is this repository hosted, and where? — answered by the client, 2026-11-18: "yes, make the
  private repo"; and 2026-12-03: "changed to public". It is public, on GitHub, as strong-domains.
- Which boundary of gosh is next? — the client, from the map.
- ~~Are protocol claims proved in Lean alone, or also by an established protocol prover beside
  it?~~ — answered by the client, 2026-12-12: "accept v8, lean alone" (*Scope decisions*).

## Deferred

- ~~Not yet: `bounded<a,b,type>` and `subarray`~~ — done, and no longer deferred *(since v7)*:
  `bounded<a,b,type>`, an integer of `type` from `a` to `b`, both included ("bounded<a,b,type> fixes
  all integer types", client, 2026-11-18), and `subarray`, a window on elements ("up to (hard part)
  memory safety", the same day), are in the prover's trusted headers (`prover/trusted/`), copied
  into gosh's `strong/main`. `bounded` is proved in this project once, for every type and bound; `subarray`
  keeps a pointer, so it is read by a person and held by the lint, and is assumed (SHAPE-4). v5's
  SHAPE-4 names `subarray` as the ABI's window. Queue items 18 and 19 are in review, for the client to mark done.
- ~~Not yet: calls from one domain to another~~ — done, and no longer deferred *(since v7)*, so
  "it makes correct calls" is derived where a domain calls another that is proved: a method may be
  handed a value of another domain, and rests on that domain's invariant; a domain may have others as
  parts and call their methods (since 2026-11-25, "a single class with a has-a relation to the
  classes in question", client, 2026-11-24); a function may call a function of the set, with what it
  expects owed at the call (since 2026-12-04); and a claims file may call any member of its own
  domain (since 2026-11-22), and, *(since v18)*, another domain through its laws only, refused where it
  states none. What each member owes is still stated one class or function at a time, and an invariant
  that spans them is DOM-4's (`prover/README.md`).
- Not yet: a proof that the generator reads C++ rightly — it is tested by comparison only.
- *(Since v8)* Not yet: protocol claims of more than two ends, or of an exchange whose ends change
  keys midway; gosh's own needs neither *(inferred)*.
- Not yet: CI — the check needs Lean (3 GB) and a submodule commit that is not on GitHub.
