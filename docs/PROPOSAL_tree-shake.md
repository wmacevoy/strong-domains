# Proposal: the tree shake (nothing parsed may be dropped, and a test shows it moves rightly)

Written by Claude Opus 5.5 on 2026-12-17 for the principal, on the owner's word (below). A time-boxed
proposal (1 agent hour): read, not built, nothing run but `./se --doctor`. Status: **the shake
accepted, 2026-12-17**, its broadest form, and witnesses in C++ (below); **the amendments of a
soundness review (docs/reviews/2026-12-17-tree-shake-soundness.md) accepted, 2026-12-17**; questions
1 and 2 answered; open questions 3, 4, 5 (queue items 70 to 76, 86); **rows are compositional, 2026-12-17**
(below), with a proposal on amendment (4) awaiting the owner.

## Decided

The owner, 2026-12-17, verbatim, on reading this proposal: "that is worth doing; it makes the claims
generator auditable." So the shake is accepted, and its aim is stated: **auditable**. The static
check and the shake are what let a reader trust the claims generator (and, after it, the class
reader) without reading it line by line: the check refuses any part of the C++ the generator did not
use, and the shake shows, by running both, that what it did use moves the statement as the C++
moves. Not decided: the five questions at the end, each still open with its recommendation.

Amended: question 2 is answered; see "Amended after review" below and "For the owner".

### The broadest form (the owner, 2026-12-17)

The owner, 2026-12-17, verbatim, extending the shake: "the broadest form is every parsed (accepted)
sequence produces a tree that can change a proof (make it proved false, proved true). The set of
these is the executable k4 of the meaning of "this in C++ means this in lean"."

What it means, checked against this proposal and `docs/PROPOSAL_meaning-table.md` (read, not run):

- **The rule.** For every sequence the readers accept, there is a context in which shaking it flips
  a verdict: a claim that was PROVED becomes proved false (Lean proves `¬ Owed`, as `hunt_names.py`
  does), or the reverse; and the C++, run, flips the same way. A node that no shake can flip any
  verdict through is meaning dropped. Item 69's cast was one: `static_cast<uint8_t>( value ) != 77
  || value < 1000` is false at 1101 and its shake without the cast is true there, so the right
  verdicts are proved false and PROVED; the reader gave both one statement, so no shake of the cast
  could flip anything. The no-change steps of point 2 (a parenthesis that groups nothing, a read, a
  copy) and the rename of point 4 are exactly the ones whose shake must *not* flip: each is
  witnessed by a pair that stays the same, verdict for verdict, in the C++ and in Lean.

  Amended: see "Amended after review", (1, 2) and (4): flip-ability is neither necessary nor
  sufficient as the test of meaning; `uint8_t → uint16_t` flips pointwise at 1101, not as a verdict.

  Amended: see "Rows are compositional (the owner, 2026-12-17)": a row is one construct, witnessed
  alone; combinations are not witnessed but follow by composition.
- **The executable K4.** "This in C++ means this in Lean" cannot be proved: the C++ standard is
  prose, and the compiler, run, is the judge (SE1/T11). It is a K4. The set of witnesses *is* that
  K4 made executable: per accepted construct, a pair (a C++ claim, its owed Lean statement) with the
  shake that flips it, both verdicts checked, the Lean by the kernel and the C++ by running it. It
  is never finished (no set of witnesses proves the K4), but each witness is a place it could have
  been seen false and was not, and a construct with no witness is one where it could not have been.

  Amended: see "Amended after review", (7) and "Framing": the limits no witness reaches, and the
  witness set as a regression suite beside adversarial play.
- **The meaning table.** Each row gains its witness set beside `Green` and `Meaning red`: a row
  cited `C24@2` names the witnesses it was checked by, and a new version of the row runs them again.
  A row with no witness is a construct whose meaning is unwitnessed: accepted on trust, and
  countable, as the table counts rows with no meaning red today. The two columns are the two sides
  of one check: a meaning red changes the row's Lean and asks the comparison to notice; a witness
  changes the C++ and asks the verdict to follow. `prover/measure/mutate.py`'s mutations of a row
  then measure its witnesses too: a mutant that no witness of its row flips the verdict of is a
  witness set too weak (`docs/MEASURE_comparison.md` measured the comparison the same way).

  Amended: see "Amended after review", (5): coverage is derived from the reader's branches, not only
  from the hand-made table's rows.
- **The READING line.** `reading checked` proves the tree is the tokens (`M_text`) and the model is
  `Cxx.exec` of the tree (`M_agrees`), so what is left is the K4 itself, one clause of `Cxx.lean` per
  construct; the witnesses test exactly those clauses. `reading trusted` leaves the reader in too,
  and there a witness tests the reader and the row together. Neither line says today whether the
  rows a class rests on are witnessed; the bundle could list the rows it cites with none
  (a suggestion, not decided).
- **The hunts.** `hunt_names.py` already makes the "proved false" half: `¬ Owed` at the values that
  make a seeded claim false. `hunt_code.py`'s consistent rename is a staying witness for every name,
  generated. Both become generators of the witness set, as above.
- **Cost and order.** The shake's harness is unchanged by this; what changes is what it is for and
  how it is counted. The witness set starts as item 69's: drop the cast and `uint8_t → uint16_t`
  (flipping), a parenthesis that groups nothing (staying). It grows per construct family, the
  claims reader's rows (F, and the A rows it reads) first, then family 1 of `Cxx.exec` (whose
  readings are checked, so a witness there tests `Cxx.lean` alone), then the rest of `reader.py`.
  Done, for the claims reader, is every construct it accepts with a flipping witness or on the
  no-change list with a staying one (queue item 70).

  Amended: see "Amended after review", (1, 2) and (4): `uint8_t → uint16_t` is not a flipping
  witness, and the claims reader's done is the amended one (queue items 70 to 76).

### Witnesses in C++ (the owner, 2026-12-17)

The owner, 2026-12-17, verbatim, on the witness set above: "that's probabaly a lot of proofs, but it
sounds parallelizable, and it seems like the artifact in sight: a cleanly auditable system. One more
lift: if the tests were C++, the auditor does not need to know lean; they need to read C++. This is a
real win."

So the aim is named: **the artifact in sight is a cleanly auditable system**, and its first instance
is this: an auditor who reads C++ only can audit the meaning of the claims generator. What it means,
checked against this proposal and `prover/README.md` (read, not run):

- **Witnesses are written in C++**, in the vocabulary of a claims file (`model/forall.h`: `CLAIM`,
  `all<T>()`, `HOLDS`), which an auditor already reads to know what is proved of a class. Per
  witness: a C++ claim, its shaken twin, and each one's expected verdict in C++ terms: *holds*, or
  *fails*, and where (`HOLDS( ... )` at `value = 1101`). The tooling runs the prover on each and
  checks that its verdict matches: PROVED for *holds*; for *fails*, `¬ Owed` proved by Lean (as
  `hunt_names.py` does today) and the C++, run at the named values, false at the named `HOLDS`. The
  auditor reads only C++: whether each expected verdict is right, which they can also check by
  running it. The owed Lean statements are checked by the kernel and need never be read for the
  meaning audit.

  Amended: see "Amended after review", (1, 2) and (3): witnesses pin values, run whole on both
  sides, with pointwise agreement as the oracle and no expected verdict from the prover or the
  author; `∀` witnesses are readable exemplars only.
- **The asymmetry.** Running C++ can show *false* (one counterexample) over any domain, but *true*
  over a large domain only by running all of it. So a flipping witness is chosen so that its false
  side is shown by a C++ counterexample it names, or lies over a domain small enough to run whole
  (a `uint8_t`, `all<bool>()`, `all<T>( a, b )` with a short range); its true side is the prover's
  PROVED, and the C++ run at the edges run small takes today and at seeded middle values (question 3)
  finds no counterexample. Naming the counterexample matters: item 69's 1101 is not among the edges
  run small takes, so a witness that only sampled would depend on luck.

  Amended: see "Amended after review", (3): both sides run whole in C++; the true side is no longer
  the prover's PROVED.
- **What the auditor then trusts that is not C++:** the Lean kernel; the audit of axioms (that the
  proofs use only the axioms the audit allows); and the tool that compares verdicts, which is small
  and is itself a candidate for witnesses (a witness whose expected verdict is wrong on purpose must
  be reported).
- **Parallel.** Each witness is independent: one per construct property, generated and checked in
  parallel; Haiku per witness where a proof of `¬ Owed` or of the true side is needed (the draft
  proves most, as it does claims today), and `burst run --isolated` for the runs. Rough size for the
  claims reader, inferred from the meaning table's F section (17 rows) and the constructs
  `claims_reader.py` accepts in `cond` and `number` (six comparisons, `&&` `||` `!`, `+ - % &`, `?:`,
  literals, the casts `strip` steps, five unsigned widths and `bool`), not counted by a tool: **30 to
  40 witnesses** at one per row, **80 to 150** at one per property the row depends on (question 4).
  Cost in agent time, in parallel, inferred: 2 to 4 agent hours for the verdict-comparing tool and
  the first witnesses (item 69's), then 2 to 6 agent hours for the claims reader's set, most of it
  run at once; `reader.py`'s rows (A to D, 100 rows) are more, family by family, not estimated.
- **Where they live** is a proposal (question 5): one C++ file per meaning-table row, its claim and
  shaken twin each with its expected verdict.

Amended: see "Amended after review", "Framing": the aim also says what the witness set does not do.

### The trust layer (the owner, 2026-12-17)

The owner, 2026-12-17, verbatim, on witnesses in C++: "The trust layer: there is a lean proof of
this (or counterexample). Like the C++ compiler, you would need to trust the lean executor, but you
don't have to read the proof. It is not perfect, but the seams are pretty small, and auditable in
tiny parts."

The seams an auditor of the meaning then trusts, each checked against the repository on 2026-12-17
(read, not run; *(inferred)* where nothing yet exists to check):

| Seam | What it is, and where | Size | Audited in a tiny part by |
|---|---|---|---|
| 1. The Lean kernel | Trusted as the C++ compiler is: not read. Pinned to Lean 4.36.0 by version and SHA-256 per platform (`tools/lean.sh`); `prover/prove.sh` has the kernel check each proof a second time with `leanchecker` (line 121) | Lean's kernel, not ours | its version pin and digest, one line each; a change of Lean is a change to `tools/lean.sh`, seen in review |
| 2. The axiom audit | Which axioms a proof may rest on: `allowed` in `prover/Audit.lean` (line 19), `propext`, `Classical.choice`, `Quot.sound`; so no `sorry`, no axiom of the proof's own, no `native_decide` or `bv_decide` | `Audit.lean`, 70 lines, written by hand once | reading those 70 lines; `prover/judge.sh` holds the compiled audit to the interpreted one, word for word, on every proof it audits |
| 3. The verdict-comparing tool | Checks the prover's verdict against each witness's expected one: PROVED for *holds*; `¬ Owed` proved and the C++ false at the named `HOLDS` for *fails*. Not built: QUEUE item 70 (d) | small *(inferred: not written yet)* | a witness whose expected verdict is wrong on purpose, which the tool must report |
| 4. The C++ compiler and run | The judge of the C++ side (SE1/T11): the claims are compiled and run small under `-fsanitize=address,undefined -fno-sanitize-recover=all` (`prover/prove.sh`, lines 108, 304, 369). `$CXX` defaults to `c++` (line 18) and is not pinned | the compiler, not ours, as for any C++ | running the witness's C++ oneself, at the values it names; the sanitizers stop a run on undefined behaviour or a memory error rather than let it print an answer |
| 5. Each witness's expected verdict | *holds* or *fails* (and where), written in C++ in a claims file's vocabulary (`model/forall.h`: `CLAIM`, `all<T>()`, `HOLDS`). Where they live is open question 5 (one C++ file per meaning-table row, proposed) | a few lines a witness; 30 to 40 witnesses for the claims reader *(inferred, above)* | the auditor reads each one in C++, and may run it |
| 6. Coverage | Each construct a reader accepts with no witness is listed as unwitnessed, never silent: the meaning table (`docs/PROPOSAL_meaning-table.md`, 126 rows) gains a witness set per row and a count of rows with none, as "The counts" there counts rows with no meaning red today. Not built *(inferred: the column does not exist yet)* | one count, and the list behind it | reading the list: a construct on it is accepted on trust, by name |

No longer in the auditor's path: reading any Lean proof (the kernel and the audit stand for it),
and, once QUEUE item 70 is done, reading the claims generator's Python line by line.

Amended: see "Amended after review", (1, 2), (3), (5) and (6): seam 3 compares pointwise, not by
verdict; seam 4's compiler is pinned; seam 5 holds no expected verdict; seam 6's coverage comes from
the reader's branches; and the table gains the review's seams. And (7): the limits are stated beside
"No longer in the auditor's path".

### Amended after review (the owner, 2026-12-17: "accept.")

The owner, 2026-12-17, verbatim: "accept." It answered the principal's recommendation: "accept the
amendments, and let (a) start in the claims reader as soon as the casts fix merges." Here (a) is the
static check (queue item 70), and the casts fix is item 69's, on the branch `prover-claims-casts`.

An independent soundness review (Claude Fable, 2026-12-17, given this proposal and the code, not the
principal's conclusions; `docs/reviews/2026-12-17-tree-shake-soundness.md`) found the static check
sound and the witness set, as first decided, not sufficient: a C++-only auditor can be shown an
all-green witness set over a reader that misreads the witnessed construct. Each finding below is
mapped to one amendment, its reason, and the decided text it changes. All are in force from
2026-12-17. The decided text above is left as written, as history, with an "Amended" line under each
part an amendment changes; where the two disagree, this section wins. Proposed on 2026-12-17 as
"Proposed after review (awaiting the owner)".

- **First, unchanged (what the review found strong).** Land the static no-drop check over nodes
  first, as decided: it is universal, runs on the real claim, needs no Lean, and would have refused
  item 69. *Changes:* nothing; it sets the order in "Cost and order" (the static check before any
  witness). Queue items 70 (the claims reader) and 71 (`reader.py`).
- **(1, 2) The oracle: pin values, not verdicts.** Witnesses run on fully run domains (singleton or
  small ranges, at seeded and boundary points, e.g. `all<uint32_t>( 1101, 1101 )` and 1229), and the
  oracle is pointwise agreement of the C++ and the owed statement there; `∀` witnesses are kept as
  readable exemplars only. Still C++ only for the auditor. *Reason:* a `∀` "fails" carries about one
  bit, and a 16-bit or 7-bit misreading of a cast passes item 69's witness as decided; the
  `uint8_t → uint16_t` twin fails too, at 65613, so it flips pointwise, not as a verdict.
  *Changes:* "Witnesses in C++" (the per-witness verdict and "The asymmetry"), seam 3's row, and
  "flipping" for `uint8_t → uint16_t` in "The broadest form", "Cost and order". Queue items 72
  and 73.
- **(3) Both sides run whole.** Every witness, both twins, runs whole in C++ (2^32 is seconds), so no
  expected verdict comes from the prover or the author; LEFT counts as red. *Reason:* only "fails"
  bears on soundness; a "holds" checked by PROVED rests on the generator under audit and the author's
  reading, and authors keep what proves. *Changes:* "The asymmetry" ("its true side is the prover's
  PROVED"), seams 3 and 5. Queue item 73.
- **(4) Per-claim translation validation.** On every consumer claim, each number-valued subterm of each
  `HOLDS` is evaluated in C++ and by `decide` on the owed term at seeded middle values; flip-ability
  is stated to be neither necessary nor sufficient, and combinations of constructs are covered by this,
  not by per-construct witnesses. *Reason:* the rule is existential over contexts and soundness is
  universal; the reader is context-dependent by design (`compare`'s `at_least`, `value`'s same-width
  drop, `carried`'s position rule). *Changes:* "The broadest form" ("The rule": "a node that no shake
  can flip any verdict through is meaning dropped", read as the test of meaning) and its done sentence
  for the claims reader. Queue item 74.

  Amended: see "Rows are compositional (the owner, 2026-12-17)": combinations follow by composition,
  not by this check; the proposed note there would keep (4) only to find non-compositional places.
- **(5) Coverage derived from the reader.** Branch coverage of `claims_reader.py` under the witnesses,
  and per consumer claim, the branches it took that no witness took. *Reason:* the meaning table is
  hand-made, so a reader branch with no row is silent, and a node "consumed" may still have its value
  ignored. *Changes:* seam 6's row (coverage by meaning-table rows) and "The meaning table". Queue
  item 75.
- **(6) Seams added to the trust layer, as rows (queue item 76).** `prover/claims.py` (tree to Lean) and
  `prover/ProocCore.lean` / `prover/Prooc.lean`; the class reading behind `Ask`; that the proved
  theorem is exactly `¬ Owed` / `Owed` of that file; the reader's hash in the bundle, so witnesses and
  the consumer's proof ran the same reader bytes; the compiler pinned and the platform named (an LP64
  literal's type, `width` from `get_size`). *Reason:* witnesses test these only jointly with the
  reader, or not at all. *Changes:* the trust layer table (rows added), and seam 4 (`$CXX` not pinned).
- **(7) Limits stated plainly.** No witness reaches: true statements over 64-bit domains; undefined or
  implementation-defined behaviour the sanitizers miss; a `HOLDS` never reached at run time, which
  counts as "holds"; vacuity, where a misread bound or carried hypothesis makes every "holds" green and
  only a "fails" twin in that same context catches it. *Reason:* an unstated limit reads as coverage.
  *Changes:* "The executable K4" (adds the list) and "No longer in the auditor's path". Queue item
  76.
- **Framing.** The witness set is a regression suite for the K4; adversarial play (which found item
  69) is the search no witness set replaces, and is kept. *Reason:* witnesses check the cases someone
  imagined. *Changes:* "The executable K4" and the aim "a cleanly auditable system" in "Witnesses in
  C++", which says what the suite does not do.

### Rows are compositional (the owner, 2026-12-17)

The owner, 2026-12-17, verbatim, two lines on this proposal's meaning rows, in reply to the
principal's example of an `if` row whose meaning was wrongly given as "if ⟦c⟧ then ⟦A⟧ else ⟦B⟧" for
`if (c) A; B`:

> "it seems the fundamental claim is on if (c) A; B. which does not mean if [c] then [A] else [B] (no else in the C++). The > parse is a different claim."

> "the combination is not there. it is implied by the proofs of the others."

What they mean:

- **A row is one construct, its meaning in terms of its children's meanings only.** As the
  principal now states the example: `⟦if (c) A; B⟧ = (if ⟦c⟧ then ⟦A⟧ else skip) ; ⟦B⟧`. "then …
  else B" holds only when A leaves (a `return`): a consequence of two rows (`if`, `return`), not the
  meaning of `if`. A row's witnesses hold every other construct as simple as possible (a bool
  condition, an A that does not leave):
  `uint32_t step( bool c ) { uint32_t y = 1; if ( c ) y = 2; return y + 10; }` with
  `step( false ) == 11` and `step( true ) == 12`, which separate the correct meaning from "else B",
  A always, A never, and inverted. `>` is its own row with its own witnesses.
- **Combinations are not witnessed: they follow by composition** from the rows' meanings, as the
  Lean semantics composes. That holds exactly when the translation is compositional: each node's
  meaning a function of its own construct and its children's meanings, with no dependence on
  context.

The owner, 2026-12-17, verbatim, continuing:

> "composition is tested the same way: A; B;"

What it means:

- **Sequencing is a row like any other:** `⟦A; B⟧ = ⟦A⟧ ; ⟦B⟧`, witnessed by value-pinning C++ with
  A and B as simple as possible, so that each misreading gives a different value:
  `uint32_t seq() { uint32_t y = 1; y = y * 3; y = y + 5; return y; }` with `seq() == 8`; B before
  A gives 18, A dropped gives 6, B dropped gives 3. (`*` and `+` are their own rows.)
- **So composition is witnessed, not assumed.** Statements compose through the sequencing row;
  expressions compose through each row's child slots (a row's witnesses put simple children in its
  slots, and the static check shows every child is used). With every row, sequencing included,
  witnessed and the translation compositional, a combination's meaning follows; no separate
  combination check is needed.

#### Proposed (awaiting the owner): compositionality as the rule, and amendment (4)

Under the owner's rule, every place the translation depends on context is a refactor signal. The
review (finding 4) found the claims reader context-dependent today, on `prover-claims-casts`:
`compare` peels widening conversions and re-widths literals by the other side; `value` drops
same-width conversions; `carried` reads a loop's trailing `HOLDS` by position and by whether they
name the loop variable. Each such place is to be made compositional, or its context made its own
row with its own witnesses.

Recommendation (the principal): compositionality becomes the rule, and a requirement of the meaning
table. Amendment (4), per-claim translation validation, becomes only the search for
non-compositional places (the three the review found, above), run until none remain, then dropped:
it is not a check on combinations, since composition is witnessed by the sequencing row and the
child slots, the owner's "composition is tested the same way: A; B;". Queue item 74's done sentence
would change accordingly; drafted here, not applied to the queue:

> every context-dependent place in `claims_reader.py` (the review's finding 4: `compare`'s widening
> peel and literal re-width, `value`'s same-width drop, `carried`'s position rule) is made
> compositional or is its own row with its own witnesses; per-claim translation validation (each
> number-valued subterm of each `HOLDS` evaluated in C++ and by `decide` on the owed term at seeded
> middle values) runs on every consumer claim, as the search for non-compositional places and not as
> a check on combinations, until it finds none, and is then removed; item 69's claim with item 69's
> fix taken out is seen red while it runs

### The identity steps (the owner, 2026-12-17; question 1)

Asked question 1 ("Is the rule over nodes, with a short list of identity steps … each stated in the
meaning table with its reason?"), the owner, 2026-12-17, verbatim: "yes." Before answering he asked of
the pointer cast: "proven correct?"; and of the parenthesis: "i agree about parenthesis". The answer
was given on these terms, as the principal put them to him:

- **The rule is over nodes.** Every cursor a reader parses is consumed by a node of the tree read, or
  is an identity step of the list below, or the read is refused.
- **The identity list** is a parenthesis, plus the four steps queue item 70 built in
  `prover/claims_reader.py` `step()`: *same type* (`const` aside), *same bits*, *widened to compare*,
  *part of a type*.
- **No general pointer cast.** A pointer conversion is an identity step only when the pointee type is
  the same apart from `const` (the address kept, nothing read as another type); any other (to a base,
  to `void*`, between unrelated types) is consumed by a node that says it, or refused.
- **Each step gets a witness** (queue items 72 to 76) and, where `Cxx.lean` can state it, a
  kernel-checked lemma (queue item 86). "A member that holds no state", in the question as asked, is
  not on the list.

## The owner's words

The owner, 2026-12-17, verbatim, on the false PROVED found in play (a cast in a claim dropped by
`prover/claims_reader.py`'s `strip`: queue item 69; `docs/play/2026-12-17-fool-the-prover.md` on the
branch `play-fool-the-prover`):

> "ok, the hole---to me---is the tree shake idea, any non-comment code parsed must move the tree, and a test shows the movement correct."

> "i have not talked about this before, but dart does this for dependency inclusion."

## The idea in three sentences

Dart's tree shaking keeps only the code reachable from the entry point and drops the rest; here it
is turned around: **nothing the reader parses may be dropped**. Every part of the C++ that a reader
turns into a statement must reach a node the translation *uses*, and anything it steps through,
skips or ignores is refused unless the step is one of a short list whose meaning is stated and
checked (a static check, on every run). And **a test shakes the C++**: per kind of construct, change
one thing (a type, an operator, a literal, a cast), and the owed statement must move, and move to
what the moved C++ does when both are run at seeded values in the middle of each range as well as
at its ends.

## The principal's reading, checked against the code

The principal's reading (in the brief) holds in outline. Four places where the code says otherwise:

1. **Tokens are not enough; it has to be nodes.** An implicit conversion has no tokens: libclang
   gives it as an `UNEXPOSED_EXPR` whose extent is its child's. A rule over tokens alone ("every
   non-comment token reaches a used node") sees every token of `uint8_t b = value;` used by the
   declaration and the name, and misses the narrowing between them. So the rule is over cursors:
   every cursor in the read extent is consumed, and a cursor's *own* tokens (its extent less its
   children's: a cast's `static_cast < uint8_t > ( )`, a paren's `( )`) are covered by it. The
   owner's words ("any non-comment code parsed must move the tree") read this way already: code
   parsed is the tree, not only the text. (In claims, the one place a claim's own number is made,
   `kept`, compares the variable's type to the method's result and refuses a difference
   (`claims_reader.py` line 746), so the narrowing through a local is closed there: read, not run.)

2. **"Stepped through is refused" is too strong as worded.** Read strictly it refuses every
   parenthesis and every read of a variable (an lvalue-to-rvalue `UNEXPOSED_EXPR` of the same type).
   The rule that fits the code: a step-through is allowed only as one of a few *identity* steps,
   each with a stated reason that is checked, not assumed:
   - *a parenthesis*: its only meaning is grouping ([expr.prim.paren]/1), and Clang has already put
     the grouping into the tree's shape. Shown, not assumed, in two ways: where the reading is
     checked, `Cxx.lean` says it in one clause (`.paren e => eval s e`) and `M_text` proves the tree
     prints the parentheses where the text has them, so a tree of another grouping cannot pass; where
     it is trusted, the shake (below) drops a parenthesis that matters (`(a + b) * c`) and must see
     the statement move, and drops one that does not (`(a) + b`) and must see it stay.
   - *an `UNEXPOSED_EXPR` of one child whose canonical type is the child's*: a read, a temporary's
     cleanup, a copy. Checked by comparing the two types; of another type it is a conversion and is
     read as one (`Conv`, as `reader.py` does) or refused. `reader.py` already records this (`Conv(...,
     same=...)`); `claims_reader.py` does not look.
   - *a member skipped by kind with a reason* (`reader.py` around line 3593: access specifiers,
     typedefs, `static_assert`, `final`): consumed as "no state", each kind named in one list.
   Every other step is refused. A cast is never an identity step: it is read as the conversion it is
   (meaning table A5) or refused.

3. **A byte-identical statement is the hole's signature only when the shaken C++ runs otherwise.**
   Dropping a parenthesis that changes nothing must leave the statement identical, and that is right.
   And not every shake of the play's claim catches it: `77 → 78` and `!= → ==` both move the statement
   (`77#32` becomes `78#32`), so they pass. The shakes that catch item 69 are *drop the cast* and
   *`uint8_t → uint16_t`*: the C++ changes at 1101 (false before, true after), the statement does not. So the
   test is: if the shaken C++ differs from the original at some sampled value, the statement must
   differ; and, stronger, each statement must agree with its C++ at every sampled value. Agreement
   implies movement wherever the samples see a difference; the byte-identical check is the cheap
   filter that needs no Lean run. Agreement alone, on the claim unshaken, would also have caught item
   69: about one random `uint32_t` in 256 has low byte 77, and almost all are past 1000.

4. **Where the reading is checked, the rule is a property of `Cxx.lean`, not of a reader.** For a
   class whose reading is checked (`READING C: reading checked`, family 1: Gauge, Bits, Jar), `M_text`
   proves the tree prints as the method's tokens, so every token is under a node; and `Cxx.eval` /
   `Cxx.exec` are total over the tree's constructors, so every node is consumed. A cast has no
   constructor in `Cxx.Expr`, so no tree prints its tokens and the reading stays trusted (read, not
   run). The rule there becomes "every field of every constructor of `Cxx.Expr` and `Cxx.Stmt` is used
   by `eval` or `exec`, or is printed only", and it has one intended exception: `Expr.name`'s `word`
   is printed but not used by `eval`, which uses the declaration `d`. That is right, and it is the
   shake's dual: renaming every declaration together must *not* move the meaning (`hunt_code.py`
   already checks that the reader reads such a rename the same).

## Where the readers step through nodes today

Read, not run; "possibly the same hole" means a construct read by the same line as item 69's that
no run has shown proved falsely.

| Where | What it steps through | Under the rule |
|---|---|---|
| `claims_reader.py` `strip` (line 38), used at 19 places | `UNEXPOSED_EXPR`, `PAREN_EXPR`, `CXX_STATIC_CAST_EXPR`, `CXX_FUNCTIONAL_CAST_EXPR`, past `TYPE_REF`s | casts: refused, or read as a conversion to the type's width (item 69's fix); `UNEXPOSED_EXPR`: an identity step only at the same canonical type; paren: an identity step. Item 69 is refused statically: the cast's own tokens are covered by no consumed cursor |
| `reader.py` `expr` (lines 1377 to 1393) | nothing: `Paren` and `Conv(cast=...)` are nodes | conforms; consumption is already recorded in the node (`place=`) |
| `reader.py` `cond` (lines 1570 to 1583) | a paren (counted, `parens += 1`); a bool conversion (read as `NonZero`); in a class template, an `UNEXPOSED_EXPR` of unknown type stepped (line 1576) | the first two conform; the third needs a stated reason or a refusal |
| `reader.py` line 745 (the index of text from a string) | casts and `UNEXPOSED_EXPR`, then requires the inner value to be 64-bit unsigned | a narrowing cast of a 64-bit value would be stepped and dropped: possibly the same hole |
| `reader.py` line 2686 (an `assert`'s test) | `static_cast`, C-style casts, parens, `UNEXPOSED_EXPR` | the assert macro's own cast to `bool` is an identity at a `bool` test; a cast the user wrote inside the assert would be dropped: possibly the same hole |
| `reader.py` line 3304 (a method that returns a field) | casts of every kind, `UNEXPOSED_EXPR` | `return static_cast<uint8_t>( f )` may be taken for a getter of `f`: possibly the same hole |
| `reader.py` lines 2059, 2129, 2267, 2407, 2553, 2580 (places handed to `memcpy`, `memset`, a function's state) | pointer casts, C-style, `reinterpret_cast` | a cast of an object pointer keeps the address ([expr.static.cast]/13, [conv.ptr]/2): an identity step if the type is a pointer, refused if not (through an integer, say) |
| `reader.py` one-child `UNEXPOSED_EXPR` loops (lines 693, 1334, 1750, 1757, 2162, 2215, 2249, 2513, 2525, 2531, 2596, `bare` at 2918) | temporaries' cleanups, reads | an identity step at the same canonical type; refused otherwise |
| `reader.py` one-child `CALL_EXPR` (lines 1091, 1827, 1901, 2173) | an implicit copy or move construction | an identity step at the same class |
| attributes | `reader.py` reads `CXX_FINAL_ATTR` alone (line 3598); what it does with `[[nodiscard]]`, `[[likely]]` and the like (libclang gives most as `UNEXPOSED_ATTR` or not at all) is not known: not checked | each consumed by a named list ("means nothing to the model") or refused |
| `reading.py` / `cxxtree.py` (checked) | nothing a token can hide in: `M_text` | conforms; the rule is the property of `Cxx.lean` in point 4 |

How to record consumption, cheaply: `reader.py`'s nodes already carry `place=where(c)` (153 places);
if a node kept its cursor's extent rather than only its line and column, the consumed set is the
nodes' places, and the check is one pass at the end of a read: every non-comment token of the read
extent lies in some consumed cursor's own tokens, and every cursor in the extent is consumed or is
an identity step of the list. `claims_reader.py` keeps no places (0 `place=`) and would gain them.

## A test shows the movement correct

Per kind of construct the readers read (the meaning table's rows are the list), a few shakes, each a
one-token or one-node change of a seed C++ text:

| Shake | Example | The statement must |
|---|---|---|
| a type's word | `uint8_t → uint16_t`, `uint32_t → uint64_t` | move, and agree |
| an operator | `!= → ==`, `+ → -`, `< → <=` | move, and agree |
| a literal | `77 → 78` | move, and agree |
| drop or add a cast | `static_cast<uint8_t>( v ) → v` | move where the cast narrows; agree |
| drop or add a parenthesis | `(a + b) * c → a + b * c`; `(a) + b → a + b` | move in the first; stay in the second |
| rename every declaration together | `value → v2` throughout | stay (the dual; `hunt_code.py`'s rename) |

The oracle is not the reader. Both texts, original and shaken, are compiled and run at seeded
values: each range's ends (what run small takes now) **and** random values from its middle; and the
owed statement of each is evaluated in Lean at the same values (`decide` of the instance of each
`∀`). The test passes when, for each text, statement and C++ agree at every value; and it records
whether the statement moved, so that a shake whose C++ differs and whose statement is identical is
reported as such without running Lean. For classes, `compare.py` already runs the model against the
C++ on a seeded script with half the numbers large; a shake there is the same run on the shaken
class. For claims nothing does this today: the shake's agreement is the comparison claims lack.

## Relation to what exists

- **`M_text`** shows every token is *in* the tree; it does not show the meaning *uses* it. With
  `Cxx.exec` total over the tree it does, so for checked readings the static consumed-node check is
  redundant: it is for the trusted readers (`reader.py` beyond family 1, `claims_reader.py`).
- **`M_agrees`** shows the model is `Cxx.exec` of the tree; the shake tests the other half, that
  `Cxx.exec` (or a trusted reader) says what C++ does, by running C++. So the shake is also a test of
  the one K4 the meaning table leaves, "`Cxx.exec` says what C++ says".
- **The `READING` line** says which classes are checked. A claims file has no such line; the play
  note suggests "reading checked" for claims. If claims are one day read checked, the static check
  becomes redundant for them too, and the shake stays as the test of the semantics.
- **`compare.py`** is the shake's oracle for classes, already. The shake adds the input's mutation;
  it would not make `compare.py` redundant.
- **Mutation testing (SE1/T10)**: `prover/measure/mutate.py` mutates the *meaning* (a row's Lean) and
  asks whether the comparison notices; the shake mutates the *input* and asks whether the statement
  notices. They are the two sides of one measurement, and neither replaces the other.
- **The hunts**: `hunt_names.py` asks Lean for `¬ Owed` at the values that make a seeded claim false;
  `hunt_code.py` checks a rename reads the same. Each is a shake harness for names. The shake
  generalises them to every construct; they become two of its generators, not redundant.
- **The meaning table** gives the list of construct kinds to shake, and is where the identity steps
  of point 2 belong, each as a row with its clause of the standard.

What it would make redundant: nothing that exists now. What it would make unnecessary to find again
by play or review: every dropped node of a trusted reader (statically), and every reader whose
statement does not follow its C++ at a middle value (by the shake).

## Cost and order

Ranges, in agent time, inferred from the sizes above, not measured:

1. **The static check in `claims_reader.py`** (places kept, the consumed set, the identity list, red
   cases for each of `strip`'s four kinds): range 2 to 4 agent hours. It lands with or just after
   queue item 69's fix, which it would have caught.
2. **The static check in `reader.py`** (about 40 sites above, extents in `place=`): range 1 to 2
   agent days. It will refuse some consumer code that reads today (a cast stepped at line 745, 2686
   or 3304): announced as a refusal (REQ13/CON-2; a MAJOR version under queue item 66).
3. **The shake harness** (the generator per construct, the Lean evaluation of a statement at values,
   the C++ run; for classes through `compare.py`): range 1 to 3 agent days, the claims half first.
   Under the broadest form (Decided) its output is the witness set, recorded per row of the meaning
   table, starting from item 69's three shakes. Witnesses are C++ files (Decided, *Witnesses in
   C++*): the harness writes each claim and its shaken twin with its expected verdict, and a small
   tool compares the prover's verdicts with them; for the claims reader, 30 to 40 witnesses at one
   per row, 80 to 150 at one per property, 2 to 6 agent hours in parallel after the tool (inferred).
   A witness per row of the rest of the table is more work beyond this range, family by family (not
   estimated).

   Amended: see "Amended after review": the harness's oracle is pointwise agreement at seeded and
   boundary values, witnesses run whole on both sides with no expected verdict, and the comparing
   tool compares C++ and owed statement pointwise; per-claim translation validation, coverage from
   the reader's branches and the trust layer's added seams are queue items 74 to 76 (not estimated).

Among the rows, the first witnesses are item 69's cast, `if`, and sequencing (`A; B`, "Rows are
compositional"), since every combination's meaning rests on sequencing and the child slots.

The static part can land first, and alone: it needs no Lean and no compiler run. All of it is a
prover change, so it is batched after the batches in flight (prover-needs-typedef,
prover-replay-key, consumer-names, prover-claims-casts), and replayed against consumers' proofs at
their pins (replay, then repair).

## For the owner (open: 3, 4, 5)

Questions 1 and 2 are answered (below). Question 1 changes what is built first (the shape of the static
check); question 3 changes only where the checks run, though its last part is the cheapest first
step of all; question 4 changes how many witnesses a row needs; question 5 where they live. Each
was re-read against the amendments on 2026-12-17; where a recommendation changed, it says so.

1. **Is the rule over nodes, with a short list of identity steps (a parenthesis; a conversion to
   the same type; a pointer cast; a member that holds no state), each stated in the meaning table
   with its reason?** Recommendation: yes. Over tokens alone it misses implicit conversions (point
   1); with no identity steps it refuses every parenthesis and every read of a variable (point 2).

   **Answered**, the owner, 2026-12-17: "yes.", on the terms in *Decided*, *The identity steps*: over
   nodes; a parenthesis and item 70's four steps; no general pointer cast (a pointer conversion only
   to the same pointee apart from `const`); a witness per step and, where `Cxx.lean` can state it, a
   kernel-checked lemma (queue item 86).
2. **May the static check land first, in `claims_reader.py` with item 69's fix, and `reader.py`
   after?** Recommendation: yes. The claims reader is where the hole was found and is 760 lines;
   `reader.py` is 4,022 and will refuse some consumer code, which has to be announced.

   **Answered**, the owner, 2026-12-17: "accept.", to the principal's recommendation: "accept the
   amendments, and let (a) start in the claims reader as soon as the casts fix merges." So the
   static check lands first in `claims_reader.py` once `prover-claims-casts` (item 69's fix) merges
   (queue item 70), and in `reader.py` after (queue item 71).
3. **Is the shake a check on every run, or a test in the full run like the hunts?** Recommendation:
   the static check on every run; the shake in `test_prooc.py`'s full run, seeded; and, separately and
   cheaply, run small of a claim taking seeded middle values too, on every run, which alone would
   have caught item 69.

   Recommendation changed by amendment (4), 2026-12-17: the last part becomes the per-claim
   translation validation (queue item 74), on every proof of a consumer claim: each number-valued
   subterm of each `HOLDS` evaluated in C++ and by `decide` on the owed term at seeded middle values.
   It does what run small at middle values would have done, and more, and it runs where a false
   PROVED is made. The static check stays on every run; the shake and the witnesses, which run whole
   (amendment (3)), stay in the full run, seeded.
4. **Is one flipping witness per row enough, or one per property the row's pattern depends on?** A
   row is a construct kind, but its meaning turns on properties (a cast's target width, a type's
   signedness, `volatile`): item 69's cast would have a witness at `uint32_t → uint8_t` and still
   none at `uint64_t → uint32_t` if one per row were the rule. Recommendation: one per property the
   pattern names (the meaning table's check 3 already asks every property be named or refused), so
   the witness set and the allow-list of properties are the same list; one per row as the first
   step, item 69's first.

   Recommendation changed by amendments (1, 2), (4) and (5), 2026-12-17: the question is no longer
   one *flipping* witness, since flip-ability is neither necessary nor sufficient. Still one per
   property the pattern names, now as value-pinning witnesses whose seeded and boundary points tell
   the properties apart (for a cast's width, 1101 and 1229 separate 8, 7 and 16 bits); and "enough"
   is then read off the reader, not the row: the branches of `claims_reader.py` no witness took
   (queue item 75). One per row first, item 69's first, as before.
5. **Where do the C++ witnesses live, and how is an expected verdict written?** A new directory is
   the owner's to accept. Recommendation: `prover/witness/`, one file per meaning-table row named by
   its ID (`F8.cpp`, `A5.cpp`), each a claims file of the row's claims and their shaken twins. A
   claims file may hold at file scope only `#include` and `CLAIM` (`prover/README.md`, notice of
   2026-12-16), so the expected verdict cannot be a new file-scope line without a grammar change.
   Recommendation: the verdict as a macro in the claim's body that `model/forall.h` defines, `EXPECT
   ( holds )` or `EXPECT( fails, value == 1101 )`, read by the comparing tool and, run small, run as
   the check that the named values are taken and the claim fails there: a change to the claims
   grammar, batched with the shake (a prover change). The other way, a fixed comment form beside
   each `CLAIM`, needs no prover change but puts the verdict where the prover does not read it.

   Recommendation changed by amendment (3), 2026-12-17: no expected verdict is written, by the
   author or the prover; both twins run whole in C++ and the tool compares each with its owed
   statement pointwise. So no `EXPECT` macro and no change to the claims grammar for it. Still
   `prover/witness/` (a new directory, the owner's to accept), one file per meaning-table row named
   by its ID, each a claims file of the row's value-pinning claims (singleton or small ranges, as
   `all<uint32_t>( 1101, 1101 )`) and their shaken twins.
