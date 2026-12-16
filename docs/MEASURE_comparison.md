# Measure: what the whole-sample comparison catches, row by row

Written by Claude Opus 5.5 on 2026-12-16, on the owner's question ("how much does the comparison
actually catch?") and QUEUE item 64. Run, not read: every verdict below is the output of a run on
the burst server (cpx51), against `origin/main` at 6f5ac80 (the prover is unchanged at 75b4326).
Nothing here changes the prover; the mutations were made in scratch copies and are not committed.

## What was done

For each row of `docs/PROPOSAL_meaning-table.md` (126 rows; exchange claims not enumerated there, so
skipped here), its Lean was changed once, wrong but type-correct where possible, in the way most
plausible as a real translation bug (an off-by-one bound, wrap read as saturate, signed read as
unsigned, an argument order, a state change lost). The change was made where the row's Lean is
written: `model.py`'s emission, or `reader.py`/`cxxtypes.py` where the row is decided there; never
in `Prooc.lean` (each mutation is written inline in the emission instead, so the prelude stays the
baseline's and only the classes the row reaches are rebuilt).

Then, in a copy of its own for each row (14 at once, each under a 2 GB cap):

1. every class of `judge.sh`'s two lists read again (`READ_ONLY=1 prove.sh`);
2. each class whose generated Lean changed (model, owed, comparison, script), and each class whose
   Lean imports one of those, rebuilt: its model, its proof, its claims' proof and its laws' proof
   (no audit, no leanchecker: a mutation adds no axiom);
3. the comparison run as `prove.sh` runs it: `lean --run gen/CDiff.lean` on the baseline's script,
   set against the baseline's C++ output (compiled again where `C_diff.cpp` changed). **Caught**
   means the outputs differ, or the model stops (`MEMORY ERROR`, `inv=0`), as `prove.sh` fails on.

"Proof still passes" is per class whose Lean changed: `y` where its proof, its claims' proof and its
laws' proof all still pass with the mutation, so the prover would say PROVED. **PROVED and not
caught** marks the worst case: the prover says PROVED of the mutated meaning and the comparison does
not object.

One caution on reading `y`. A mutant can be equivalent on every state a class reaches (a saturating
`+` where no sum overflows; a bound relaxed at an index the proof shows is never reached). Then
PROVED is true of that class, and the row is still unpinned: the next class, whose values do reach
the edge, would be proved of the wrong meaning with nothing to object. Which `y`s are equivalent in
that sense was not worked out class by class.

The harness (in the scratch copy, not committed): `measure/mutate.py` (each row's mutation, as text
replacements), `measure/run_row.sh` (steps 1 to 3), `measure/one.sh` and `drive.sh` (a copy per row,
the cap, 14 at once). Baseline: `judge.sh` on the same checkout, 83 PROVED, gen/ as committed.

## Counts

| | Rows | Caught | Missed | No class's Lean changed | Does not type-check | Not measured |
|---|---|---|---|---|---|---|
| A. Expressions | 33 | 12 | 11 | 6 | 1 (A32) | 3 |
| B. Calls | 10 | 1 | 3 | 4 | 1 (B1) | 1 |
| C. Statements | 37 | 14 | 8 | 5 | 0 | 10 |
| D. Declarations | 20 | 4 | 4 | 2 | 0 | 10 |
| E. What is owed | 9 | 0 | 9 (not run) | 0 | 0 | 0 |
| F. Claims | 17 | 0 | 17 (not run) | 0 | 0 | 0 |
| **All** | **126** | **31** | **52** | **17** | **2** | **24** |

A row with two mutations (A23 and A23s; C24 and C24v) counts as caught if either was.

- **Caught: 31 of 126.** Of the 102 rows that are not E or F (and so could be seen by a run), 31.
- **Missed, the Lean changed and the comparison was silent: 26** (A–D). **Missed by construction:
  26** (E, F): the comparison runs `gen/CDiff.lean`, which imports the model and the laws' instances
  only; what is owed and what is claimed are never run (checked: every `import` of `gen/*Diff.lean`).
- **No class's Lean changed: 17.** Of these, 6 have no proved sample that uses the construct at all
  (A7, A22, A29, C11, C12, and C9, below); 11 are used, but no sample reaches the value or shape at
  which the mutation differs.
- **Does not type-check: 2** (A32, B1). Lean's types refuse the mutant; the comparison is not reached.
- **Not measured: 24.** No Lean of their own (C16, C35, C36, D20, B9), binding rather than meaning
  (A8, A9), what is owed rather than the model (D9-D12), binders or types where any wrong one fails
  to type-check (D1, D14, D15, D18), pinned already (C7 by model_wrong, C37 by recur_wrong), measured
  under another row (C26 at C24v; C31, C32 at C1; D17 at D2 and A30), the trusted network (C30), and
  A4 and C5, where no wrong change differs (every expression is already parenthesised; a value
  overwritten whole by the next statement).

The proposal's "6 rows with no sample" (A7, A22, A29, C11, C12, C15 but `exit`) is 6 again here, but
not the same 6. **C9, `while`, has no sample**: no proved class has a `while` (the proposal names
Checksum and Zeros, whose loops are `for`s; the only `while` under sample/ is `do { } while ( 0 )` in
caller.h, which no from/ file reads). C15's `exit` has one (Fuse) and was caught.

## The worst cases: PROVED, and nothing objects

Rows where a class's Lean changed, its proofs all still pass, and its comparison agreed:

| Row | Mutation | Classes PROVED and not caught | Why the comparison is silent |
|---|---|---|---|
| A5 | a signed number widened by zero-extension | Frame, Gather, Twice | no negative value is widened in the scripts (inferred) |
| A23s | signed `<` `<=` compared as unsigned | Frame, frame_begins, Clerk | no negative value compared in the scripts; Clerk is not compared |
| A26 | a number as a condition tested on its low byte | Histogram, Bounds, Pile, Fields, Receiver, Lamp, Tags | no value tested is nonzero with a zero low byte |
| A20 | `>>` by a literal made arithmetic | Fields, Sender, Receiver | no value shifted has its top bit set |
| A1 | a literal loses its top bit | Histogram, Sender, Receiver | (inferred) the literal's top bit never decides a printed result |
| A10 | a class's constant one more | Holder, Clerk, Piece, Tags | the constant decides nothing the script reaches |
| A16, C2, C3 | unsigned `+ - *`, `++`, `+= -=` saturate | 11 classes (A16), Latch (C2), Board, Dial (C3) | no sum overflows in the scripts |
| C13, C18 | a throw (made, or passed on) read as the process ending | Keeper, Opener, Pile; Lowest, smaller, least_or_throw | **the comparison cannot tell**: `gen/*Diff.lean` prints `thrown` for every outcome but `.gave` |
| C29, B4 | an outside function's writes lost; every outside call given the first answer | Gather, Twice, Clerk, Courier | (inferred) nothing printed reads them back |
| C14 | `assert` dropped | Ration, Seats | a proved class never fails its assert: equivalent there |
| C4 | a local's first value dropped (0) | Zeros, Histogram, Checksum, frame_begins, Latch, Fields | the first value is 0 in the script's paths, or overwritten before it is read |
| D5, D16, D6 | the invariant weakened (to True; the parts' left out; `<` as `≤`) | D5: 11 classes | **the comparison cannot tell**: it prints `inv=` of each side, and a weaker model invariant still says 1 |
| A12-A14, A17, A19, A21, B8, C1, C27, C34, D8 | a `none` relaxed (a bound off by one, overflow or division by 0 or a too-wide shift given a value, a `pre` not tested) | Digits, Stamp, Mark, Inbox, Latch, Kept, Key, Envelope, Frame, Histogram, Tags, Twice, Bounds | **the comparison cannot tell, on a proved class**: the proof shows the case is never reached, so no run reaches it either |

The last three lines are the structural result. **Three kinds of wrong meaning are out of the
comparison's reach on any class that is proved**: a `none` relaxed (every bound, every undefined
case: the meaning of "no memory error"), an invariant weakened, and `.ended` and `.thrown` swapped.
Only a meaning red can pin those: a class that does reach the case (an out-of-bounds read, a broken
invariant) whose proof must be seen to fail. Of the 7 meaning reds today, none is of these kinds (by the proposal's table, not read again).

## The table

| Row | C++ construct | Mutation | Classes whose Lean changed | Comparison | Proof still passes | Note |
|---|---|---|---|---|---|---|
| A1 | integer literal | an integer literal loses its top bit (read as if signed, mod 2^(w-1)) | Histogram, Sender, Receiver | missed | y: Histogram, Sender, Receiver | edge: no literal of the scripts' paths has its top bit set where it matters (inferred); **PROVED and not caught: Histogram, Sender, Receiver** |
| A2 | character literal | a character literal taken mod 2^7, not mod 2^w | none | no class changed | - | edge: every character literal in the samples is below 128 |
| A23s | character literal | a signed `<` `<=` compared as unsigned (ult, ule) | Frame, frame_begins, Gather, Clerk, Twice, quick, Tags | caught (Gather, Twice, Tags); missed by Frame, frame_begins, Clerk, quick | y: Frame, frame_begins, Clerk; n: Gather, Twice, quick, Tags | **PROVED and not caught: Frame, frame_begins, Clerk** |
| A3 | `true`, `false` | `true` and `false` as a value swapped (1#8 for false) | Stamp, Histogram, frame_begins, Bounds, Pile, Holder, Gather, Seats, Line, Twice, Fields, append, append_number, Piece, Tags (+ users: larger, Lowest, smaller, least_or_throw, imp_greater, greater) | caught (Stamp, Histogram, frame_begins, Bounds, larger, Pile, Lowest, smaller, least_or_throw, imp_greater, greater, Holder, Gather, Seats, Line, Twice, Fields, append, append_number, Piece, Tags) | y: Stamp, Histogram, frame_begins, Holder, Gather, Seats, Twice, Fields, append, append_number, Piece; n: Bounds, Pile, Line, Tags |  |
| A4 | `( e )` | - | - | not measured | - | `( e )` is written `( e )`, and every expression the writer makes is already in parentheses: no wrong change of it type-checks and differs |
| A5 | integer conversion: implicit, C-style, `static_cast`, functional | a signed number widened by zero-extension (setWidth), not sign extension | Frame, Gather, Twice | missed | y: Frame, Gather, Twice | edge: the scripts never give a negative signed value that is widened (inferred); **PROVED and not caught: Frame, Gather, Twice** |
| A6 | a literal under a conversion | a literal under a conversion saturated to the type, not wrapped | none | no class changed | - | edge: no literal in the samples is converted out of its type's range |
| A7 | a number converted to `bool` | a number converted to bool by keeping its low byte, not by `!= 0` | none | no class changed | - | no sample (the proposal's six) |
| A8 | a local or parameter, by name | - | - | not measured | - | a binding row (which declaration a name is), not a meaning: hunt_names.py and NAME_CAPTURES test it |
| A9 | a field, `f` or `this->f` | - | - | not measured | - | a binding row: `me.f` names the field the reader bound |
| A10 | a `static const` number, a class's constant | a class's constant read one more than its value | Score, Percent, Histogram, Tank, Latest, Water, Tray, Station, Holder, Clerk, Piece, Tags (+ users: Board, Dial) | caught (Histogram, Water, Tray, Station); missed by Score, Percent, Tank, Latest, Holder, Clerk, Piece, Tags | y: Holder, Clerk, Piece, Tags; n: Score, Percent, Histogram, Tank, Latest, Water, Tray, Station | Line skipped: with every constant one more, the reader refuses Line (its loop's bound no longer matches); **PROVED and not caught: Holder, Clerk, Piece, Tags** |
| A11 | a view's length, by its name | a view's length read one less (`size - 1`) | Zeros, Stamp, Mark, Keeper, Label, Opener, Checksum, frame_begins, Inbox, Holder, Digits, Envelope, Kept, Fields, Sender, Receiver, append, append_number, Piece, quick | caught (Zeros, Stamp, Mark, Keeper, Label, Opener, Checksum, frame_begins, Inbox, Holder, Digits, Envelope, Kept, Fields, Sender, Receiver, append, append_number, Piece, quick) | n: Zeros, Stamp, Mark, Keeper, Label, Opener, Checksum, frame_begins, Inbox, Holder, Digits, Envelope, Kept, Fields, Sender, Receiver, append, append_number, Piece, quick |  |
| A12 | `p[i]` of a view | `p[i]` of a view: the bound off by one (index == size reads 0, not `none`) | frame_begins, Digits | missed | y: Digits; n: frame_begins | relaxes a `none`: a proved class never reaches the case, so no run can show it; **PROVED and not caught: Digits** |
| A13 | `a[i]` of an array of the class | `a[i]` of an array of the class: the bound off by one (index == N reads 0, not `none`) | Tally, Stamp, Mark, Board, Shelf, Dial, Histogram, Tank, Inbox, Latch, Seats, Line, Kept, Key (+ users: Keeper, Opener) | missed | y: Stamp, Mark, Inbox, Latch, Kept, Key; n: Tally, Board, Shelf, Dial, Histogram, Tank, Seats, Line | relaxes a `none` (as A12); **PROVED and not caught: Stamp, Mark, Inbox, Latch, Kept, Key** |
| A14 | `at( i )`, `size()` of a `Bytes` or `subarray`; `at( k )` of a `fixed<N>` | `at( i )` of a Bytes: the bound off by one (index == size reads 0, not `none`) | Zeros, Checksum, Envelope, Fields, quick | missed | y: Envelope; n: Zeros, Checksum, Fields, quick | relaxes a `none` (as A12); **PROVED and not caught: Envelope** |
| A15 | `&` `\\|` `^` | `\|` and `^` swapped in the operator table | Bits, frame_begins, Envelope, Head, Fields, Receiver, Key | caught (Bits, Key); missed by frame_begins, Envelope, Head, Fields, Receiver | y: Bits, frame_begins, Envelope, Fields, Receiver; n: Head, Key | **PROVED and not caught: frame_begins, Envelope, Fields, Receiver** |
| A16 | `+` `-` `*` of an unsigned type of 32 bits or more after promotion | unsigned `+ - *` saturate (clamped to the type), not wrap | Tally, Zeros, Ration, Fuse, Frame, Stamp, Keeper, Opener, Histogram, frame_begins, Jar, Water, Tray, Station, Clerk, Meter, Seats, Line, Digits, Courier, Twice, Fields, Sender, Receiver, Key, append, append_number, pour, Piece, quick | caught (Key); missed by Tally, Zeros, Ration, Fuse, Frame, Stamp, Keeper, Opener, Histogram, frame_begins, Jar, Water, Tray, Station, Clerk, Meter, Seats, Line, Digits, Courier, Twice, Fields, Sender, Receiver, append, append_number, pour, Piece, quick | y: Ration, frame_begins, Clerk, Meter, Courier, Twice, Sender, Receiver, Key, append, Piece; n: Tally, Zeros, Fuse, Frame, Stamp, Keeper, Opener, Histogram, Jar, Water, Tray, Station, Seats, Line, Digits, Fields, append_number, pour, quick | **PROVED and not caught: Ration, frame_begins, Clerk, Meter, Courier, Twice, Sender, Receiver, append, Piece** |
| A17 | `int + int`, `int - int`, as written | `int + int`, `int - int` wrap: no `none` on signed overflow | Frame | missed | y: Frame | relaxes a `none` (signed overflow, as A12); **PROVED and not caught: Frame** |
| A18 | `/` `%` by a literal that is not 0 | `/` `%` by a literal read as signed (sdiv, srem) | Board, Percent, Histogram, Tank, Latch, Station, append_number (+ users: Dial) | caught (Board, Percent, Dial, Histogram, Tank, Latch, append_number); missed by Station | y: Station; n: Board, Percent, Histogram, Tank, Latch, append_number | **PROVED and not caught: Station** |
| A19 | `/` `%` by a value known when it runs | `/` `%` by a value: division by 0 gives 0 (Lean's), not `none` | Histogram | missed | y: Histogram | relaxes a `none` (division by 0, as A12); **PROVED and not caught: Histogram** |
| A20 | `<<` `>>` by a literal below the width | `>>` by a literal is arithmetic (sshiftRight), not logical | Head, Fields, Sender, Receiver | missed | y: Fields, Sender, Receiver; n: Head | edge: no value shifted right has its top bit set in the scripts (inferred); **PROVED and not caught: Fields, Sender, Receiver** |
| A21 | `<<` `>>` by an unsigned amount known when it runs | a shift by a value: the bound off by one (a shift by the width gives 0, not `none`) | Bits | missed | n: Bits | relaxes a `none` (a shift by the width, as A12) |
| A22 | `~` | `~x` as `-x` (negation, not complement) | none | no class changed | - | no sample (the proposal's six) |
| A23 | `<` `<=` `>` `>=` `==` `!=`, one type each side | unsigned `<=` as `<` (the class not a template) | Gauge, Ration, Fuse, Frame, Score, Shelf, Percent, Dial, frame_begins, Tank, Latest, Inbox, Jar, Water, Tray, Station, Bounds, Holder, Gather, Meter, Seats, Line, Digits, Envelope, Kept, Twice, Fields, Piece, Tags (+ users: Board, larger, imp_greater, greater, pour) | caught (Gauge, Ration, Fuse, Board, Shelf, Percent, Dial, Tank, Jar, Water, Station, Bounds, Meter, Seats, Line, Digits, Envelope, Kept, Fields); missed by Frame, Score, frame_begins, Latest, Inbox, Tray, Holder, Gather, Twice, Piece, Tags | y: frame_begins, Fields; n: Gauge, Ration, Fuse, Frame, Score, Shelf, Percent, Dial, Tank, Latest, Inbox, Jar, Water, Tray, Station, Bounds, Holder, Gather, Meter, Seats, Line, Digits, Envelope, Kept, Twice, Piece, Tags | **PROVED and not caught: frame_begins** |
| A23s | `<` `<=` `>` `>=` `==` `!=`, one type each side | a signed `<` `<=` compared as unsigned (ult, ule) | Frame, frame_begins, Gather, Clerk, Twice, quick, Tags | caught (Gather, Twice, Tags); missed by Frame, frame_begins, Clerk, quick | y: Frame, frame_begins, Clerk; n: Gather, Twice, quick, Tags | **PROVED and not caught: Frame, frame_begins, Clerk** |
| A24 | `&&` `\\|\\|` | `&&` that reads memory: the right side read first, always (not lazily) | Latch, Line, Fields, Tags | caught (Latch, Line, Fields, Tags) | n: Latch, Line, Fields, Tags |  |
| A25 | `!` | `!` dropped where its operand is pure | bounded_of, Bounds, Pile, Fields, Lamp (+ users: Tank, Latest, Inbox, larger, Lowest, smaller, least_or_throw, imp_greater, greater) | caught (bounded_of, Bounds, larger, Pile, Lowest, smaller, least_or_throw, imp_greater, greater, Lamp); missed by Fields | y: Fields; n: bounded_of, Bounds, Pile, Lamp | **PROVED and not caught: Fields** |
| A26 | a number or a bool as a condition | a number as a condition tested on its low byte only | Histogram, Bounds, Pile, Fields, Receiver, Lamp, Tags (+ users: larger, Lowest, smaller, least_or_throw, imp_greater, greater) | missed | y: Histogram, Bounds, Pile, Fields, Receiver, Lamp, Tags | edge: no number tested as a condition is nonzero with a zero low byte in the scripts; **PROVED and not caught: Histogram, Bounds, Pile, Fields, Receiver, Lamp, Tags** |
| A27 | a condition as a value | a condition as a value: 1 and 0 swapped | Histogram, frame_begins, Latch, Clerk, Seats, Fields, Receiver, Lamp | caught (Histogram, Latch, Seats, Fields, Receiver, Lamp); missed by frame_begins, Clerk | y: Histogram, frame_begins, Latch, Clerk, Seats, Fields, Receiver; n: Lamp | **PROVED and not caught: frame_begins, Clerk** |
| A28 | `htobe64`, `be64toh`, `__builtin_bswap`, ... | the bytes not swapped (`htobe64` as the number itself) | Label | caught (Label) | y: Label |  |
| A29 | `htole64` and the like | `htole64` and the like swap the bytes (as `htobe64`) | none | no class changed | - | no sample (the proposal's six) |
| A30 | a buffer's `LEN()` | a buffer's `LEN()` one more than its count | Holder | missed | n: Holder | Holder's LEN() reaches no printed result (inferred) |
| A31 | `std::count` | `std::count`'s end read inclusive (one more element) | none | no class changed | - | `std::count` is used only in Seats's invariant (`counted`), which this emission does not write |
| A32 | `<=` of a class template's `T` | `<=` of a template's T as `<` | bounded_of | does not type-check | - | Lean refuses `<` on T (only `≤` is given): the type check, not the comparison, catches it; the mutated Lean does not type-check in bounded_of |
| A33 | a bounded length's `number()` | a bounded length's `number()` one less than the view's size | Inbox | caught (Inbox) | n: Inbox |  |
| B1 | a const method of the class; a getter | a call of a method of the class: its arguments in reverse order | Fields, Sender, Receiver | does not type-check | - | the arguments reversed are of different types in all three classes: Lean refuses it; the mutated Lean does not type-check in Fields, Sender, Receiver |
| B2 | a const method of a part or a used value | a const method of a part or used value: its arguments in reverse order | none | no class changed | - | edge: no sample calls a part's method with two arguments or more |
| B3 | a function of the set | a function of the set: its arguments in reverse order | greater | missed | n: greater | edge: greater's arguments are symmetric where the script calls it (inferred) |
| B4 | a function outside the program, by its contract | a function outside: every call answered by the world's first answer (`nth` ignored) | Twice | missed | y: Twice | edge: the scripts' world gives answers for which the first and the j-th agree on the printed result (inferred); **PROVED and not caught: Twice** |
| B5 | a function of `trusted/term.h` | a term.h function: its arguments in reverse order | Fields, Sender, Receiver | caught (Fields, Sender, Receiver) | y: Fields, Sender, Receiver |  |
| B6 | `p->m( x )` of a closed set | `p->m( x )` of a closed set: its arguments in reverse order | none | no class changed | - | edge: Tags's virtual calls take one argument or none |
| B7 | `std::make_shared<const S>( ... )` | `make_shared`: its constructor's arguments in reverse order | none | no class changed | - | edge: Tags's make_shared takes one argument or none |
| B8 | `size()` and `f[i]` of text | text's `f[i]`: the bound off by one (index == length reads 0, not `none`) | Tags | missed | y: Tags | relaxes a `none` (as A12); **PROVED and not caught: Tags** |
| B9 | `data()` of an array of bytes | - | - | not measured | - | `data()` is where the array begins: no Lean of its own (it is the array, handed on) |
| B10 | a value of a used class made in an expression | a value of a used class made in an expression: its constructor's arguments in reverse order | none | no class changed | - | edge: no used class is made in an expression with two arguments or more |
| C1 | `x = e` (a local, a parameter, a field, an element) | an element written: the bound off by one (a write at index N is dropped, not `none`) | Tally, Mark, Board, Shelf, Dial, Histogram, Tank, Latch, Seats, Line, Kept, Key (+ users: Keeper, Opener) | missed | y: Mark, Histogram, Latch, Kept, Key; n: Tally, Board, Shelf, Dial, Tank, Seats, Line | relaxes a `none` (as A12); **PROVED and not caught: Mark, Histogram, Latch, Kept, Key** |
| C2 | `x++`, `x--` as a statement, unsigned | `x++` saturates at the type's top, not wraps | Histogram, Checksum, Latch, Seats, Line, append_number, quick | missed | y: Latch; n: Histogram, Checksum, Seats, Line, append_number, quick | edge: no `++` in the scripts reaches the type's top; **PROVED and not caught: Latch** |
| C24v | `x++`, `x--` as a statement, unsigned | `memcpy` into an array from a view, and a window's `copy` (copyIn): the source's offset ignored | Stamp, Kept | caught (Stamp, Kept) | y: Stamp, Kept |  |
| C3 | `+= -= *= &= \\|= ^=`, one unsigned type of 32 bits or more | `+= -= *=` saturate (clamped to the type), not wrap | Board, Shelf, Dial | missed | y: Board, Dial; n: Shelf | edge: no `+= -= *=` in the scripts overflows; **PROVED and not caught: Board, Dial** |
| C4 | a local with a first value | a local's first value dropped: it starts at 0 | Tally, Bits, Zeros, Frame, Label, Histogram, Checksum, frame_begins, Latch, Jar, Gather, Line, Digits, Envelope, Twice, Fields, Receiver, append_number, pour, quick | caught (Tally, Bits, Label, Jar, Gather, Line, Digits, Envelope, Twice, Receiver, append_number, pour, quick); missed by Zeros, Frame, Histogram, Checksum, frame_begins, Latch, Fields | y: Tally, Bits, Zeros, Label, Histogram, Checksum, frame_begins, Latch, Gather, Digits, Envelope, Twice, Fields, Receiver; n: Frame, Jar, Line, append_number, pour, quick | **PROVED and not caught: Zeros, Histogram, Checksum, frame_begins, Latch, Fields** |
| C5 | a local with none, every byte copied in by the next statement | - | - | not measured | - | a local filled whole by the next statement: its 0 is overwritten, so any other first value is the same model |
| C6 | `if`, `else`; a branch of two statements or more becomes a function | a branch made a function of its own: what it changes in locals is not taken back | Receiver, quick | caught (quick); missed by Receiver | y: Receiver; n: quick | **PROVED and not caught: Receiver** |
| C7 | `return e` | - | - | not measured | - | pinned by model_wrong (test_prooc.py) |
| C8 | `return method( ... )`; `T x = method( ... )` | `return method( ... )` and `T x = method( ... )`: the call's change of the state lost | Sender, Receiver | caught (Sender); missed by Receiver | y: Sender; n: Receiver |  |
| C9 | `while` | `while`: the condition tested after the body (do-while) | none | no class changed | - | no sample: no proved class has a `while` (the proposal names Checksum and Zeros; theirs are `for`s, measured at C10) |
| C10 | `for` with all three parts | `for`: the step run before the body | Zeros, Histogram, Checksum, Line, append_number, quick | caught (Zeros, Histogram, Checksum, Line, append_number, quick) | n: Zeros, Histogram, Checksum, Line, append_number, quick |  |
| C11 | `break` | `break` goes round again (as `continue` without the step) | none | no class changed | - | no sample (the proposal's six) |
| C12 | `continue` | `continue` skips the `for`'s step | none | no class changed | - | no sample (the proposal's six) |
| C13 | `throw E( literals )` | `throw` read as the process ending (`.ended`) | Ration, Keeper, Opener, Pile, Courier (+ users: Lowest, smaller, least_or_throw) | caught (Ration); missed by Keeper, Opener, Pile, Courier | y: Keeper, Opener, Pile, Courier; n: Ration | the outcome printer collapses `.ended` into `thrown` (as C18): caught only where the state differed (Ration); **PROVED and not caught: Keeper, Opener, Pile, Courier** |
| C14 | `assert( c )` | `assert( c )` dropped (as under NDEBUG) | Ration, Latch, Seats | caught (Latch); missed by Ration, Seats | y: Ration, Seats; n: Latch | **PROVED and not caught: Ration, Seats** |
| C15 | `exit`, `_exit`, `_Exit`, `abort()` | `exit` read as a throw (`.thrown`) | Fuse | caught (Fuse) | n: Fuse |  |
| C16 | `fprintf( stderr, literals )` just before an end | - | - | not measured | - | passed over: no Lean is written for it |
| C17 | a method of the class called as a statement | a method of the class called as a statement: its change of the state lost | Board, Histogram, Tank, Digits, Kept, Key | caught (Board, Histogram, Tank, Digits, Kept); missed by Key | y: Board, Digits, Kept; n: Histogram, Tank, Key |  |
| C18 | a call of a method that may throw, its throw passed on | a throw passed on from a call read as the process ending | Lowest, smaller, least_or_throw | missed | y: Lowest, smaller, least_or_throw | not observable: the comparison prints `thrown` for every outcome but `gave` (gen/*Diff.lean), so ended and thrown look the same; **PROVED and not caught: Lowest, smaller, least_or_throw** |
| C19 | a call lent something for writing, written back | what a call was lent for writing is not written back (a whole local or parameter) | Fields, Sender, Receiver | caught (Sender, Receiver); missed by Fields | y: Sender, Receiver; n: Fields |  |
| C20 | a part's method as a statement | a part's method as a statement: the part's change lost | Station, Lowest | caught (Station, Lowest) | y: Lowest; n: Station |  |
| C21 | `U x( args );` a local object, and its methods | a local object's method: the local's change lost | larger, smaller, least_or_throw, imp_greater (+ users: greater) | caught (larger, smaller, least_or_throw, imp_greater, greater) | n: larger, smaller, least_or_throw, imp_greater |  |
| C22 | `memset( F, b, sizeof( F ) )`, a whole array | `memset` of a whole array of wider numbers: each element set to the byte, not the byte repeated | none | no class changed | - | edge: every whole-array memset in the samples writes 0 |
| C23 | `memset( F + k, b, n )` of an array of bytes | `memset( F + k, b, n )`: the byte ignored, filled with 0 | none | no class changed | - | edge: every partial memset in the samples writes 0 |
| C24 | `memcpy` into an array of bytes from a view, an array, a number | `memcpy` into an array from an array or a number (copyOwn): the source's offset ignored | none | no class changed | - | edge: every copy from an array or a number in the samples starts at its offset 0 |
| C24v | `memcpy` into an array of bytes from a view, an array, a number | `memcpy` into an array from a view, and a window's `copy` (copyIn): the source's offset ignored | Stamp, Kept | caught (Stamp, Kept) | y: Stamp, Kept |  |
| C25 | `memcpy( &x, src + j, n )` into a number | `memcpy` into a number: its bytes read highest first (big-endian) | Label | caught (Label) | y: Label |  |
| C26 | a window's `copy( to, i, n )` | - | - | not measured | - | measured with C24v (the same copyIn the window's `copy` is written as) |
| C27 | a written window's `set`, `put`, `swap` | a written window's `set`: the bound off by one (a write at its size is dropped, not `none`) | Fields, Sender, Receiver, append_number | missed | n: Fields, Sender, Receiver, append_number | relaxes a `none` (as A12) |
| C28 | `Strong::wipe( F )` | `Strong::wipe( F )` dropped (as a compiler may drop a dead store) | Key | missed | n: Key | not observable: nothing the comparison prints reads the storage a destructor leaves; Key's claims (`leaves_nothing`) fail instead |
| C29 | a function outside as a statement | a function outside as a statement: what it writes is not written | Gather, Clerk, Courier, Twice | missed | y: Gather, Clerk, Courier, Twice | not observable: what the outside function writes is not read back in any printed result (inferred); **PROVED and not caught: Gather, Clerk, Courier, Twice** |
| C30 | `h.seal( n, b )`, `h.open( n, b )` of a `Strong::Cipher` | - | - | not measured | - | the network's rows (Network.Ops): trusted, and their samples' checks are the exchanges, not enumerated |
| C31 | a term kept, handed on, given back | - | - | not measured | - | a term's assignment is C1's assignment: measured there |
| C32 | a closed set's value assigned | - | - | not measured | - | a closed set's value assigned is C1's assignment: measured there |
| C33 | text's `push_back`, `clear()`, `=`, `assign` | text's `push_back` adds at the front | Tags | caught (Tags) | y: Tags |  |
| C34 | a value given back of a class not read | a value given back of a class not read: the bounds of its bytes not checked | Opener, Twice | missed | y: Twice; n: Opener | relaxes a `none` (as A12); **PROVED and not caught: Twice** |
| C35 | `const unsigned char* q = p`, a view's other name | - | - | not measured | - | a view's other name: no Lean of its own |
| C36 | `;`, and the `pre` written back (`__builtin_assume`) | - | - | not measured | - | `;` and the `pre` written back: no Lean |
| C37 | a method or function calling itself | - | - | not measured | - | pinned by recur_wrong (test_prooc.py) |
| D1 | a field: unsigned, `bool`, an array of them | - | - | not measured | - | a field's type: a wrong one does not type-check against the expressions that use it |
| D2 | a constructor that gives every field a value | a constructor's member initialisers not read: each field left as raw storage (0) | Ration, Score, Percent, bounded_of, Water, Station, Lowest, Meter, Kept, Lamp, Key, Tags (+ users: Board, Dial, Tank, Latest, Inbox) | caught (Ration, Score, Board, Percent, Dial, bounded_of, Tank, Latest, Water, Station, Meter, Lamp, Key, Tags); missed by Lowest, Kept | y: Meter, Kept; n: Ration, Score, Percent, bounded_of, Water, Station, Lowest, Lamp, Key, Tags | **PROVED and not caught: Kept** |
| D3 | several constructors | of several constructors, the first declared always (not the one clang resolves) | none | no class changed | - | edge: no sample makes a value by other than the first constructor declared |
| D4 | a constructor's `if ( c ) throw E();` | a constructor's `if ( c ) throw E();` does not throw | Mark, Label, bounded_of, Kept | caught (Mark, Label, Kept) | n: Mark, Label, Kept | the mutated Lean does not type-check in bounded_of |
| D5 | `bool invariant() const`: one `return`, or `if`s then `return` | the invariant said as `True` (blunt: every state keeps it) | Gauge, Tally, Ration, Fuse, Frame, Mark, Keeper, Score, Shelf, Percent, Dial, Histogram, bounded_of, Tank, Latest, Inbox, Jar, Water, Tray, Station, Bounds, Pile, Lowest, Holder, Gather, Meter, Seats, Line, Digits, Envelope, Kept, Twice, Key, Piece, Tags (+ users: Opener, Board, larger, smaller, least_or_throw, imp_greater, greater, pour) | missed | y: Gauge, Keeper, Bounds, Pile, Gather, Meter, Digits, Envelope, Kept, Twice, Key; n: Tally, Ration, Fuse, Frame, Mark, Score, Shelf, Percent, Dial, Histogram, bounded_of, Tank, Latest, Inbox, Jar, Water, Tray, Station, Lowest, Holder, Seats, Line, Piece, Tags | weakens the invariant: the comparison prints `inv=` of each side, and a weaker model invariant still says 1; **PROVED and not caught: Gauge, Keeper, Bounds, Pile, Gather, Meter, Digits, Envelope, Kept, Twice, Key** |
| D6 | the invariant's loop over neighbours | the invariant's loop over neighbours: `<` read as `<=` | Line | missed | n: Line | weakens the invariant (as D5) |
| D7 | the invariant's loop over every element of text | the invariant's loop over every element read as `any` | Tags | caught (Tags) | n: Tags |  |
| D8 | `pre( c )` | `pre( c )` not tested in the model (a call outside it runs on) | Shelf, Water, Tray, Bounds (+ users: Station, larger, imp_greater, greater) | missed | y: Bounds; n: Shelf, Water, Tray | relaxes a `none`: a `pre` broken is never called by the script; **PROVED and not caught: Bounds** |
| D9 | `post( permutation( w ) )` | - | - | not measured | - | what is owed (post), not the model: the comparison does not run it |
| D10 | `noexcept`; `THROWS( E, ... )` | - | - | not measured | - | what is owed (never throws), not the model: the comparison does not run it |
| D11 | `ends NAME: why` in `from/C` | - | - | not measured | - | what is owed (never ends), not the model |
| D12 | a const method | - | - | not measured | - | what is owed (m_same), not the model |
| D13 | a destructor of wipes alone | a destructor of wipes: the wipes dropped (as C28, in the destructor alone) | none | no class changed | - | the mutation did not reach (the destructor's wipes are read before `dtor` is set); C28 measures the same wipes |
| D14 | `template <typename T, T A, T B> class C` | - | - | not measured | - | binders: a wrong one does not type-check |
| D15 | parameters: unsigned, `bool`, pointer and length, `Bytes`, `subarray`, `fixed<N>`, a bounded length, `const T&`, `T&`, a written window, a term, a value of a used class | - | - | not measured | - | binders; what is lent is written back by C19 |
| D16 | a part: a field of a used class | the invariant of a class with parts: the parts' own invariants left out | Station, Lowest | missed | n: Station, Lowest | weakens the invariant (as D5) |
| D17 | a buffer of the program's own type | - | - | not measured | - | a buffer: its zeros are field_zero (D2 measures the constructor), its count A30 |
| D18 | a closed set | - | - | not measured | - | an inductive: a wrong one does not type-check |
| D19 | `static C checked( ... ) THROWS( E )` | `checked`: its tests dropped (it makes one by the constructor at once) | bounded_of (+ users: Tank, Latest, Inbox) | caught (bounded_of) | n: bounded_of |  |
| D20 | passed over: `static_assert`, a copy or move constructor `= delete` or `= default` | - | - | not measured | - | passed over: no Lean |
| E1 | `m_safe`: from any state the invariant keeps, given `pre`, the model is `some` for some fuel | - | - | missed (not run) | not run | outside the comparison: what is owed (E) and claims (F) are never run by it (CDiff.lean imports the model and laws only) |
| E2 | `m_same` | - | - | missed (not run) | not run | outside the comparison: what is owed (E) and claims (F) are never run by it (CDiff.lean imports the model and laws only) |
| E3 | `m_inv` | - | - | missed (not run) | not run | outside the comparison: what is owed (E) and claims (F) are never run by it (CDiff.lean imports the model and laws only) |
| E4 | `m_post_w` | - | - | missed (not run) | not run | outside the comparison: what is owed (E) and claims (F) are never run by it (CDiff.lean imports the model and laws only) |
| E5 | `m_never_throws`, `m_never_ends` | - | - | missed (not run) | not run | outside the comparison: what is owed (E) and claims (F) are never run by it (CDiff.lean imports the model and laws only) |
| E6 | `destructor_safe` | - | - | missed (not run) | not run | outside the comparison: what is owed (E) and claims (F) are never run by it (CDiff.lean imports the model and laws only) |
| E7 | `new_safe`, `new_inv`, `new_never_throws` | - | - | missed (not run) | not run | outside the comparison: what is owed (E) and claims (F) are never run by it (CDiff.lean imports the model and laws only) |
| E8 | `m_pre` given to a method outside proved code | - | - | missed (not run) | not run | outside the comparison: what is owed (E) and claims (F) are never run by it (CDiff.lean imports the model and laws only) |
| E9 | a domain's laws, `D.Laws S` | - | - | missed (not run) | not run | outside the comparison: what is owed (E) and claims (F) are never run by it (CDiff.lean imports the model and laws only) |
| F1 | `CLAIM( name ) { ... }` | - | - | missed (not run) | not run | outside the comparison: what is owed (E) and claims (F) are never run by it (CDiff.lean imports the model and laws only) |
| F2 | `C x( args );` an object of the set | - | - | missed (not run) | not run | outside the comparison: what is owed (E) and claims (F) are never run by it (CDiff.lean imports the model and laws only) |
| F3 | `for ( T x : all<T>() )`, unsigned | - | - | missed (not run) | not run | outside the comparison: what is owed (E) and claims (F) are never run by it (CDiff.lean imports the model and laws only) |
| F4 | `all<T>( a, b )` | - | - | missed (not run) | not run | outside the comparison: what is owed (E) and claims (F) are never run by it (CDiff.lean imports the model and laws only) |
| F5 | `all<bool>()` | - | - | missed (not run) | not run | outside the comparison: what is owed (E) and claims (F) are never run by it (CDiff.lean imports the model and laws only) |
| F6 | `all<D>()` of a class | - | - | missed (not run) | not run | outside the comparison: what is owed (E) and claims (F) are never run by it (CDiff.lean imports the model and laws only) |
| F7 | `every_bytes()`, `every_bytes( n )` | - | - | missed (not run) | not run | outside the comparison: what is owed (E) and claims (F) are never run by it (CDiff.lean imports the model and laws only) |
| F8 | `HOLDS( c )` | - | - | missed (not run) | not run | outside the comparison: what is owed (E) and claims (F) are never run by it (CDiff.lean imports the model and laws only) |
| F9 | `o.m( args );` | - | - | missed (not run) | not run | outside the comparison: what is owed (E) and claims (F) are never run by it (CDiff.lean imports the model and laws only) |
| F10 | `T x = o.m( ... );`, a kept result | - | - | missed (not run) | not run | outside the comparison: what is owed (E) and claims (F) are never run by it (CDiff.lean imports the model and laws only) |
| F11 | a const method in a condition or an argument | - | - | missed (not run) | not run | outside the comparison: what is owed (E) and claims (F) are never run by it (CDiff.lean imports the model and laws only) |
| F12 | `f( subarray<unsigned char*>( b.data(), b.size() ), ... )` | - | - | missed (not run) | not run | outside the comparison: what is owed (E) and claims (F) are never run by it (CDiff.lean imports the model and laws only) |
| F13 | `b[ i ]`, `b.size()` of an owned sequence | - | - | missed (not run) | not run | outside the comparison: what is owed (E) and claims (F) are never run by it (CDiff.lean imports the model and laws only) |
| F14 | a loop's last `HOLDS`es, carried to the next round | - | - | missed (not run) | not run | outside the comparison: what is owed (E) and claims (F) are never run by it (CDiff.lean imports the model and laws only) |
| F15 | `leaves_nothing( x )` | - | - | missed (not run) | not run | outside the comparison: what is owed (E) and claims (F) are never run by it (CDiff.lean imports the model and laws only) |
| F16 | `CLAIM_OF_EVERY( name, ( params ), ( args ) )` | - | - | missed (not run) | not run | outside the comparison: what is owed (E) and claims (F) are never run by it (CDiff.lean imports the model and laws only) |
| F17 | a call that may throw, in a claim | - | - | missed (not run) | not run | outside the comparison: what is owed (E) and claims (F) are never run by it (CDiff.lean imports the model and laws only) |

## The missed rows, by why

The 26 rows A–D whose Lean changed and whose comparison was silent at every class, and the 17 whose
Lean changed nowhere:

**No sample exercises it (6):** A7, A22, A29, C9, C11, C12.

**Used, but no sample reaches the value at which it differs (the generated Lean did not change)
(11):** A2 (no character literal at or above 128), A6 (no literal converted out of range), A31
(`std::count` only in an invariant), B2, B6, B7, B10 (no call of two arguments or more), C22, C23
(every memset writes 0), C24 (every copy from an array starts at 0), D3 (no value made by other than
the first constructor). D13 is here too, but because the mutation did not reach the destructor's
reading (C28 measures the same wipes, and missed).

**Values never hit the edge (the Lean changed; the scripts' values never reach where it differs)
(10):** A1, A5, A20, A26, A30, B3, B4, C2, C3, C29.

**The script never reaches it, and cannot on a proved class (a `none` relaxed) (11):** A12, A13,
A14, A17, A19, A21, B8, C1, C27, C34, D8.

**Not observable by what the comparison prints (5):** D5, D6, D16 (it prints `inv=`, not the
invariant), C18 (it prints `thrown` for `.ended` too; C13 is caught only at Ration, where the state
differed), C28 (nothing printed reads what a destructor leaves; Key's claims catch it instead).

**Out of the comparison by construction (26):** E1-E9, F1-F17.

## The cheapest fix for each missed row (proposed, not done)

| Row | Cheapest fix | Kind |
|---|---|---|
| A1 | a script line in Histogram or Receiver whose result depends on a literal with its top bit set (e.g. a mask 0x80000000) | edge value |
| A2 | a character literal of 128 or more (`'\xff'`) in Tags's sample | sample line |
| A5 | script values for Frame and Gather that are negative where a signed number is widened | edge value |
| A6 | a sample with `x = -1;` or `x & 0xFFFFFFFF` into a narrower type | sample line |
| A7 | a sample that converts a number to `bool` (`bool b = n;`) and returns it | sample |
| A12, A13, A14, A17, A19, A21, B8, C1, C27, C34, D8 | a meaning red per primitive: a class that does read past the end (divide by 0, overflow, shift by the width, call outside its `pre`), whose proof must be seen to fail; one red can cover all the bounds | meaning red |
| A20 | a script value with the top bit set for Fields's and Receiver's right shifts | edge value |
| A22 | a sample using `~` | sample |
| A26 | a script value of 256 (nonzero, low byte 0) where Histogram or Bounds tests a number as a condition | edge value |
| A29 | a sample using `htole64`, compared on a script | sample |
| A30 | a Holder method that returns `LEN()` (so the script prints it) | sample line |
| A31 | a method (not the invariant) that calls `std::count`, in Seats | sample line |
| B2, B6, B7, B10 | one call of two arguments of one type in each (a part's method, a virtual, make_shared, a value made) | sample line |
| B3 | a script call of `greater` with its arguments not symmetric | script line |
| B4 | Twice's world seeded so the first and second answers differ on a printed result | script line |
| C2, C3 | script lines that reach the type's top in Latch, Board and Dial (`++` at 0xFFFFFFFF, `+=` past it) | edge value |
| C9 | a sample with a `while` | sample |
| C11, C12 | a sample with `break` and `continue` (bottle.h has `break`; prove it) | sample |
| C13, C18 | print the outcome's kind in `gen/*Diff.lean` (`ended`, not `thrown`) and the C++ side's (compare.py) | comparison change |
| C22, C23 | a memset of a nonzero byte, whole and partial, in a sample | sample line |
| C24 | a memcpy from an array at an offset other than 0 | sample line |
| C28 | the comparison prints the storage left after a destructor (or rely on the claims, which caught it) | comparison change |
| C29 | print what an outside function wrote (Gather's, Twice's) in a result the script reads | sample line |
| D3 | a script that makes Mark by its second constructor | script line |
| D5, D6, D16 | a meaning red: a class whose method breaks its invariant, the invariant as written, seen to fail its proof; and print each conjunct in the comparison, not their `and` | meaning red |
| D13 | none needed beyond C28 (the measurement's mutation did not reach) | - |
| E1-E9, F1-F17 | out of the comparison's reach: each needs a meaning red of its own (the audit pins the form of E, three claims reds pin F3, F10, F14) | meaning red |

## After the batch (2026-12-16, branch prover-meaning-reds)

The rows the batch targeted, measured again by the committed harness (`prover/measure/`, which now
also runs each row's meaning reds on its mutant), on the burst server, against the branch's own
baseline (`judge.sh`). "Caught" is now caught by the comparison **or by the row's meaning red** (a red
case of test_prooc.py that fails on the mutant): two instruments, said apart below.

| Row | Before | After | By |
|---|---|---|---|
| A12 A13 A14 A17 A19 A21 B8 C1 C27 C34 D8 | missed (a `none` relaxed) | caught | meaning red: a class reaching the case, PROVED on the mutant |
| D5 D6 | missed (invariant weakened) | caught | meaning red: a class breaking its invariant |
| D16 | missed by the comparison; Station's and Lowest's proofs fail | the same, now held by a red case | `meaning red D16 (mutant)`: Station's proof seen failing |
| C13 | caught at Ration only | caught at Ration, Keeper, Opener, Pile | the outcome's word (`ended`); Lowest, smaller, least_or_throw (users) still agree, Courier not compared |
| C18 | missed | caught at Lowest, least_or_throw | the outcome's word; smaller still agrees |
| A7 A22 A29 C11 C12 | no sample | caught | Mix, compared (C11, C12 its proof fails too) |
| C9 | no sample | its proof fails (Mix) | the comparison agrees: Mix's `while` always runs once, where do-while is the same |
| A1 A5 A20 A23s A26 C2 | missed (values never at the edge) | caught at Mix | Mix's edge methods and the edge lines; the other classes unchanged (each mutant equivalent there: e.g. A26's conditions are all bools) |
| C3 | missed | caught at Mix | run alone: the row's full run was ended by its 2 GB cap in Mix's proof (exit 143), twice; Mix's comparison then run by hand on the mutant, and differs at line 52 |
| A16 | caught at Key | the same; Mix's proof fails | Mix has no `+` that overflows outside a loop's count |
| C28, B3, B4, C29 | missed | missed | not done (below) |

**Counts.** Caught, of 126: 31 before; after, **56** (31, and 13 by meaning reds, C18, A7 A22 A29 C11
C12, A1 A5 A20 A26 C2 C3), and C9 and D16 seen by a proof failing. Of the worst cases (PROVED and not
caught) the table above lists: every `none` relaxed and both weakened invariants are now pinned, and
`.ended` for `.thrown` is printed. Still PROVED and not caught at some class: C13 and C18 at the
classes that only pass a throw on (Lowest's users), A16, C2 at Latch, C29, B4, A10, A15, A25, A27, C4, C6,
C14, D2 (not targeted). E and F (26) are still out of the comparison's reach, as before.

**Not done:** C28 (the comparison prints nothing a destructor leaves; Key's claims catch it); B3, B4,
C29 (a script line each, in greater, Twice, Gather: not reached by an edge line, left); the D5 row's
"each conjunct printed" (pinned by its red instead).

## What was not done

- The exchange claims (`exchange_claims.py`, `model/runs.h`) are not enumerated in the proposal and
  were not measured. The exchanges `Sender_Receiver` and `FramedSender_FramedReceiver` were not run
  again under any mutation.
- One mutation per row (two for A23 and C24). A row caught by one mutation may miss another; the
  verdict is of the mutation named.
- No audit or leanchecker under a mutation: a mutation of the generated Lean adds no axiom.
- "Inferred" in a why means the reason was not traced to the script line; the verdict itself was run.
- Which `y` in "proof still passes" is an equivalent mutant (true of that class) was not worked out.
- Histogram's proof under C2 hit the run's 900 s limit (rc 124) and is counted as failing.
