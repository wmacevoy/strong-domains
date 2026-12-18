# Proposal: a meaning table, and the prover's toolchain as claim-boundary domains

Written by Claude Opus 5.5 on 2026-12-16 for the principal, on the owner's word (below). A time-boxed
proposal (2.5 agent hours): read and counted, nothing built. Status: **decided in shape, 2026-12-16**
(below), nothing built. It proposed a change of the prover's fundamental shape (SE1/D14, SE1/W14),
which the owner has decided.

## Decided

The owner, 2026-12-16, verbatim: "i agree with the previous idea of the shape", and he asked for
"the row-by-row measurement". "The previous idea of the shape" is the principal's, put to him with
this proposal: the C++ subset's meaning said once, in Lean, as `Cxx.exec` (undefined behaviour is
`none`); the reader made untrusted, its tree checked by the kernel (the tree printed back equals the
tokens clang gave, and the model equals `Cxx.exec` of the tree); the meaning table below as its index.

| Part of this proposal | Under the decision |
|---|---|
| Part 1, the meaning table (rows A to F, the counts) | **adopted, as the index** of `Cxx.exec`: a row names a construct and where its meaning is said, and is what proofs and reports cite. It is no longer the trusted text itself |
| A row's Lean template, filled by a trusted emitter (Part 2, *Emission*; *Where the table should live*, "the emitter's Lean ... read from it") | **replaced by `Cxx.exec`**: the meaning is said once, in Lean, and the model is checked equal to it by the kernel, not produced by trusted templates |
| The row check (each node matched against its row's pattern and the clang cursor, ~1,100-1,700 lines trusted) | **replaced** by the kernel's two checks: printed back, the tree equals the tokens; the model equals `Cxx.exec` of the tree. The K4 left is "`Cxx.exec` says what C++ says", one clause per construct, read by a person |
| Find untrusted, check trusted (Part 2): the reader leaves the audit | **adopted**, in the semantics' form |
| The tree serialised as the seam (`gen/C.tree`), binding by clang's declaration plus file and offset, not USR alone | **adopted, as the first step** (queue item 62) |
| For the owner, 3(a): mutate each row's Lean once and record what the comparison misses | **asked for**: "the row-by-row measurement" (queue item 64, started 2026-12-16) |
| For the owner, 3(b) (the comparison under UBSan) and 4 (compile flags in `from/`) | not decided by this |
| The trusted-line estimates (6,500 to 8,500) | made for the template shape; not re-estimated for `Cxx.exec` |

The tree's format (item 62, slice 1, 2026-12-16): JSON, written and read by `prover/treefile.py` with
Python's standard library, one object per node or type with its class's name. Not a Lean term, because
every stage that reads it now is Python, and a Lean term would need a parser of Lean's syntax in Python
to read it back; the Lean term item 63's kernel checks need is printed from the tree, as
`spike-tree/tree.py` prints it, so the JSON is the one seam and the Lean term one of its readers.

**Design note: how the reading is checked (queue item 63, family 1; Claude Opus 5.5, 2026-12-16).**
Decided by the worker within the owner's shape, for the owner to overrule; built and run (below).

1. *How the tree becomes a term the kernel sees.* Three ways were weighed. (a) A trusted printer, the
   tree's JSON as a Lean term: one more trusted reader of the tree, and a wrong print would be a wrong
   term checked. (b) The JSON read by Lean itself at elaboration: the term is then made by code the
   kernel does not check, and Audit.lean's rule (nothing rests on compiled code) would have to bend.
   (c) **Chosen:** the statement is written from Clang alone, and the tree is only a witness.
   `prover/reading.py` (trusted, ~180 lines, imports nothing of the reader) writes
   `gen/Reading/COwed.lean`: for the constructor and each method, *there is* a `Cxx.Method` whose
   printing (`Method.tokens`) is the method's tokens as Clang gives them, and whose `Cxx.call` is the
   model's method. `prover/cxxtree.py` (untrusted, as draft.py is) prints the tree of `gen/C.tree` as
   that witness, with its proof (`gen/Reading/CProof.lean`), which the kernel checks, the audit audits
   (`Reading.C.Proof.owed : Reading.C.Owed`, the three axioms) and leanchecker checks again. So the JSON
   stays the one seam, the Lean term is one of its readers, and that reader is trusted for nothing.
2. *How Store is keyed.* By declaration, never by spelling: a slot is (the offset of the declaration's
   name in the class's file, its type, its value). The tokens reading.py gives carry each name's
   binding: a name Clang binds to a field, parameter or local is followed by `@OFFSET` of that
   declaration, and a declaration's own name by `@OFFSET:TYPE` (Clang's canonical type). So `M_text`
   checks the binding and every declared type with the words, in one `rfl`: the spike's open name bug
   (a name resolved by spelling, locals before fields) cannot arise, and the binding check of Part 2 is
   folded into the token check. Alternatives: keyed by the USR (not unique: Part 2), or by spelling
   with a separate binding table (two checks where one does).
3. *How `M_agrees` is stated, so automation proves it per method.* `∀ me args, Cxx.call fields m (vals
   me) [args] = (C.m me args).map (fun r => (vals r.1, result))`: `vals` lists the model's fields as
   values in Clang's declaration order, `Cxx.call` checks each value has its slot's type, and the
   result is converted to the method's declared type. For a method with no loop both sides are closed
   computations over symbolic fields: `cxx_agree` (a `simp` set in Cxx.lean that pushes each `if` out
   through `andThen`, `leave` and `finish`) closes Gauge's and Bits's methods; the printer adds
   `split <;> simp_all <;> bv_omega` where a case is left. Loops (family 2) will state one lemma per
   loop, by induction on its rounds, as the spike did for Climb.
4. *What else the meaning decides, not the reader.* `Cxx.exec` makes C++'s implicit conversions itself
   ([conv.prom], [expr.arith.conv], [expr.ass], [stmt.return]) from the checked types, so the Lean tree
   has no conversion nodes and the reader's `Conv`s are trusted for nothing; and the printer puts in
   every parenthesis C++'s precedence needs ([expr]) and an `if`'s braces where an `else` would bind to
   it ([stmt.if]), and a branch that is not one statement prints as no text does, so two trees print one
   text alike only if they are one parse. The words a tree gives no meaning to (a type's, a method's
   qualifiers) are each one of a few type and qualifier words, or print as no text does; and
   reading.py refuses a class with a macro, a directive or a bit-field in it, since its tokens are as
   written, not as preprocessed. (These five came from the fresh review before the first merge: each
   was a wrong reading that reached "reading checked", and each is now a red in `reading_reds`.)
5. *What stays trusted.* Cxx.lean (each definition cites its clause: the K4, "Cxx.exec says what C++
   says", read by a person), reading.py (Clang's tokens and binding, the statement), and the words the
   tree gives no meaning to (a type's words, `const`, `noexcept`): checked equal to the text and to a
   short list of such words, used by no construct of family 1; what `const` and `noexcept` mean for what is owed is rows D10 and D12, still
   the reader's.

Built (branch `prover-cxx-exec`): `prove.sh` says per class `READING C: reading checked` or `READING C:
reading trusted:` and the rows it lacks (the bundle says which). Family 1 reaches Gauge and Bits;
`test_prooc.py` `reading_reds` sees the kernel refuse a wrong model (mutants A23, A15) at `M_agrees`
and a wrong tree (an operator; a binding) at `M_text`.

The start is `prover/spike-tree/` (oopc, 2026-11-18): `Cxx.lean` (262 lines) and `tree.py`, Gauge
and Climb checked by the kernel, 18 breaks refused (`sh prover/spike-tree/red.sh`). Queue item 25
was this idea's first statement; items 62 to 64 are its form, decided:

1. **The tree as the single seam** (item 62): written to a file, each name as clang's declaration
   plus file and offset; every later stage reads it, not `cxxtypes.OPTIONS` or regexes over generated
   Lean; the generated Lean byte-identical.
2. **`Cxx.exec`, construct family by family** (item 63): each class reported "reading checked" or
   "reading trusted".
3. **The row-by-row measurement** (item 64): what the whole-sample comparison notices, row by row.

The owner, 2026-12-16: "proving the prover seems like where the auditing effort should go. I don't
know how much of that makes sense; it seems like mostly k4 to me: this in C++ means that in Lean. It
is where the meaning is made. I think that is testing." Then: "yes, write the meaning table
proposal. if you point domain based design at the strong-domains tool chain, is there a structure
that makes it easier to audit and extend?"

Everything below cites `origin/main` at fa49fa2 (file:line), unless it names the branch
`prover-names-by-decl` (3c60ae1, not merged).

## In one page

- **The owner is mostly right, and the K4 is smaller than "the reader".** "C++ construct X means Lean
  Y" cannot be proved without a C++ semantics, so each such sentence is a K4, tested. But there are
  about 126 such sentences, each one or two lines long. The reader's 3,755 lines are not the K4. They
  are code that picks which sentence applies, and code can be checked. `spike-tree/` already did
  that check for Gauge and Climb (prover/README.md, "A spike").
- **The meaning table today: 126 rows enumerated, 7 pinned by a test of their meaning, 6 with no
  sample at all.** 119 rows have no test that would fail if the row's Lean were changed. Their only
  check is the comparison of whole samples, and nobody has measured what that comparison would
  notice. 6 rows are read by the reader and used by no proved sample: `~`, `break`, `continue`, a
  number converted to `bool`, `htole64` and the like, and `_exit`/`_Exit`/`abort`.
- **The binding check would not have caught every false PROVED of 2026-12-15/16.** By my count from
  the findings, it catches 21 of 33: every case where a name bound to the wrong declaration inside
  the text the prover reads. It misses 12 of 33. In 8 of those the prover's text and the program's
  compile differ (macros, `#include`s, `__LINE__`, `#ifdef`). In 2 a construct's meaning was wrong
  while its names bound correctly (a `static` local; a constant not wrapped to its type). Two were in
  the trusted network model. The 8 need binding equality across the two translation units
  (docs/PROPOSAL_allow-list.md §2). The 2 need the allow-list across constructs, at the level of
  each node's properties, not only its kind. Seen today: a `volatile` field or local is read as a
  plain one, and no row says so (run, below).
- **The toolchain as domains:** today 12,134 lines can make a false PROVED. The shape proposed
  separates finding from checking. The reader's search, like proof search, becomes untrusted, and
  three small checks become the trusted part: the binding check, the row check and the emitter. My
  estimate of the trusted part under that shape is 6,500 to 8,500 lines (a range, inferred, not
  built). That still includes the 2,532 lines of the network model and 917 of the audit, which do
  not change. The part that reads C++ falls from about 6,300 lines to about 2,500.
- **Adding a construct today** touched 9 trusted files and re-proved every class (G15, b725c45; the
  cache key hashes every prover file, prove.sh:226). Under the proposal it is one row, its green
  sample, its meaning red and its pattern, and only the proofs that cite the row are checked again.

---

## Part 1: the meaning table

### What a row is

| Column | What it says |
|---|---|
| ID@version | `A16@1`; a change to the row's pattern, Lean or K4 is a new version (SE1/R10) |
| C++ construct | what the reader accepts, as the reader's own condition says it |
| Read at | `reader.py` line where it becomes a `cxx.py` node (main, fa49fa2) |
| Lean | what `model.py` writes (line) and the `Prooc` primitive |
| K4 | the falsehood chosen knowingly (SE1/U4) that the row rests on, or "-" when the Lean is C++'s meaning in the same words |
| Green | proved samples that use it and are compared with the C++ (from `gen/*Model.lean`; Clerk and Courier say `compared no`) |
| Meaning red | a test that changes this row's Lean and is seen to fail. Most red cases change the C++, which tests the proof, not the row |

"Spike" marks a row that `spike-tree/` checks by the kernel against `Cxx.lean`, for Gauge and Climb
only, outside prove.sh (`sh spike-tree/red.sh`, 18 ways wrong).

### A. Expressions (`BodyReader.expr` reader.py:1246, `cond` :1457; `model.py` `expr` :48, `cond` :147)

| ID | C++ construct | Read at | Lean | K4 | Green | Meaning red |
|---|---|---|---|---|---|---|
| A1 | integer literal | 1259 | `n#w` (m:50) | its type is clang's (`int_of`) | all (57 models) | model_wrong, as a returned literal (test_prooc.py:732); spike |
| A2 | character literal | 1262 | `n mod 2^w` | its value is the execution character set's | Tags | none |
| A3 | `true`, `false` | 1282, 1466 | `1#8`/`0#8`; `True`/`False` | bool is a byte, 0 or 1 | Lamp, Tags | none; spike |
| A4 | `( e )` | 1265, 1462 | `( e )` | - | all | none; spike |
| A5 | integer conversion: implicit, C-style, `static_cast`, functional | 1267-1281 | cxxtypes.py:224: same width as is; wider from signed `signExtend`; else `setWidth` | C++20's modular conversion; which conversions happen is clang's tree, not worked out again | 21 models (`setWidth`); Frame, Gather, Twice (`signExtend`) | none; spike (implicit only) |
| A6 | a literal under a conversion | 1270-1278 | the literal mod 2^w | as A5, folded | many | none |
| A7 | a number converted to `bool` | cxxtypes.py:226 | `if x = 0 then 0#8 else 1#8` | - | **none** | none |
| A8 | a local or parameter, by name | 1314 | its Lean name (cxxtypes.py:26) | none: a binding question (Part 2, Binding); on main by spelling (`named`) | all | NAME_CAPTURES, hunt_names.py (names, not meaning) |
| A9 | a field, `f` or `this->f` | 1320 | `me.f` | - | all | none; spike |
| A10 | a `static const` number, a class's constant | 1309 (`constant` :793) | a literal at the use's width | its value as its type has it (the branch found 300 read for an unsigned char's 44) | Station, Histogram, Tank, Line, ... | none |
| A11 | a view's length, by its name | 1311 | `Prooc.Bytes.size` | the caller's pointer points to that many bytes (README, What is trusted) | Checksum, frame_begins | none |
| A12 | `p[i]` of a view | 1329 | `Prooc.Bytes.read`, `none` past its end | as A11 | Checksum, Zeros, frame_begins | none |
| A13 | `a[i]` of an array of the class | 1342 | `Prooc.get`, `none` outside; `me.f[k]` in the invariant | - | 14 models | none |
| A14 | `at( i )`, `size()` of a `Bytes` or `subarray`; `at( k )` of a `fixed<N>` | 1365-1395 | `Bytes.read`, `Bytes.size`; `Bytes.byte` | a fixed window has N bytes, by its maker | Envelope, Digits, Head, Receiver | none |
| A15 | `&` `\|` `^` | 1430 | `&&&` `\|\|\|` `^^^` | - | 9 models | none; spike |
| A16 | `+` `-` `*` of an unsigned type of 32 bits or more after promotion | 1438 | BitVec `+ - *` | unsigned wraps mod 2^w; a narrower operand promotes to `int` and is refused (1439) | 40 models | none; spike |
| A17 | `int + int`, `int - int`, as written | 1433 | `Prooc.sadd`/`ssub`, `none` on overflow | signed overflow is undefined, and only there | Frame | none |
| A18 | `/` `%` by a literal that is not 0 | 1402-1408 | BitVec `/ %` | - | Station, append_number | none |
| A19 | `/` `%` by a value known when it runs | 1413 | `Prooc.div`/`mod`, `none` at 0 | division by 0 is undefined | Histogram | none |
| A20 | `<<` `>>` by a literal below the width | 1414-1420 | `<<<` `>>>` | `>>` of unsigned is logical | 6 models | none |
| A21 | `<<` `>>` by an unsigned amount known when it runs | 1421-1429 | `Prooc.shl`/`shr`, `none` at the width or more | a shift that wide is undefined | Bits | none |
| A22 | `~` | 1449 | `~~~` | - | **none** | none |
| A23 | `<` `<=` `>` `>=` `==` `!=`, one type each side | 1490-1495 | unsigned: `< ≤ = ≠`; signed: `BitVec.slt`/`sle` (m:179) | - | many; 7 signed | none; spike |
| A24 | `&&` `\|\|` | 1482 | `∧ ∨`; a do-block, left first, right not read, where a side reads memory (m:160) | the right side is not evaluated when the left decides | 8 models (lazy) | none |
| A25 | `!` | 1447, 1477 | `¬` | - | many | none |
| A26 | a number or a bool as a condition | 1471, 1499 | `≠ 0#w` | - | 9 models | none |
| A27 | a condition as a value | 1399 | `if c then 1#8 else 0#8` (m:44) | - | several | none; spike |
| A28 | `htobe64`, `be64toh`, `__builtin_bswap`, ... | 1293-1305 | `Prooc.bswap` | **every machine it runs on is little-endian** (README) | Label | **"the generator forgets to swap the bytes"** (test_prooc.py:705) |
| A29 | `htole64` and the like | 1305 (`KEEPS`) | the number as it is | as A28 | **none** | none |
| A30 | a buffer's `LEN()` | 1306 | its count, a literal | the buffer type is what `from/C` says (read by a person) | Holder | none |
| A31 | `std::count` | 1291 (`std_count` :2340) | `Prooc.count`; `counted` in the invariant | - | Seats | none |
| A32 | `<=` of a class template's `T` | 1485 | `≤` over `T` | none: proved for any `<=` | bounded_of (compared at 4 types) | none |
| A33 | a bounded length's `number()` | 1351 (`bounded_size` :2023) | the number | bounded's invariant (its proof) | Inbox | none |

### B. Calls inside expressions

| ID | C++ construct | Read at | Lean | K4 | Green | Meaning red |
|---|---|---|---|---|---|---|
| B1 | a const method of the class; a getter | `own_call` 812, `getter_value` 2587 | `(C.m me ...).2` (m:100, 34) | - | Shelf, Line, ... | none |
| B2 | a const method of a part or a used value | `other_call` 921 | `(U.m o ...).2` (m:86) | none: U's invariant is U's proof | Station, Lowest | none |
| B3 | a function of the set | `fn_call` 984 | `U.call` | - | greater, larger | none |
| B4 | a function outside the program, by its contract | `outside_call` 1858 | `«'outside»`, answered by `Prooc.nth world j` (m:379-413) | the function keeps its contract | Twice, Gather | none |
| B5 | a function of `trusted/term.h` | `term_op` 1128, `texpr` 1153 | `Network.Ops.NAME` (m:120) | term.h's body means Network.Ops's (read by a person) | Sender, Receiver, Fields | none |
| B6 | `p->m( x )` of a closed set | `virtual_call` 668 | `B.m` (m:128) | - | Tags | none |
| B7 | `std::make_shared<const S>( ... )` | `closed_value` 701 | a constructor of the inductive (m:130) | - | Tags | none |
| B8 | `size()` and `f[i]` of text | `text_expr` 564 | `length`, `[i]?` (m:122-126) | - | Tags | none |
| B9 | `data()` of an array of bytes | `getter_value` 2587 | where the array begins | - | Keeper | none |
| B10 | a value of a used class made in an expression | (`Made`, `chosen` 3747) | `(← U.new ...)` (m:98) | the constructor is the one clang resolves | Board, Tank, Score | none |

### C. Statements (`BodyReader.stmt` reader.py:1563; `model.py` `stmts` :415)

| ID | C++ construct | Read at | Lean | K4 | Green | Meaning red |
|---|---|---|---|---|---|---|
| C1 | `x = e` (a local, a parameter, a field, an element) | 1814, `assign` 1835 | `:=`, `{ me with }`, `Prooc.set` (m:585, 596) | - | all | none; spike |
| C2 | `x++`, `x--` as a statement, unsigned | 1585 | `± 1#w` (m:441) | `++` of a narrow type promotes and converts back: the same mod 2^w | Gauge, Line, Seats, ... | none |
| C3 | `+= -= *= &= \|= ^=`, one unsigned type of 32 bits or more | 1592 | (m:443) | - | Dial, Histogram, Tank | none |
| C4 | a local with a first value | 1740-1772 | `let mut x : T := e` (m:540) | - | all | none; spike |
| C5 | a local with none, every byte copied in by the next statement | 1766, `filled_next` 2418 | 0, then the copy | - | Label | refusal only |
| C6 | `if`, `else`; a branch of two statements or more becomes a function | 1774, `branch` 1532 | `if then else` (m:544) | - | many | none; spike |
| C7 | `return e` | 1795 | `say_return` (m:563) | - | all | **model_wrong** (test_prooc.py:732); spike |
| C8 | `return method( ... )`; `T x = method( ... )` | 1787 | `«'called»` (m:531, 550) | - | Shelf, quick | none |
| C9 | `while` | 1797, `loop` 1546 | a round and a loop, `none` if `fuel` is not enough (m:311) | none: that it ends is proved | Checksum, Zeros | none; spike (Climb, by induction) |
| C10 | `for` with all three parts | 1800 | as C9 | - | Histogram, Line | none; spike |
| C11 | `break` | 1805 | `return .done` | - | **none** (only `sample/bottle/bottle.h`, not proved) | none |
| C12 | `continue` | 1807 | the step read again, `.next` | - | **none** | none |
| C13 | `throw E( literals )` | 1810 | `.thrown`, the state as it is (m:565-567) | what is thrown is not read; its constructor commits no memory error | Ration, Mark, Pile | none |
| C14 | `assert( c )` (refused since 2026-12-18, QUEUE 103; the row's ended branch is `if c then abort()`'s, C15) | 1578 | `if ¬c then .ended` | `NDEBUG` is not defined (refused where it is) | none since QUEUE 103 (Latch, Seats until then) | none |
| C15 | `exit`, `_exit`, `_Exit`, `abort()` | 1580 | `.ended` | nothing of the program runs after it | Fuse (`exit` only) | none |
| C16 | `fprintf( stderr, literals )` just before an end | 1571 | passed over | it reads nothing of the program's | Fuse | none |
| C17 | a method of the class called as a statement | 1702 | `me := (C.m me ...).1` (m:504) | - | Shelf | none |
| C18 | a call of a method that may throw, its throw passed on | `allow_throw` 975, `may_throw` 1025 | `«'called»`, `pass_on` (m:480) | nothing is caught | Pile, Lowest | none |
| C19 | a call lent something for writing, written back | `lent_call` 1013 | `«'lentN»`; a part put back by `Bytes.put` (m:485-503) | the callee touches only what it is lent | append, quick | **borrow_wrong** (test_prooc.py:741), **recur_wrong** (:767) |
| C20 | a part's method as a statement | `part_do` 1072 | `{ me with f := (U.m ...).1 }` (m:512) | - | Station | none |
| C21 | `U x( args );` a local object, and its methods | 1735, `local_do` 1034 | `let x ← U.new`; `x := (U.m x ...).1` (m:521, 525) | - | larger, Bounds | none |
| C22 | `memset( F, b, sizeof( F ) )`, a whole array | `memset` 2279 | `Vector.replicate` (m:476) | - | 22 models | none |
| C23 | `memset( F + k, b, n )` of an array of bytes | `memset` 2279 | `Prooc.fill` (m:472) | - | Label, Mark, Stamp | none |
| C24 | `memcpy` into an array of bytes from a view, an array, a number | `memcpy` 2156 | `copyIn`, `copyOwn`, `bytesOf` (m:446) | the two places do not overlap (one array refused); a number's bytes lowest first (A28) | Stamp, Label, Keeper | none |
| C25 | `memcpy( &x, src + j, n )` into a number | 2156, `number_place` 2260 | `Prooc.ofBytes` | little-endian (A28) | Label | none |
| C26 | a window's `copy( to, i, n )` | `window_copy` 2206 | `copyIn` | - | Kept | none |
| C27 | a written window's `set`, `put`, `swap` | `window_write` 2230 | `Bytes.write`, `put`, `swap` (m:461-467) | `put` is a memmove | append, quick, Piece | none (recur_wrong reaches put-back only) |
| C28 | `Strong::wipe( F )` | `wipe` 2312 | `memset 0` or `F = 0` | volatile stores are not dropped (wipe.h, a person) | Key | none |
| C29 | a function outside as a statement | 1698 | its world's writes (m:383-413) | as B4 | Twice | none |
| C30 | `h.seal( n, b )`, `h.open( n, b )` of a `Strong::Cipher` | `cipher_call` 1216; 1616, 1667 | `Network.Ops.seal`, `opened_in`, `opens` | the perfect cipher (THE ONE K4) | Sender, Receiver | none |
| C31 | a term kept, handed on, given back | `term_set` 1188, 1680 | a `Network.Term` set | - | Sender, Receiver | none |
| C32 | a closed set's value assigned | 1690 | set | - | Tags | none |
| C33 | text's `push_back`, `clear()`, `=`, `assign` | `text_stmt` 588 | `++ [x]`, `[]`, `=`, `Prooc.dropFrom` (m:587-591) | - | Tags | none |
| C34 | a value given back of a class not read | `gives` 2075 | `Prooc.span`, `Bytes.sub` (m:434) | that class does with the bytes what it says | Opener | none |
| C35 | `const unsigned char* q = p`, a view's other name | 1652-1664 | nothing (a name for the view) | - | frame_begins | refusal only |
| C36 | `;`, and the `pre` written back (`__builtin_assume`) | 1581, 1745 | nothing | - | (no model) | none |
| C37 | a method or function calling itself | `calls_itself` 806 | a step and a knot with `fuel` (m:844-868) | stack depth is the environment's | quick | **recur_wrong** |

### D. Declarations of a class

| ID | C++ construct | Read at | Lean | K4 | Green | Meaning red |
|---|---|---|---|---|---|---|
| D1 | a field: unsigned, `bool`, an array of them | `read_field` 2795 | a structure field, `BitVec`, `Vector` | - | all | none |
| D2 | a constructor that gives every field a value | `read_ctor` 3665 | `new` | - | all | refusals only |
| D3 | several constructors | `chosen` 3747 | `new_params`, the one clang resolves | - | Mark | none |
| D4 | a constructor's `if ( c ) throw E();` | `guard_of` 2461 | `Outcome` | - | Mark, Keeper | none |
| D5 | `bool invariant() const`: one `return`, or `if`s then `return` | `invariant_of` 3150 | `C.Inv` | - | all | none |
| D6 | the invariant's loop over neighbours | `neighbours` 3225 | `Prooc.Sorted` (bridge proved, ProocCore.lean:147) | - | Line | none |
| D7 | the invariant's loop over every element of text | `every_of` 3188 | `List.all` | - | Tags | none |
| D8 | `pre( c )` | `pre_of` 2733 | `C.m_pre`; the model `none` where false | C++26 evaluates it after the parameters, before the body (moved to the body's head) | Score, Dial | none |
| D9 | `post( permutation( w ) )` | `post_of` 2980 | `m_post_w`, `Bytes.Perm` | - | quick | none |
| D10 | `noexcept`; `THROWS( E, ... )` | `throws_said` 2685 | `m_never_throws` unless declared | - | Pile, Lowest | none |
| D11 | `ends NAME: why` in `from/C` | prooc.py options | `m_never_ends` unless declared | - | Latch, Fuse | none |
| D12 | a const method | `read_method` 3039 | `m_same` | `mutable` refused, so const means no field changes | all | none |
| D13 | a destructor of wipes alone | `wipes_only` 3015 | `C.destructor`, `destructor_safe` | as C28 | Key | none |
| D14 | `template <typename T, T A, T B> class C` | `read_whole` 3302 | `∀ T A B` | none: proved for any `<=` | bounded_of | none |
| D15 | parameters: unsigned, `bool`, pointer and length, `Bytes`, `subarray`, `fixed<N>`, a bounded length, `const T&`, `T&`, a written window, a term, a value of a used class | `read_params` 2860 | binders (cxxtypes.py:235); what is lent comes back after the result (:240) | a borrow is lent for one call | many | borrow_wrong (`T&` only) |
| D16 | a part: a field of a used class | `read_field` 2795 | U's state in the structure | U is proved alone | Station, Lowest | none |
| D17 | a buffer of the program's own type | `buffer_of` 2756 | a `Vector` of zeros, `LEN` its count | the type is bytes it owns, made zero (a person) | Holder | none |
| D18 | a closed set | `read_closed` 423 | an `inductive` | - | Tags | none |
| D19 | `static C checked( ... ) THROWS( E )` | `read_factory` 3504 | one more constructor, which may throw | - | bounded_of | none |
| D20 | passed over: `static_assert`, a copy or move constructor `= delete` or `= default` | `read_whole` 3302 | nothing | the compiler's | bounded_of, Holder | none |

### E. What is owed (`owed.py`): the meaning of PROVED

| ID | Statement | owed.py | K4 | Pinned by |
|---|---|---|---|---|
| E1 | `m_safe`: from any state the invariant keeps, given `pre`, the model is `some` for some fuel | 42 | "is `some`" means "ends, with no memory error and nothing undefined", given rows A-D | the audit's reds pin that a proof is of `Owed`; none pins what `Owed` means |
| E2 | `m_same` | 46 | - | as E1 |
| E3 | `m_inv` | 53 | - | as E1 |
| E4 | `m_post_w` | 62 | - | as E1 |
| E5 | `m_never_throws`, `m_never_ends` | 69 | - | as E1 |
| E6 | `destructor_safe` | 76 | - | as E1 |
| E7 | `new_safe`, `new_inv`, `new_never_throws` | 103-111 | - | as E1 |
| E8 | `m_pre` given to a method outside proved code | 26 | code that is not proved calls it rightly (lint and ingress, by words) | ingress cases |
| E9 | a domain's laws, `D.Laws S` | laws.py | - | Latest/Tank reds |

### F. Claims (`claims_reader.py` `stmt` :461; `claims.py`; `model/forall.h`)

| ID | C++ construct | Read at | Lean | K4 | Green | Meaning red |
|---|---|---|---|---|---|---|
| F1 | `CLAIM( name ) { ... }` | `read` 582 | a field of `ClaimsOwed` | forall.h's macros compile the claim as the test a person reads | 19 claims files | the audit's reds |
| F2 | `C x( args );` an object of the set | 465-491 | `C.new` | - | Gauge, Jar | none |
| F3 | `for ( T x : all<T>() )`, unsigned | 505-560 | `∀ x : BitVec w` | `all<T>` is every value of T | Gauge, ... | **claims_scope_cases** (test_prooc.py:2088) |
| F4 | `all<T>( a, b )` | 549 | `∀ x, a ≤ x → x ≤ b` | - | Percent, Score, Water | "over no value" (run small) |
| F5 | `all<bool>()` | 552 | `∀ on : BitVec 8, on ≤ 1` | bool is 0 or 1 | Lamp | none |
| F6 | `all<D>()` of a class | 514 | `∀ o, D.Inv o` | D's values are the ones its invariant keeps | Mark, Lamp | none |
| F7 | `every_bytes()`, `every_bytes( n )` | 537-546 | `∀ b : Bytes`, of size n | - | Head, quick | none |
| F8 | `HOLDS( c )` | 492, `cond` 350 | the Prop of c | - | all | run small tests the C++, not this row |
| F9 | `o.m( args );` | 494-503 | `∃ o', C.m o ... = some (o', _) ∧ ...` | - | Gauge | none |
| F10 | `T x = o.m( ... );`, a kept result | `kept` 562 | `∃ o' x'N, ...` | - | Lamp | **claims_scope_cases** |
| F11 | a const method in a condition or an argument | `number` 159 | `(C.m o).2` | - | Gauge, Jar | none |
| F12 | `f( subarray<unsigned char*>( b.data(), b.size() ), ... )` | `lend` 317 | `b :=` what it gives back | - | quick | none |
| F13 | `b[ i ]`, `b.size()` of an owned sequence | `number` 159 | `Bytes.read` under the reads of `&&` `\|\|` | - | quick | none |
| F14 | a loop's last `HOLDS`es, carried to the next round | `carried` 430; claims.py `loop` 314, `after` 305 | the loop's invariant | the text carried says what a round knows | Gauge | **claims_scope_cases**; "no longer says what a round hands to the next" |
| F15 | `leaves_nothing( x )` | claims_reader | `∀ o, Inv o → destructor x = destructor o` | - | Key | none |
| F16 | `CLAIM_OF_EVERY( name, ( params ), ( args ) )` | `instance` 115, `method_of_every` 243 | a law at every instance | - | bounded_of | none |
| F17 | a call that may throw, in a claim | claims_reader | owed that it gives | - | Pile | none |

Not enumerated in this time box: an exchange's claims (`exchange_claims.py`, `model/runs.h`:
`knows`, `sealed_once`, every run of n steps). Their K4s are written in prover/README.md, "What is
trusted" (the perfect cipher, `Frames.Hides`, the operation list sound).

### The counts

| | Rows | A meaning red | Spike only | No green sample |
|---|---|---|---|---|
| A. Expressions | 33 | 2 (A1 by way of C7, A28) | 8 | 3 (A7, A22, A29) |
| B. Calls | 10 | 0 | 0 | 0 |
| C. Statements | 37 | 3 (C7, C19, C37) | 5 | 3 (C11, C12, C15 but `exit`; C36 needs none) |
| D. Declarations | 20 | 0 (`borrow_wrong` reaches D15's `T&` only) | 0 | 0 |
| E. What is owed | 9 | 0 (the audit pins its form, not its meaning) | 0 | 0 |
| F. Claims | 17 | 3 (F3, F10, F14: `claims_scope_cases`) | 0 | 0 |
| **All** | **126** | **7** (A1 counted with C7: 8 at most) | 13 | **6** |

So **119 of 126 rows are gaps**: nothing fails if their Lean is changed, unless the whole-sample
comparison happens to notice. Nobody has measured what it notices (SE1/T10: mutation testing reports
which tests never noticed). **6 rows have no sample at all**: the reader accepts them, and no proved
class has ever been compared through them.

Two things the table does not hold, seen while building it:

- **A property of an accepted node that no row names is accepted silently.** Run today: a
  `volatile uint32_t` field, and a `volatile` local, are read as plain ones.
  `prooc.py` on a class with both wrote `let mut t : BitVec 32 := me.level` and exit 0
  (`reader.py` has no `volatile` anywhere). The `static` local of 2026-12-15 (name hygiene,
  round 2) was the same shape. A storage class that no row named was accepted, and a false claim
  was PROVED. The reader is an allow-list of cursor kinds (each `expr`/`stmt` ends in a refusal),
  but not of the properties of the cursors it accepts.
- **The undefined rows are not run where they are undefined.** A17, A19, A21 say the C++ is
  undefined where the model is `none`. The comparison's C++ is compiled without sanitizers
  (prove.sh:271, `-Wall -Wextra -Werror`, no `-fsanitize`), so nothing checks that the C++ really
  is undefined exactly where the row says (read, not run). Run small is compiled with them
  (prove.sh:106, 314), but it runs the claims, not the rows.

### Where the table should live, and how a row is versioned

| Option | For | Against |
|---|---|---|
| The table written by hand, a doctor check holding the code to it | no code changes; cheapest first step | two texts that can drift; the check is by name, not meaning |
| **The table as data; the emitter's Lean and the checker's patterns read from it** (recommended) | one text: what a person audits is what runs; a row's version changes only when its own text changes | needs the seam of Part 2 (the tree serialised); the emitter becomes a reader of templates |
| The table generated from the code | always current | it reads back what the code does, so it can only describe the code, not check it (SE1/W12) |

**Recommended:** `prover/meaning/` holds one file per row group: ID, version, the pattern (cursor
kind, type, and every property it depends on), the Lean template, the K4 in one sentence, its green
samples and its meaning red. Three checks, in the doctor and in judge.sh:

1. every node `cxx.py` can make names a row, and every row a node (no unnamed construct);
2. every row has at least one green sample that is compared, and one meaning red: a change to its Lean
   that the comparison or a proof is seen to refuse (SE1/T3);
3. every property of a cursor that a pattern does not name is refused (the `volatile` and `static`
   case).

**Versioning (SE1/R10, SE1/D15):** a row is cited as `C24@2`. Each generated model lists the rows
it was written from, and the bundle carries them (`build/C.bundle`). prove.sh's key for a class is
then a hash of the rows it cites, plus its own text, plus the trusted Lean. Today the key is a hash
of every prover file (prove.sh:226), so a change to any row re-proves every class. Under the
proposal it re-proves the classes that cite the row. When a row's K4 is found false, `grep C24@`
over the bundles lists every PROVED that rests on it.

---

## Part 2: the toolchain as claim-boundary domains (SE1/D15)

### The pipeline as it is

Each stage below is in today's code. The "seam" column says whether what crosses into the next stage
is written down, so that the stage can be run alone against golden files.

| # | Stage | Files (lines) | Its words | What crosses to the next | Serialised today? |
|---|---|---|---|---|---|
| 1 | **Text**: the class where it stands, the text read | subject.py 373, clang_edge.py 69 | subject, `from/` lines (`class`, `function`, `uses`, `needs`, `defined`, `only`, `outside`, `buffer`, `closed`, `stands`, `ends`, `compared no`, `frames`, `laws`) | `gen/C.subject.hpp`, `gen/C.read.hpp` | **yes**, golden (judge.sh) |
| 2 | **Binding**: each use to its declaration | inside reader.py (`named`, `own_local`, `used_class`, `chosen`), claims_reader.py (`declare`), subject.py (USRs of outside functions) | declaration, use, USR | nothing: it is part of stage 3's walk | **no** |
| 3 | **Meaning**: each construct to a node of the tree | reader.py 3,755, cxx.py 896, cxxtypes.py 248 | the rows of Part 1 | the `cxx` tree (Python objects) | **no** (`spike-tree/tree.py` writes it as Lean, for 2 classes) |
| 4 | **Obligations**: what is owed | owed.py 130, laws.py 324 | `_safe`, `_inv`, `_same`, `_never_throws`, `_never_ends`, `_post`, `destructor_safe`, Laws | `gen/COwed.lean`, `gen/CLaws.lean` | **yes**, golden |
| 5 | **Emission**: the tree as Lean | model.py 870 (+ `lean_name`, `convert` in cxxtypes) | the Lean of Part 1's rows | `gen/CModel.lean` | **yes**, golden |
| 6 | **Claims**: a claims file to what it owes | claims_reader.py 587, claims.py 459, model/forall.h 368 | CLAIM, all, HOLDS, every_bytes, kept, carried | `gen/CClaimsOwed.lean` | **yes**, golden |
| 7 | **Network and exchange**: two ends and their claims | exchange.py 262, exchange_claims.py 484, Network.lean 322, Frames.lean 311, Sound.lean 485, model/runs.h 330, trusted/term.h 125, trusted/frames.h 213 | Term, Ops, Knows, Reach, Frames.Spec, Laws | `gen/A_BExchange.lean`, `gen/A_BClaimsOwed.lean` | **yes**, golden |
| 8 | **Proof search** | draft.py 664; a lighter model's agents; proofs/ | LEFT, a statement's folder | `proofs/CProof.lean` | yes |
| 9 | **Kernel check and audit** | Lean, leanchecker, Audit.lean 70, ProocCore.lean 171, Prooc.lean 335, prove.sh 341 (its hashes and order), prooc.py 223 | Owed, the three axioms | `build/C.bundle`, `build/C.audit` | yes |
| 10 | **Agreement runs** | compare.py 562 (`gen/C_diff.cpp`, `CDiff.lean`, `C.script`); run small (forall.h `PROOC_RUN`) | the script, a seeded world | a pass or a difference | yes |
| 11 | **Review** | review.py 27 | the invariant as written | printed | - |
| 12 | Program rules (outside a class's PROVED) | lint.py 407, rules/ 1,350, ingress.py 325 | one name, one owner, own bytes, ... | findings | - |

### Trusted or untrusted

**Trusted** means that an error in it can turn into a false PROVED. **Untrusted** means that its output is
checked downstream, so it never needs an audit.

| Stage | Today | Why |
|---|---|---|
| 1 Text | trusted | the text read is what everything is derived from |
| 2 Binding | trusted | 2026-12-15/16's false PROVEDs, mostly (below) |
| 3 Meaning | trusted | the rows' K4s, and the code that picks the row |
| 4 Obligations | trusted | it is what PROVED means |
| 5 Emission | trusted | the Lean is the model proved |
| 6 Claims | trusted | its own binding, meaning and emission, in one |
| 7 Network | trusted | the K4s of the network and the cipher |
| 8 Proof search | **untrusted** | checked by 9 (README: "Trusted for nothing") |
| 9 Kernel and audit | trusted, small | Lean's kernel, the axioms, the hashes |
| 10 Agreement runs | a test: it cannot make a PROVED, but it is the only test of 3 and 5 | its coverage decides how much of rows A-D is tested |
| 11 Review | untrusted | it judges nothing |
| 12 Program rules | trusted for the program's claim, not for a class's PROVED | |

**Lines an auditor must read today: 12,134** (Python 8,680; prove.sh 341; Lean 1,694; trusted C++
headers 1,419), plus the 2,082 lines of the program rules for a claim about a whole program. Not
counted: Lean's kernel and clang.

### The shape proposed: find untrusted, check trusted

Proof search is already untrusted because the kernel checks what it finds. The proposal gives the
reader the same split.

| Domain | Its words | Its boundary (a file, golden) | Its claims (each with a check that can only refuse) | Trusted? |
|---|---|---|---|---|
| **Text** | subject, the `from/` words | `C.subject.hpp`, `C.read.hpp`, and the program's own compile flags | the text read binds as the program's own translation unit does (binding equality, docs/PROPOSAL_allow-list.md §2) | trusted, ~450 lines |
| **Binding** | use, declaration | `gen/C.bind`: each use (file, offset) to its declaration (file, offset; not USR alone, see below) | every name in the emitted Lean is bound to the binder of the declaration clang resolved, and no Lean name binds to nothing (`autoImplicit false`) | trusted, a check of ~200-300 lines (estimate) |
| **Finder** (today's reader) | cursor, refusal | `gen/C.tree`: each node, its row@version and its cursor's place | none of its own: the row check refuses what it gets wrong | **untrusted**, 3,755 lines leave the audit |
| **Meaning** | the rows | `prover/meaning/` | each node of `C.tree` matches its row's pattern against the clang cursor at its place, every property named (the row check, as `spike-tree/` checks a tree against the source's words); each row has a green sample and a meaning red | trusted: the table (~126 rows) and the row check, ~1,100-1,700 lines (estimate) |
| **Emission** | Lean templates | `CModel.lean` | each node's Lean is its row's template, filled; the structure (loops, fuel, the knot of a recursion, `Outcome`) as rows | trusted, ~300 lines beside the templates (estimate) |
| **Obligations** | `_safe`, `_inv`, ... | `COwed.lean` | as today | trusted, 130 + laws 324 |
| **Claims** | CLAIM, all, HOLDS | `CClaimsOwed.lean` | the same split: binding, rows F, a check | trusted, ~700-1,000 (estimate, from 1,414) |
| **Network** | Term, Ops, Knows, Frames | `Network.lean`, `Frames.lean`, `Sound.lean` | as today (named K4s) | trusted, 2,532 unchanged |
| **Proof search** | LEFT | `proofs/` | none | untrusted |
| **Kernel and audit** | Owed, axioms | bundle, audit | as today | trusted, 917 unchanged |
| **Agreement** | script, world | `C_diff.cpp`, `C.script` | the meaning reds (Part 1); the comparison's C++ under UBSan, so the undefined rows are run | a test |

Estimated trusted total: **6,500 to 8,500 lines** (a range, inferred, nothing built), against 12,134.
The part that reads C++ (Text, Binding, Meaning, Emission, Claims) falls from about 6,300 to about
2,500. The rest is the network model and the audit, which this proposal does not touch.

Two cautions on that estimate:

- **The row check must not import the finder.** If it shares the finder's helpers, one bug makes
  both wrong at once. `spike-tree/tree.py` (290 lines) and `Cxx.lean` (262) are the precedent, and they
  reach Lit, Name, implicit Conv, `+ - * & | ^`, comparisons, Ite, Decl, Set, Ret, `for` and
  `while`: 15 of the 126 rows.
- **Binding by USR alone is not enough.** A USR is made from a qualified name, so a program's own
  `forall.h` declaring `all<>` in the same namespace has the USR of the real one. The branch knows
  the prover's headers by their bytes for this reason (c382fb1). The binding table needs the
  declaration's file and offset.

### Where today's code crosses these boundaries

| Crossing | Where | What it costs |
|---|---|---|
| Binding inside the meaning walk | reader.py `named( c.spelling )` throughout `expr`/`stmt` (main); the branch's `decl_of` is still inside the walk | binding cannot be checked apart; each finding is a new refusal in the walk |
| Fresh Lean names made in emission | claims.py `fresh` :120; `«'called»`, `«'lentN»` in model.py | the captures of 2026-12-15 (`r2`, `k11`) were here; the binding check must see the emitted names |
| Global state read by emission | `cxxtypes.OPTIONS` (reader.py 25 uses, model.py 3, compare.py 4, claims.py 6, subject.py 17); reader.py `CLOSED`, `USED_FN` | the tree is not self-contained, so emission cannot run alone from a file |
| Undefined behaviour decided in the reader | reader.py:1402-1413 picks `Div(known)` against `Div(none at 0)` | the row is split across reader and model; the table puts both halves in one row |
| Text and binding in one file | subject.py resolves USRs for outside functions and `needs`, and carries text | binding equality belongs to Text; USR resolution to Binding |
| One cache key for everything | prove.sh:226 hashes every prover file | any change re-proves all classes |

### Extending by one construct

| | Today (G15, a wiping destructor and `leaves_nothing`, b725c45) | Proposed |
|---|---|---|
| Trusted files touched | 9: reader.py, cxx.py, model.py, owed.py, claims.py, claims_reader.py, subject.py, ingress.py, forall.h | 1 row file (pattern, template, K4), and a node kind if the tree lacks one |
| Tests | red cases chosen by the author; none changes the new Lean | the row's green sample and its meaning red, required by the doctor check |
| Re-proved | every class (the key holds every prover file); 77 files under gen/ changed, as the subject's header text moved | the classes that cite the row |
| What a reviewer reads | the diff of 9 files, 2,778 lines added in all (with gen/) | one row, its sample, its red |

---

## The binding check, tested against 2026-12-15 and 2026-12-16

The principal's claim: a per-program check that every name in the emitted Lean binds to the
declaration clang resolved "would have caught every false PROVED of 2026-12-15/16". Read against
prover/FINDINGS.md (main and the branch), docs/reviews/2026-12-15-*, and docs/PROPOSAL_allow-list.md.
I count the cases as the findings name them. "In-TU" means the check is made in the translation unit
the prover parses. "Cross-TU" means it is also made against the program's own compile.

| # | Found | The false reading | In-TU binding check | What would catch it |
|---|---|---|---|---|
| 1 | 12-15 batch review, 1 | a kept result's Lean name read in a later sibling loop | **yes** | |
| 2 | 12-15 batch review, 2 | a loop's bounds as hypotheses after it, on a name Lean bound itself | **yes**, if a Lean name bound to no declaration is refused (`autoImplicit false`) | |
| 3 | 12-15 fixes review, 1 | `∃ r2` capturing a loop's `r2`; `k1` and `k` both `k11` | **yes** | |
| 4 | 12-15 fixes review, 2 | an inner loop variable read under the outer's bounds | **yes** | |
| 5 | name hygiene, 1 | a name declared outside the claim, read by spelling | **yes** | |
| 6 | name hygiene, 2 | a `static` local read as new in each call | **no**: it binds to the right declaration | the construct allow-list (a property no row names) |
| 7 | name hygiene, 3 | a namespace's variable read as a local | **yes** | |
| 8 | name hygiene, 4 | another function of an outside one's spelling | **yes** | |
| 9 | name hygiene, 5 | a local object of a used class by spelling (`larger`, `q::bounds`) | **yes** | |
| 10-14 | 12-16 spike | a namespace's object; a class of a used class's spelling; out-of-line parameters named the other way; `memset( this->pad, ..., sizeof( pad ) )`; an overload of `Strong::wipe` | **yes** (5) | |
| 15-17 | 12-16 round 1 | a claims file's own `r::fits`/`Percent`/`leaves_nothing`; a `defined` file's methods of another class; a gives overload by ref-qualifier | **yes** (3) | |
| 18 | 12-16 round 2 | a `needs` line bringing another declaration than the one the class binds where it stands | **no**: in the prover's text it binds consistently | cross-TU (binding equality) |
| 19 | 12-16 round 2 | a constant under `only` not wrapped to its type (300 for 44) | **no**: the right declaration, the wrong value | the row (A10), and a meaning red for it |
| 20-22 | 12-16 round 2 | the invariant's loop bounded by another object's field; a local of a method's name; `q::HOLDS` | **yes** (3) | |
| 23 | 12-16 round 2 | a specialization of the set's template, of `all`, of `leaves_nothing` | **yes**, if an explicit specialization counts as a declaration of its own (inferred) | |
| 24 | 12-16 round 3 | a constructor defined out of line in a claims file, parameters swapped | **yes** (the claim's call resolves to the other constructor) | |
| 25 | 12-16 round 3 | `#define most 0xFFFFFFFFu` in a `defined` file | **no**: the text read has no macro | cross-TU, or the claims and `defined` text rules |
| 26-28 | 12-16 round 4 | `__LINE__`; a program's file marking itself a system header; a declaration after the class of a `needs` name's spelling | **no** (3) | cross-TU; the text read checked (`carried`) |
| 29-31 | 12-16 round 5 | `#ifdef PROOC_INSIDE` in the text read; `#define uint32_t int8_t` before the header; a system macro redefined in what `needs` brings | **no** (3) | cross-TU; `carried` |
| 32 | 12-15 Frames review, 1 | `secret_number` lets an end publish its user's value; every secrecy claim provable | **no**: the trusted model's power, not a translation | a K4 of Network.lean (now confined to a codec) |
| 33 | 12-15 Frames sound review | equality of users' values reaches the clear | **no** | as 32 |

**So the in-TU binding check catches 21 of 33.** That is every case where a name bound to the wrong
declaration inside the prover's own text. It **does not catch** 8 where the prover's text and the
program's compile differ (18, 25-31), 2 where the construct's meaning is wrong with its names
bound rightly (6, 19), and 2 of the trusted network model (32, 33). With
binding equality across the two translation units, the 8 become caught (only after the owner
decides how `from/` names a file's compile flags). With the construct allow-list at the level of
properties and a meaning red per row, the 2 do as well. The network model's cases stay with
the reviews of the trusted part, where they were found.

This splits the owner's "mostly K4" into three. **Binding** is not a K4: it is a total check
against clang. **Text** is not a K4 either: it is a total check against the program's own compile.
**Meaning** is the K4, one sentence per row: tested by its sample and its meaning red, never proved,
and small enough to read.

## What is open, and what this does not do

- Nothing is built. The row check is the real work, and the only step where a mistake could change
  meaning. A range for it: 4 to 8 agent days, class by class, with spike-tree as the start (a range,
  not measured).
- The exchange claims' rows are not enumerated (time box).
- Which rows are "pinned" by the whole-sample comparison is not measured. Mutation of each row's
  Lean, one at a time, over judge.sh's classes would measure it (about 126 runs of the comparison, no
  Lean proofs needed). That is the cheapest next step, and it needs no decision about shape.
- The 6 rows with no sample: write a sample for each, or refuse the construct until one exists.
  `break` and `continue` matter most: they are in every C++ reader's mind and in no proof.
- `volatile`: refuse it, or write a row with its K4 ("nothing but this code changes it").

## For the owner to decide

1. **Is the meaning table the unit of trust:** each row a K4, tested and versioned, with proofs citing
   rows? *Recommended: yes.* It is the owner's "this in C++ means that in Lean", made countable.
2. **Find untrusted, check trusted (Part 2):** a fundamental shape change (SE1/D14). *Recommended:
   yes, after the two cheap steps below show what they find*, so that the decision rests on data.
3. **Two cheap steps first, needing no shape decision:** (a) mutate each row's Lean once and record
   which rows the comparison misses; (b) compile the comparison's C++ with UBSan. *Recommended: now.*
4. **Binding equality's compile flags in `from/`:** a new word, already raised in
   docs/PROPOSAL_allow-list.md. 8 of the 33 cases wait on it.
