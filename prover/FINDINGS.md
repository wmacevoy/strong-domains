## 2026-12-19 — a copy of no bytes makes no call: `Strong::copy` (`trusted/copy.h`), and the library's `memcpy` refused where it may be of none from a view (row 96, QUEUE item 141)

**What happened.** The round-4 review's plausible 1, run to a witness in the entry below (the open K4 of
2026-12-16): `sample/made/inbox.h`, PROVED, called `memcpy( held, p, n.number() )`, and
`keep( nullptr, Length( 0 ) )` under `g++ -fsanitize=undefined` says "null pointer passed as argument 2,
which is declared to never be null". `memcpy` of no bytes is undefined where a pointer is null; a view of
no bytes may have one (an empty vector's `data()`); the model (`Prooc.copyIn`) says of no bytes copied that
nothing is wrong. The owner, asked "why not mask the call?" and offered the mask at each call or once in
a trusted primitive beside `Strong::wipe`: "do the once version." And: "the behavior needs to be
understood by the claims so it can't sneak back in."

**What it changed.**
- *`trusted/copy.h`*: `Strong::copy( to, from, n )`, `memcpy( to, from, n )` and no call of it when `n` is
  0. Read by a person; read by the generator as that `memcpy`, owed the same (`reader.memcpy`, the call
  known by Clang's name for the function, `is_copy`). Its own text is put before a class whose file, or
  that of a class it uses, includes it (`subject.py`, as `term.h` is), and not in the prelude: so a class
  that does not copy by it is read as it was, to the byte.
- *The raw call cannot come back* (the reader's refusal, `reader.memcpy`): the library's `memcpy` from a
  view, or with a `buffer`, is read only of a number of bytes written out above 0 (a literal or a
  constant); of any other number it is refused, saying to copy by `Strong::copy`. Held in the reader and
  not as something owed in the model (`none` at 0 bytes, so each proof owes `n ≠ 0`): the refusal is at
  the one place every `memcpy` is read, changes no trusted Lean and no proof that stands, and asks of a
  class one word where the other asks a test and a proof; its cost is that a class which tests `n != 0`
  itself before the raw call is refused too, and writes `Strong::copy`. From the class's own array, a
  local number or another value's array the raw call is as it was.
- *Samples*: `sample/made/inbox.h` and `sample/held/holder.h` copy by `Strong::copy` (no other class of
  `judge.sh`'s is refused by the new rule: all 65 read again). `gen/` moved for those two alone, and
  only by that: `Inbox.{read.hpp,subject.hpp,tree}`, `InboxModel.lean`, `InboxOwed.lean`,
  `Holder.{subject.hpp,tree}`, `HolderModel.lean`, `HolderOwed.lean` (the include's line, the call's
  words, `copy.h`'s text before the class; the models' definitions are the same). Both PROVED by the
  proofs that stood.
- *Red* (`test_prooc.py`; `ONLY=copy`): the raw call put back into Inbox and into Holder, each refused;
  `copy_masked`: Inbox as it is, handed no bytes at a null pointer, clean under the sanitizer, and with
  the raw call the sanitizer's line above; the raw call of 0 bytes written out refused, of 64 read.

**Refused now, that was read** (REQ13/CON-2): the library's `memcpy`, from a view or with a `buffer`, of a
number of bytes that is not a literal or a constant above 0. A program takes `trusted/copy.h` with its
prover pin, as it keeps the others.

**Left open, and said.** `trusted/subarray.h`'s `copy( to, i, n )` calls `std::memcpy` with no test of
`n` (its `put` has one): a window of no bytes at a null pointer, copied by `W.copy( FIELD, 0, 0 )`, is
the same fault inside a trusted header; read, not run. Its fix is one line there and in the prelude's
copy of it, and moves every consumer's copy of `subarray.h`: the owner's to say.

## 2026-12-19 — round 4, the faults in reading the class's and the claims' own text (QUEUE items 120, 121, 125 to 128): merged `522ec00`

**What happened.** Six of the round-4 review's findings (rows 75, 76, 80 to 83) are of one family: the
reader took a text's parts, names or bytes by where they sat or how they were spelled. Each review case
was run again on `59f2a2b` and seen PROVED (cases 02, its variant, 03, 03/overlap, 07, 08, 09, 10), then
fixed at the root of its kind, by *Refuse by default*:

- *A statement's parts, by its own words* (rows 80, 82; QUEUE 125, 127; 90c4b72). `statement.py` reads
  each statement's own tokens beside its children (`if ( # ) #`, `for ( # : # ) #`, ...) and names the
  parts; a statement whose own words are not a shape listed is refused (`if ( init; cond )`, a
  range-for's init-statement, a condition that declares, `if constexpr`). Every reader asks it for a
  part by name, never by position, and the one walk (`claims_reader.held`) holds every statement of
  every body read to it. A part with no cursor shows as a word no shape has.
- *The text read against the text where it stands* (rows 75, 83; QUEUE 120, 128; 4523d87).
  `subject.bound_as_it_stands` pairs macros as it pairs uses (a system header's: the same name and the
  same words, in both), and pairs a file that does not compile where it stands (each use that binds
  there). `clang_edge.compiler_chosen` refuses an `#undef` of a name no file of the program
  `#define`s: round 3's sentence for accepting `#undef` ("no conditional tests it") was false of a
  system header's macro.
- *A view of the object's own bytes* (row 76; QUEUE 121; 4523d87). Refused where the method handed it,
  or what that calls, names the array (`reader.view_apart`): the smaller sound change, where a live
  view would change the model's `Bytes`.
- *An object made in a claim* (row 81; QUEUE 126; 4523d87) is owed `some (.gave x)` of a constructor
  that may throw.

Of the review's "plausible, not shown": 2 (a text assigned a range of itself) was READ on `59f2a2b`
(planted in `sample/closed/tags.h`) and is refused; 3 and 4 (other parts with no cursor; a class's
claim's range-for init) are `statement.py`'s; 6 (a class named `Bytes`) was PROVED on `59f2a2b`
(the review's B-05) and the byte view is now known by its declaration in `model/Bytes.hpp`, by its
bytes, in both readers; 12 (a path in a Lean string) was reproduced (a directory named `q"x`:
`"@/.../q"x/model/consts.h:54"` in `gen/Reading/CntOwed.lean`) and is escaped. 1 (`memcpy` of no
bytes from a null pointer) reproduces on the prover's own `sample/made/inbox.h`, PROVED in
`judge.sh`: `keep( nullptr, Length( 0 ) )` under g++ 14.2 `-fsanitize=undefined` says "null pointer
passed as argument 2, which is declared to never be null". It is the open K4 of the entry of
2026-12-16 below, still not in the meaning table: left for the owner (name it, or have the model say
`none` at 0 bytes from a view, which refuses Inbox as written). 8 (`pane.pick( pane.later(), key )`)
is a caller's rule, not run. 7 is a declared K4.

**Refused now, that was read** (REQ13/CON-2; the gate's consumer lanes passed at `5b13f86`: gosh `901675d` and goshlib `0c565e3` use
none of these). A statement whose own words are not in `statement.py --table`; an `#undef` of a name no file of
the program `#define`s; a name that is a system header's macro in the text read and not where the
class stands (or the reverse, or of other words); in a file that does not compile where it stands, a
use that binds there to another declaration than in the text read; a view of a field handed to a
method of the class's own that names the field; `f.assign( f.begin() + i, f.end() )` of `f` itself; a
class named `Bytes` that is not `model/Bytes.hpp`'s read as the class it is. And a claim that makes
an object by a constructor that may throw now owes that it was given: a proof of it written against
`some x` no longer holds.

**What it changed.** Rows 75, 76 and 80 to 83 are held since `522ec00` (90c4b72, 4523d87 of `round4-reader`; gated with `cache-mistakes` at `5b13f86`), each by
its review case as a red case (`red/fable-2026-12-19/r4-*`, `test_prooc.py`'s `fable4`) with a planted
one of its kind beside it (`p4-*`); `ONLY=fable4`. One red case's text changed (no drop, the
review, 2: `getenv` for `fputs( ..., stderr )`, which `latch.h` has no `<cstdio>` for where it stands).
Left open and said: `statement.py` names a statement's parts, not an expression's (a call's
arguments, a conditional operator's three are still by position); a file that does not compile where
it stands has uses the pairing cannot see (what rests on the header not found), under the K4 that
such a header gives nothing that changes the class; rows 74, 77 to 79 and 84 to 88 are not this
branch's.

## 2026-12-19 — the cache's two mistakes repaired in the key and in what `build/` keeps (rows 84, 85, and 89; QUEUE items 129, 130)

**What happened.** Round 4's findings 11 and 12 (rows 84, 85) are of a `build/` that persists between
runs. The owner's rule the same day: "a cache hit is proved already. a release CI that discovers any
cache mistake is a stop and repair before any other (not cache failure) error." So neither is repaired
by counting a hit for less than a proof; each is a mistake in what the hit rested on. Both were seen
PROVED again on main (`59f2a2b`) before any change, and as red cases on `fce47cf`. Run on the way: the
review's plausible 11 (a module of a class's left in `build/`) to a witness, row 89, with a
`ClaimsProof`; its `Laws` form through a later class is refused by the audit.

- *Row 84, the key.* A hit's key was taken over the `gen/` text of a class not yet made in this run,
  which is an earlier run's. Now a module another class made is under a key only if that class was
  proved before this one in this run (`replay.py --made`), which is what a proof's imports are held to
  when the check is made (`allowlist.py --of`): so the hit's verdict is the made check's.
- *Rows 85 and 89, what `build/` keeps.* A class's proof could import a compiled module of its own
  that `prove.sh` makes later, or no longer makes. Now a class made again has every compiled module of
  its own removed first, and on a hit each one its key does not hold (`prove.sh`, `forget`).

**What it changed.** `replay.py` (`--made`, required), `prove.sh` (`proved_before`, `forget`), the
red case `cache_mistakes` (five checks seen failing before the fix), `prover/README.md` (*Why a verdict
cannot depend on what is outside its key*). Both tighten: fewer keys, fewer files importable; nothing is
accepted that was refused. Not repaired here: nothing yet sets a release's uncached verdicts beside the
cache's (QUEUE item 136, the rule's second sentence), and two classes whose names collide in a module's
name (`X` with claims and `XClaims`: QUEUE item 77) are told apart by neither rule. Gated with
`round4-reader` at `5b13f86` (one gate of the two, every lane green), merged `522ec00`.

## 2026-12-19 — an independent review of the prover at ba540b1 (round 4): fifteen findings shown (rows 74 to 88)

**What happened.** A fourth independent review (Claude Fable 5.2, 2026-12-19;
`docs/reviews/2026-12-19-soundness-4.md`) took the prover just after round 3 was fixed by choke point
(1906701), ran it on small subjects of its own, and set g++ with the sanitizers beside each. Fourteen
false PROVED lines and one `lint: ok` that a proved claim rests on were shown, each run by the reviewer
(the forks' findings run again by it); nobody else has verified them yet. Round 3's choke points held
where they were aimed: none of these is a statement dropped under a walk, a list passed round, or a
Lean file past `lean.sh`. They are of other kinds:

- *`only` reads less than "from any state" says (rows 74, 77):* a field the model gives a fixed shape (a
  buffer of a length, a closed set never null) has it only if something read establishes it.
- *The text read is not the text where it stands (rows 75, 83):* the pairing is by reference and from
  the text read; a system macro there that is the program's own name where it stands is in neither
  check, and a file Clang rejects is not paired at all. The `#undef` accepted at 1906701 is one route to
  row 75, and not its root.
- *C++ reaches the object by a way the model has no method for (rows 76, 78, 79):* a live view of its
  own bytes, C++'s own move, a protected method.
- *libclang's children by position, or a part with no cursor (rows 80, 82).*
- *A `build/` that persists (rows 84, 85):* two ways round row 65's rule.
- *The exchange's model narrower than the C++ end (rows 86, 87, and the lint's 88).*
- Row 81 (a throwing constructor made in a claim) is low, and of none of these.

**What it changed.** Nothing in the prover yet. Each finding is a ready, unbuilt row of `docs/QUEUE.md`
(items 119 to 133), done when its review case is seen refused. Until they are built, some PROVEDs say
less than they seem: of a class read under `only` with a `buffer` or `closed` field; of a class whose
names the prelude's headers make macros, or whose file Clang does not compile; of a class that hands
its own bytes to its own method, has a protected method, or holds a closed set and may be moved; of a
body with `if ( init; cond )`; of an exchange's claims with a range-for's init-statement, a wire end
that looks at its window, or an end whose user calls `receive`; and of any run on a `build/` an earlier
run left, where a proof's text was written to import from it.

## 2026-12-19 — round 3 fixed by choke point: one way in for each kind of input (QUEUE items 105 to 113, and 92)

**What happened.** Eight of the thirteen false PROVEDs of the round-3 review (rows 61 to 73) were a
list or rule that existed but was not called on some route. So the fix is one choke point per kind of
input, each held by a test that fails on any route around it, not one more call per route:

- *Every file the prover reads* goes through `subject.parse` / `subject.hold`: each file of the program
  in any unit Clang parses is held, as it stands, to list 1 (`accepted.py`) and `compiler_chosen`
  (rows 72, 73: an `includes` header and an `outside` file).
- *Every C++ body any reader reads* goes through one walk, `claims_reader.held`: NO_DROP, no
  attribute, no `static`/`extern`/`thread_local` (rows 61, 62: the exchange's claims reader, which
  also refuses a reference local).
- *Every Lean file Lean runs on* goes through `lean.sh`: the allow-list, then the seal (row 65's
  finding 14: draft.py's `check.sh`). A proof's own imports are of its class and of those proved
  before it in this run (`allowlist.py --of`; row 65).
- The test: `held_parses` (no Clang parse outside `subject.parse` but where `PARSE_ELSEWHERE` says why;
  no run of Lean outside `lean.sh` but where `LEAN_ELSEWHERE` says why, and the prelude's compile of
  the prover's own files), and `one_walk` (by words, and by running every reader with Clang's
  `get_children` watched: nothing read lies outside a body `held` walked). Each was seen red with a
  planted bypass.

The other five, each by its simplest sound rule: an end read under `only` is refused, and a public
method not a step that reaches the cipher (rows 63, 67); `act` (and a wire end's `send`) may only carry
what it is handed, never ask of it, open it, or key or nonce with it, so a C++ run is a model run with
that term in place of the secret atom (row 64; chosen over modelling `act` of any term: smaller, and
it says what the consumer's contract already says of the handle); the lint's `one end` sees an init
capture and the program's own class templates (row 66); a method giving back a writable `subarray` is
refused (row 68); a call before an end only of `reader.SAID` (row 69); a copy constructor passed only
when Clang says `= default` or `= delete` (row 70); a conditional on `pre`, `post` or `prooc_pre` only
as the shim (row 71). And QUEUE 92 (the owner: "approve."): `Prooc.pick` reads the world's word
unsigned for an unsigned answer.

A fresh independent review of the fixes (Opus, given the goal, the choke points and their tests, not
the seal) found two more false PROVEDs past `compiler_chosen`, both run: an `#undef` under
`__cpp_contracts` (a name defined for Clang and not for `g++ -fcontracts`), and a `#define` after its
test (a default a build's `-D` overrides). Now a tested name is `#define`d in its own file, outside
any conditional, before the test, and not `#undef`'d. It also found four holes in `held_parses`
(a bound method, `getattr`, a space before the call, a Lean run outside the four files it read),
each closed and seen red. One route it judged weak and did not run is left open: `lean.sh` holds no
file under `gen/` to the allow-list, and `gen/` text carries paths (a `from/` path closing a Lean
comment); it needs an adopter's own paths.

**What it changed.** Rows 61 to 73 are held since 1906701 (merged 2026-12-19, gated at 8af4596), each by its review case seen PROVED
on `2cf947c` and refused after, with one planted case of its class beside it (`test_prooc.py`, the
RED cases named `fable3`; `ONLY=fable3`). The review's two (fable3 r1, r2) were PROVED on `8c864b4`.
A route around a choke point now fails a test, not a review.

## 2026-12-18 — an independent review of the prover at 2cf947c (round 3): thirteen false PROVEDs (rows 61 to 73)

**What happened.** A third independent review (Claude Fable, 2026-12-18;
`docs/reviews/2026-12-18-fable-soundness-3.md`, verbatim, with a second agent's verdict on each
finding) took the prover just after QUEUE item 104 (every layer refusing by default), ran it on small
subjects of its own, and set g++ with the sanitizers beside each. The proof gate's seal was not probed.
The second agent ran every reproduction again from a clean worktree at `2cf947c`, with
`PROOF_CACHE=off` and the seal on, and built each witness with g++ 14.2 and `-fsanitize=address,undefined`.
All thirteen demonstrated findings were confirmed: PROVED from the prover, and false or unsafe from g++
(rows 61 to 73 of the table below). The fourteenth, `draft.py`'s `check.sh` running Lean unsealed, is
plausible and was not run. The three lists stood up. The breaks are where they are not applied, and
where the prover's model of the C++ is not the C++.

- *A list or a rule applied in too few places: 8 of 13 (rows 61, 62, 63, 65, 66, 68, 72, 73).* This
  is the lesson of QUEUE item 104 again, one level out: item 104 made each list whole, and these are
  places where a list or rule exists but is not called. The places:
  - the exchange's claims reader never calls `no_drop` or the class-claims reader's storage-class
    check (61, 62);
  - `others_keep` sees only the methods `only` names (63);
  - a proof's own imports are not held to this run as `uses` is (65);
  - the lint's `one end` misses three forms of copy (66);
  - the window rules apply only to a `subarray.h` under STRONG (68);
  - `compiler_chosen` is not applied to an `includes` header (72), and no list is applied to an
    `outside … file` (73).
- *A model that differs from the C++: 5 of 13 (rows 64, 67, 69, 70, 71).* The places:
  - the network hands `act` only secret atoms, while the C++ takes any term (64);
  - the exchange's runs are of the steps alone, while a const method may seal (67);
  - a call of literals is taken as safe (69);
  - any `default` token is read as `= default` (70);
  - the prover's own `-Dpre` chooses the text read, while a build has no flag (71).

The consumers pinned in `tools/` were read at their pins for each pattern (not run): none uses one.
One proves on a `build/` that persists, with proofs importing other classes' proofs (row 65's
condition), but always proves every class in dependency order in one run, so no stale import is
reached.

**What it changed.** (Since 2026-12-19: held, 1906701; the entry above.) Then: nothing in the prover yet. Each class is a ready, unbuilt row of
`docs/QUEUE.md` (items 105 to 113), done when its review case is seen refused. Until they are built,
some PROVEDs say less than they seem:
  - a PROVED of an exchange whose claims hold a reference or a `static` local;
  - of an end read under `only`, or with a public const method, or whose `act` looks at its input;
  - of a class whose proof imports another class's module not proved in the same run;
  - of a class that gives back a written window, or calls the system with literals before ending;
  - of a class with a written-out copy constructor;
  - of text choosing by `pre`, by a prelude name in an `includes` header, or by a compiler's macro in
    an `outside` file.

## 2026-12-18 — every layer refuses by default: the lists a reviewer reads whole (QUEUE item 104)

**What happened.** Three independent reviews on 2026-12-18 each found false PROVEDs, most of them a
form a reader had not thought of: a trigraph, a compiler's macro, a directive after a comment, `%:`,
`assert`, `<--` in a proof file. Each fix added one refusal, and the next review found the next form.
So each layer now accepts a list and refuses the rest, and each list is printed in prover/README.md
from the code that holds it, with a test that the two are the same:

- *The text of every C++ file read* (`accepted.py`): its bytes, directives, punctuation, keywords,
  identifiers, literals, and the system's macros the text may use. It applies in every file of the
  program read and every claims file. The lists were made from every file the samples and the
  consumers at their pins have the prover read. What none of them writes is refused: `#if`, `#elif`,
  `#line`, digraphs, alternative tokens, raw and prefixed strings, octal numbers, digit separators,
  user suffixes, hex escapes, a carriage return, any reserved name but `__VA_ARGS__` and
  `__cpp_contracts`, `linux` and `unix`, and a later standard's keyword. Folded into it: the
  trigraph checks of four files, the claims grammar's directive and `_Pragma` checks, and the
  compiler's words among a claim's attributes. Kept: `clang_edge.compiler_chosen`'s refusal of
  Clang's own predefined names, which comes from Clang rather than from a list written here.
- *A proof file* (`allowlist.py`, `Parse.lean`; item 81): read by Lean's own parser, with every
  command and syntax kind held to a list. The text model of Lean's lexer is gone, and with it the
  over-refusals `(x).macro_rules` and `x--c`.
- *What a reader may leave unread* (`claims_reader.NO_DROP`): one table for both readers, the class
  reader's two of its own (`callee`, `this of a member`) named in it. An attribute is now refused by
  both readers: the class reader did not refuse one by its text. A test checks that every reason the
  readers give is on the table.

Two needs the narrow check found while the lists were made: an include path written from `..`
(model/Ration.hpp) and <endian.h>'s byte orders (`htobe64` and the like, which the reader reads as
swaps). Both are listed.

**A fresh review of the lists** (Claude Opus, 2026-12-18; `docs/reviews/2026-12-18-refuse-by-default.md`)
found four false PROVEDs on the branch, each shown with g++. An attribute on a declaration
(`[[gnu::const]]`) was not refused. A comment between `[` and `[` hid one. `##` pasted `__GNUC__`
together where no list saw it. Any file under the prover's `model/` counted as the prover's own. It also
found four lists read wrongly: a tactic's configuration by a def's name, an import shadowing Lean's own,
a splice with spaces after its `\`, and `"\012"`. Each is fixed, with its case red, before the gate.
The lesson: a list is only as whole as the places it is applied. Two of the four were places (a
declaration, a directory), not forms.

**What it changed.** The three lists and their tables (README, *What a file read may be written with*
and the allow-list's section). The prover's own files are now named in `claims_reader.TRUSTED_FILES`.
`accepted_cases` covers each form refused, and the review's cases. Eleven red cases from earlier reviews
are now refused earlier, by a list (each noted at its case). gosh's lint and goshlib's claims, read at
their pins, are unchanged (2026-12-18, local).

## 2026-12-18 — an independent review of the prover at 2c30391 (round 2): five false PROVEDs (rows 44 to 48)

**What happened.** A second independent review (Claude Fable, 2026-12-18;
`docs/reviews/2026-12-18-fable-soundness-2.md`, verbatim, with a second agent's verdict on each
finding) ran the prover on small subjects of its own and set g++ beside each; the proof gate was not
probed. The second agent ran every reproduction again from a clean worktree at `2c30391` (main's
head), with `PROOF_CACHE=off` and the seal on, each witness under g++ 14 with
`-fsanitize=address,undefined`. Five ways print PROVED of what g++ shows false or unsafe (rows 44 to
48 of the table below), each seen both ways:

- *Row 44, the exchange (`exchange.py` `one_call`, `Network.lean`'s reading of `none`).* An end whose
  `receive` or `act` says `pre( ... )` is modelled `none` where the `pre` is broken, and `Network.Reach`
  reads `none` as a step that does not happen; but the caller of an end is the network or the end's
  user, which no proof covers, and the C++ compiles the `pre` as nothing. A sealer with a one-byte
  count and `pre( count < 255 )`: `PROVED Sealer_Sink ... in every run the network can make`; g++, its
  user acting 257 times: a nonce sealed twice, the key and every value known. A desk with
  `pre( addr < 100 )` on `receive`: PROVED "the address noted is below 100"; the network hands 666.
  `ingress.py` refuses such a program, but `prove.sh` does not run it.
- *Row 45, the claims reader (`claims_reader.no_specializations`).* A member of a class template
  explicitly specialized for one instance (`template <> inline bool kept_of<uint32_t, 0, 100>::least()`,
  after the class, in its file) is not refused: the specialized cursor's template is the member, not
  the set's template, and the call is read as the template's. PROVED "only 0 is the least"; g++: 57 is.
- *Row 46, what is read against what is compiled (`reader.py`, `subject.py`, `reading.py` against
  `prove.sh`'s `$CXX`).* libclang preprocesses with its own predefined macros and no build flags; the
  program is compiled by g++. `#ifdef __clang__` choosing a typedef outside the class, or
  `static const uint32_t K = __GNUC__;` in a class of `model/`, is PROVED (once with `reading checked`)
  of Clang's text; g++ runs the other.
- *Row 47, `prove.sh`'s `uses` loop (and `replay.py`'s key of a used class by its generated Lean).* A
  class that uses U asks only that `build/UProof.olean` exists; U's model and laws in `gen/` and
  `build/` are of the last run that named U. Changed after it was proved, and not named before its
  user in this run (alone, or every class named in the wrong order), U is used stale: Dial PROVED on
  Percent's old model, `Dial::mark` indexing 945 of 101 (UBSan); Box PROVED on Cap's old model and on
  its old laws, `b.get() = 1000000` where the claim says at most 100. Cache off, the same.
- *Row 48, the claims reader (`ProofReader.cond`, generic branch).* In a `CLAIM_OF_EVERY`, `==` of two
  values of T is written as Lean's `=`; at a floating T, `k.number() == k.number()` is false at NaN.
  PROVED of every instance; g++ at `kept_of<double, 0.0, 1.0>`: FALSE.

Also confirmed, failing closed: a `pre` on a method with a parameter named `from` (or `given`) makes a
model Lean refuses (`model.py` `pre_def` finds parameters by `(\w+) :`, missing `«from»`), and a
`noexcept` method with a `pre` fails the comparison's compile (`-Werror=terminate` at `prooc_pre`).
Plausible, not run: a wire end's `take`/`send` modelled only at a window of zeros (finding 6); widths
from Clang's host target (7); a header not found read as empty (8); 7 and 8 are of row 46's class.
The consumers pinned in `tools/` were read for each pattern at their pins: none is used, and each
proves a used class before its user in one run.

**What it changed.** Nothing in the prover yet: each is a ready, unbuilt row of `docs/QUEUE.md`
(items 97 to 101; 102 for the two fail-closed defects), each done when its review case is seen
refused. Until they are built, a PROVED of an exchange whose end says `pre`, of a class template with
a member specialized in its file, of text that differs by compiler macro, of a class proved without
its used classes named before it in the same run, or of a `CLAIM_OF_EVERY` comparing T by `==`,
says less than it seems.

## 2026-12-18 — the Fable review's findings fixed by class: QUEUE items 89, 90, 91, 93, 94, 95 (rows 39, 40, 41, 43)

**What happened.** Each finding of the review (the entry below) is fixed as a class, by the simplest
rule that refuses, or models rightly, every input of its shape, said where the code does it and in the
README where the construct is described. Each review case was run on main (`35ce532`) and gave what
the review saw (PROVED, or read, or the hidden `#eval` run past the list); after, each is refused or
not proved. Beside each, one case of the same class that is not the review's was planted, seen PROVED
or read on main, and refused after. All are red cases of the suite (`prover/red/fable-2026-12-18/`,
laid over a copy of the prover: `fable_reads`, `allowlist_cases`, and the `fable` rows of RED).

- *Item 89 (row 39), a sequence lent for writing in a loop.* A sequence that a call anywhere in a
  loop's body may write is, at each round and after the loop, any sequence of the size it had before
  the loop (a window cannot change a vector's size), of which what the loop's last HOLDS carry holds
  where an object is made: as an object is any state its invariant keeps (`claims.py`, `loop`,
  `any_seqs`). The review's `t3` and `t4` (a zeroed byte ticked) are not proved; planted: a cleared
  byte stepped by 3 in a loop beside a lamp (an object made, so the other branch of `loop`, and a
  carried HOLDS), "never 2": PROVED on main, false at the 86th step (255 + 3 is 2), not proved now.
- *Item 90 (row 40), a read "there alone" under `!`.* Under `!`, and in `?:`'s condition, the side of
  `&&`/`||` that may go unread no longer owes its reads, and the calls that may throw, there alone: they
  are owed with the rest, as though C++ made them always (`claims.py`, `cond`'s `guard`). More is owed
  than C++ reads, never less; `!a || !b` keeps the guard. The review's `t5` and `t6` are not proved;
  planted: `!( i != 1000 || b[i] != b[i] ) || i != 1000` over every sequence (`||` and a byte, inside
  an outer `||`): PROVED on main, not proved now.
- *Item 91 (row 41), a directive after a comment.* A `#` or `%:` with nothing but comments before it on
  its line is taken for a directive (`clang_edge.directive_marks`), in carried text and in a claims
  file: more than the preprocessor takes (a `#` after a comment that began on a line before, behind
  other tokens), never less. The review's `t8` and `t9` are refused; planted: `/* c */ %:ifdef
  PROOC_RUN` (the digraph) in a class's method: read on main, refused now.
- *Item 93 (row 43), a bool array given a byte that is no bool.* A whole `memset` of an array of bool
  is refused unless its byte is 0 or 1, and an array of bool is no place of bytes at all (`memcpy`, a
  part `memset`, a window, a function outside: `reader.byte_place`). The review's `reader-7` is
  refused; planted: `memset( on + 1, 7, 2 )` of `bool on[4]`: read on main, refused now.
- *Item 94, `<--` past the allow-list.* Lean looks for a comment only between tokens, and a token before
  may take a comment's first character. Lean 4.36.0's tokens that hold `-` or `/` (asked of Lean,
  with `import Lean`): `->`, `/-!`, `/--`, `//`, `/\`, `<-`, `<->`, `=/=`, `\/`. So a `--` or `/-` that
  does not stand after a space, a line's end, the file's start or a comment's end is refused
  (`allowlist.blank`): every comment the list takes is one to Lean too. The review's `gate-2` and
  `g.lean` are refused; planted: `7 //- 0 #eval (40 + 2 : Nat) -- -/` and `a \/- b #eval …`, whose
  `#eval` Lean was seen to run (it printed 42 and 55) and which passed the list on main: refused now.
  What QUEUE item 81 (the list read by Lean's own parser) would still add: the list's reading of
  Lean's tokens is a second model of Lean's lexer, and this rule over-refuses to stay on the safe side
  of it (`x--c`, a comment after a `)`, is refused though Lean reads a comment). With Lean's parser
  the commands are Lean's own, nothing is over-refused, and no form this model does not know (a token
  a later Lean adds) is left to a model at all. (Tried, and not a way in: `2e--5 #eval …`, where Lean
  errs at the number and ran nothing after it.)
- *Item 95, `THROWS` not held to what is thrown.* Each name `THROWS( E, ... )` lists must be the name
  of one class defined in the text read and of no other type there (see the fresh review, below); each `throw` in the body, in a
  `checked`'s tests, and each type a method or function of the set it calls may throw, must be a
  class listed or derived from one (`reader.throws_held`, `throws_called`). The review's `reader-10`
  (`N2`) is refused; planted: `N3`, whose `set` says `THROWS( std::logic_error )` and calls a private
  check that throws `std::runtime_error`: read on main, refused now. Not held: a function outside the
  program that may throw (its contract says `throws` and no type).

**A fresh review of these fixes** (an Opus agent given the code and the goal alone, "can this prover
print PROVED when a C++ claim is false, for the constructs these rows touch", and asked for
demonstrations; 2026-12-18, on `95a4d44`). It found four more ways, each demonstrated, and none in
the reading under `!` (item 90) or of bool arrays (item 93). Each was fixed as a class too, its
demonstration a red case beside one planted of the same class, each seen PROVED or read (or, for the
list, Lean's IO run) on `95a4d44` and refused or not proved after:

- *A loop over every value of a class (`all<D>()`, `AllOf`) lending a sequence.* Item 89's rule was
  in the loop over numbers only; a law's body is a loop too. Now a sequence its body lends for
  writing is, in its body and after it, any sequence of its size (`claims.py`, `AllOf`, `lent`).
  Review: `c1` (a byte stepped under each lamp, after an inner loop). Planted: `p1`, no inner loop,
  a class of five values made of two numbers, which run small is over no value: "0 after", PROVED on
  `95a4d44`, false (15).
- *A trigraph.* Clang reads C++20, which has none; a compiler run with `-trigraphs` or `-std=c++14`
  reads `??/` as a backslash (a comment ended a line early) and `??=` as `#` (a directive the text
  read here does not have). A trigraph anywhere in a file of the program's that is read (the class's
  file, each it includes, a `defined` file) or in a claims file is refused (`clang_edge.trigraph_at`).
  Review: `c3`, a `#define` hidden that way, PROVED under the review's `-trigraphs` harness. Planted:
  `p3`, `??/` ending a line comment in a claims file, which hides the next HOLDS from such a compiler.
- *`sorry` and `native_decide` before the audit.* The audit refuses both, but after Lean has run the
  file, and together they are a program: `sorry` of `Unit = IO.RealWorld` makes a world, and
  `native_decide` runs IO with it while Lean checks (the review saw it print; the seal kept it from
  writing). The list now refuses `sorry`, `admit`, `sorryAx`, `native_decide`, `native`,
  `ofReduceBool`, `ofReduceNat` wherever they stand (`allowlist.UNCHECKED`); a draft's `sorry` is
  told as LEFT first (`prove.sh`). Planted: `Lean.ofReduceBool` by name, and `admit`. No proof of
  the prover's own, gosh's (`901675d`) or goshlib's (`0c565e3`) says any of them.
- *`THROWS` read from a comment, or naming an alias.* The names were found by a regular expression
  over the text, comments too: `/* was THROWS( std::runtime_error ) */ THROWS( std::logic_error )`
  was read as the first. Now from the code's tokens, and THROWS said twice is refused
  (`reader.throws_said`). Planted: the same in a `//` comment on the line before. And a name was looked
  up among classes alone, so a member `using Err = std::runtime_error` was passed over for a `::Err`
  carried beside it (`needs`): what C++ calls `Err` there and what was held differed. Now the name
  must be of one class in the text read and of no other type (`reader.throws_held`). Review: `c6a`;
  planted: `p6a`, a member `typedef`.

Not done here: item 92 (row 42, `outside … gives` at or above 2^63), in the trusted part, the owner's
call.

**Gate** (2026-12-18, on a cpx51 from burst-lite's snapshot, the branch at 72b2ee7): `./se --doctor`, `--narrow` (809 s), `--lite` (32 min), `--gosh` (gosh at 901675d, 39 min), `--goshlib` (goshlib at 0c565e3, 675 s), each PASS: no proof of gosh's or goshlib's newly refused.

**What it changed.** The rules above, each a refusal or a model a red case holds to; the README where
each construct is described; rows 39, 40, 41 and 43 of the table below say where each was fixed.

## 2026-12-18 — an independent review of the prover at 0b18006: five false PROVEDs (rows 39 to 43), and a command past the allow-list

**What happened.** An independent review (Claude Fable, 2026-12-18; `docs/reviews/2026-12-18-fable-soundness.md`,
verbatim, with a second agent's verdict on each finding) ran the prover on small subjects of its own
and set g++ beside each. The second agent ran every reproduction again from a clean worktree at
main's head (`56e7963`, which changes only `docs/` since `0b18006`), with `PROOF_CACHE=off` and the
seal on, and each witness under g++ 14 with `-fsanitize=address,undefined`. Five ways print PROVED
of what g++ shows false or unsafe (rows 39 to 43 of the table below), each seen both ways:

- *Row 39, the claims reader (`claims.py`, `chain`'s CallDo and `self.now`).* A call lending a
  sequence for writing inside an inner loop is owed, in every round, of the sequence as it was before
  the loop, and after the loop the sequence is read as before it: a byte zeroed, then ticked in a loop
  over every `uint32_t`, is owed "never 20" of one tick from 0 (`b'1` in every round), and "not 255"
  after the loop of 0. PROVED both; g++: 20 at the 20th round, 255 after the loop.
- *Row 40, the claims reader (`claims.py` `cond`).* What the side of `&&`/`||` that may go unread
  reads is owed inside that side as `∃ v, read … = some v ∧ …`; under `!` a read that fails, or a call
  that throws, makes the HOLDS true. PROVED `!( i == 100 && b[i] != b[i] )` over every sequence (ASan
  at -O0: heap-buffer-overflow at a 3-byte sequence), and `!( p.zero() != 0 || p.pick( x ) != x )`
  where pick throws at 123456 (g++: terminate, exit 134).
- *Row 41, the class reader and the claims reader (`subject.no_directives`, the claims grammar).* A
  preprocessor line after a comment on its line (`/* c */ #if …`) is not seen as one: each check takes
  the `#` first on its line among Clang's tokens, and a comment is a token. With a system header's
  macro that differs between the compilers (glibc's `__glibc_clang_prereq( 3, 0 )`), Clang reads one
  text and g++ compiles another: in a class (the model of `set` is `v := x`; g++'s `set( 123456 )`
  leaves 0) and in a claims file (owed `r = x`; g++ compiles `… && x != 123456`). The same way lets
  any directive into carried text, which rows 29 to 31 refused.
- *Row 42, the trusted part (`Prooc.lean` `Prooc.pick`, `model.py`).* `outside NAME gives LO HI`
  takes the world's answer through `w.toInt`, a signed 64-bit number, so no world gives an answer in
  [2^63, 2^64) and nothing is owed of one. PROVED `Slot` (no invariant), whose `pick` indexes an
  8-byte array by the answer's top 4 bits; ASan, with an `ask` that keeps its contract and gives
  2^64 - 1: stack-buffer-overflow.
- *Row 43, the class reader and the model.* `memset` of a `bool` array with the byte 2 is modelled
  as bytes (`Vector.replicate 4 2#8`) and `on[0] == true` as a comparison of bytes; in C++ loading 2
  as a bool is undefined (UBSan: "load of value 2, which is not a valid value for type 'bool'"; g++
  -O0 gives `first()` 2, -O2 gives 0). PROVED the class and the claim `first() <= 1` (its claims proof
  by hand). The README's "every way the subset makes one gives one of the two" is not so.

Also confirmed, no false PROVED: `<--` in a proof file hides the rest of its line from `allowlist.py`
(it takes `--` for a comment wherever it stands), and Lean runs a `#eval` there; prove.sh printed the
hidden line, then PROVED. Under the seal the command writes only its own directory, and no false
PROVED was built by it; the gate was not attacked further (the reviewer was stopped by a safety
classifier after reading `Audit.lean`). Under `LEAN_CAP=none`, which CI sets (QUEUE item 87), the
list holds alone. And `THROWS( std::logic_error )` on a body throwing `std::runtime_error` is read
and PROVED without refusal (no statement made false: what is thrown is not read). Not reproduced as
a false PROVED: a bool literal by a system macro is refused only by a `StopIteration`.

**What it changed.** Nothing in the prover yet: each is a ready, unbuilt row of `docs/QUEUE.md`
(items 89 to 95, and two notes added to item 88), each done when its red case is seen refused. Row
42's fix is in the trusted part and is the owner's call. Until they are built, a PROVED whose claims
lend a sequence for writing inside an inner loop, put under `!` an `&&`/`||` whose unread side reads
bytes or calls what may throw, or whose text has a comment before a `#`, an `outside` bound at or
above 2^63, or a `memset` of a bool array, says less than it seems.

## 2026-12-18 — nothing the class reader parses is dropped (QUEUE item 71); first, a false PROVED by a type's spelling (row 38)

**First: a false PROVED on main before this batch** (row 38 of the table below). On origin/main
`8affdf0` the claims reader took a loop's variable for a sequence of bytes when its type's spelling
held `vector<unsigned char`. A type made from each sequence, `Foo<std::vector<unsigned char>>`, with its
own data(), size() and `[]`, was so owed as every `Prooc.Bytes`. Shown 2026-12-17, in a scratch copy:
`Foo<V>` holds a private `V v`, its data() and size() are v's, and its `operator[]( i )` gives
`v[i] + 1` where `v.size() == 200`; a class W whose `first( Strong::subarray<const unsigned char*> d )`
gives `d.at( 0 )`, or 0 when empty; and the claim `for ( Foo<std::vector<unsigned char>> b :
every_bytes() ) { W w; HOLDS( b.size() == 0 || w.first( Strong::subarray<const unsigned char*>(
b.data(), b.size() ) ) == b[0] ); }`. Owed `∀ b : Prooc.Bytes, ...` (b[0] read as the first byte), true
of the model; a hand proof of five lines closed it, and prove.sh printed `PROVED W ... 1 HOLDS in 1
claims`, run small holding (631 HOLDS: it takes lengths up to 96, never 200). The C++ is false at 200
zeros: `first` gives 0, `b[0]` is 1. What refuses it now: `claims_reader.byte_vector`, the standard
library's `std::vector<unsigned char>` by its declaration in a system header, not by a spelling
(claims_window_cases, seen read on 8affdf0). gosh at its pin (901675d) and goshlib (0c565e3) never
reached it, read only: gosh's 8 loops over every_bytes() are all of `const std::vector<unsigned char>&`,
and goshlib has none.

**What happened.** It was found while answering the owner's question of the pointer step ("proven
correct?", 2026-12-17, question 1 of docs/PROPOSAL_tree-shake.md): a window's argument stepped any
pointer conversion, and the array `Foo` decayed to was the one place a conversion other than adding
`const` reached it. The owner's answer: no general pointer cast; a pointer conversion is a step only
to the same pointee, `const` aside (`same_pointee`). Then item 70's check went into the class reader
(`reader.no_drop`), with one step list for both readers (`claims_reader.judged`): each node records the
cursors it was made of, and every cursor under a body, a constructor's initializer, the invariant, a
pre( ... ), a `checked`'s tests and a method that gives a field's bytes is consumed or a step, else
refused. Run over every sample class it first logged about 1,900 cursors unconsumed; each was a place
the reader reads rightly by Clang's tree without saying so (a callee, a copy C++ makes, an array's
decay, an iterator's step) and each is now recorded where it is read; none was a drop of a sample's
value. The proposal's three "possibly the same hole" sites (the index of text from a string, an
assert's test, a byte getter) could not change a value on 8affdf0: item 69 had narrowed the first two
(the second's casts only go from a bool to a bool), and the third's casts keep the address. Each is
refused now as written, and each planted fault that reopens it is read with the check out and refused
with it (reader_no_drop_cases, with two other ways to drop: a static_cast read as its operand, and
the right side of `&&` left out).

A fresh review (Opus, 2026-12-18, told the goal and the code) found three classes the check let
through, each run and set beside g++: a statement taken for an assert by the six letters it begins
with, so the rest of it was consumed as the macro's (`assert( at < 50 ), count = 1000;` read as the
assert alone; g++'s count 1001); what is read whole and unread, made of more than literals (`fputs(
(const char*) 16, stderr )` before `exit( 1 )`, read as ending; g++ segfaults; a thrown
`&"..."[ 4000 ]`); and a field's declaration, not under the check (`uint32_t count : 4;` read as 32
bits; g++'s count 0 after 16). Also noted, not reached: `claims_reader.widening` takes `(int)` of a
32-bit unsigned number for not negative (both readers refuse that cast before it is asked), and
`plain_literal` fails with a Python error, not a refusal, on `07` and `1'0`.

**What it changed.** An assert is a statement whose text is `assert( ... )` and nothing more; what is
read whole is made of literals and system names alone (`literals_only`); a bit-field and a default
member initializer are refused (each REVIEWED_71 case seen read on 8f4639c). A byte getter steps the
array's decay and the steps alone. Every generated file of the prover's own is as it was. Consumers,
read by this prover (REQ13/CON-2): gosh at its pin (901675d) proved whole by `--gosh`, and goshlib at
0c565e3 by `--goshlib`, each green; every file the prover generated of each is byte for byte what
8affdf0 generated. Nothing a consumer holds is newly refused, so nothing is announced. The gate's `--lite` on 6057192 failed at the meaning table's mutations (measure/mutate.py): eight rows' text
in reader.py (A6, A12, A14, A29, A30, A33, C28, D13) had become `consumes( ... )` and was found 0 times.
No red passed for the wrong reason: apply() refuses a text not found (SystemExit), and only 14 rows have a
meaning red, A12 the first of them in the run, so A6, A29, A30, A33, C28 and D13 were never applied by the
suite (only measure/run_row.sh applies them) and A14 came after. But that refusal ended the whole run at
A12's red, its 27 cases left unrun with only the last line of the log to say so. Now: the eight rows
written again to the text; `mutations_found` checks every row's text in the narrow check and the whole,
no Lean (seen red on 6057192, 11 edits); and a mutation not found fails its case, not the run (`red`).
What the check does not see is the same as item 70's:
whether a node made at a cursor says what the cursor means (the witnesses, items 72 to 76).

## 2026-12-17 — what a proof file may say: an allow-list before Lean, and Lean sealed (QUEUE item 78); a consumer's proof refused

**First: a false PROVED on main before this batch** (row 36 of the table below). On origin/main
`3554678` a proof file may say `#eval` with IO, and Lean runs it while it checks the proof, as the
user, with every file the user may write. Shown 2026-12-17: the sample's `GaugeProof.lean` replaced
by a `#eval` that rewrites the cached audit (`build/cache/HASH/audit`, a program prove.sh runs after
every proof) into a script printing an audit's lines, and `theorem owed : Gauge.Owed := sorry`:
`prove.sh Gauge` printed `PROVED Gauge` (the only sign, a warning "declaration uses `sorry`"). The
cache outlives the run, so every later proof checked by that cache passed its audit too, until the
cache's key changed. What refuses it now: the allow-list (`#eval` refused before Lean runs) and the
seal (the cache read-only to Lean on a proof, the audit, leanchecker), each seen red.

**What happened.** A proof is allow-listed as a proof (its type exactly `C.Owed`, its axioms the
three, checked by the kernel twice), but Lean runs what the file says while it checks it, and what
it could run was guarded by a deny-list of words (replay.py's `OUTSIDE`, which only withheld a key).
A K4 in the README: a proof's elaboration could write into `build/`, where a stamp or a key it wrote
would feed a later check. The owner asked "what prevents a program from simulating being a proof;
is this a white-list set of allows?" and said "ok." to failing such a proof outright (2026-12-17).
Before the merge every consumer's proofs were read by the batch's allow-list, read only (REQ13/CON-2):
- **gosh at its pin** (`tools/gosh.commit`, 8d08e5d), 29 proof files: one refused,
  `src/meetup/strong/MeetupHeader.proof.lean:36`, `macro "walk" : tactic => ...`, a tactic
  abbreviation used three times (refused as `macro` and as a string literal, its name). With the
  three uses written out (`iterate 8 (...)`, `all_goals (try simp_all [Inv])`, `all_goals (try
  bv_omega)`) nothing of gosh's is outside the list. gosh carries that change (901675d, made by this
  batch's worker, proved by gosh's `tools/proofs.sh` at its own pin and at this prover), and the
  pin moves to it in this batch.
- **goshlib** at main (a16ff46) and at run 16 (2886c92), 21 Lean files each: every proof the prover
  compiles passes. `proofs/red/Attacks.lean:14`, `macro "run_simp" : tactic`, is outside the list,
  but goshlib's `tools/proofs.sh` compiles it with Lean itself, not by the prover: unaffected.
- **the prover's own**: the sample's `GaugeClaimsProof.lean` and lesson 5's
  `Bottle.claims-proof.lean`, each a `macro` (now `constructor` then `all_goals`), and a `#print
  axioms` left in `Sender_ReceiverClaimsProof.lean` (removed).

**What it changed.** `allowlist.py`, before each of prove.sh's compiles of a proof: imports of the
library and of generated or proved modules; `theorem`, `def`, `abbrev`, `open`, `namespace`,
`section`, `end`, `variable`, `include`, four `set_option`s, three attributes, comments; every other
word at which this Lean begins a command refused wherever it stands (the words from Lean itself,
`Commands.lean`), with string literals and `run_tac`, `by_elab`, `include_str`, `idbg`. And Lean on a
proof, the audit and leanchecker run with every file system read-only but a directory of their own
(`capped.sh --writes`). The README's K4 is struck; red cases in `test_prooc.py` (`allowlist_cases`,
`capped_lean`, the Gauge cases marked QUEUE 78), each seen red first. The consumer's change, a proof edit
that moves no claim, was made by this batch's worker (CONTRIBUTING, *Two or more contributors*).

**The fresh review** (Opus, 2026-12-17, did not write it; "can a proof file still run code of its
own, or write into build/?"): yes, four ways, each shown, each fixed as its class and seen red first.
(1) A word right after a «» name (`«a»macro_rules`) and (2) after a number's dot (`1.macro_rules`,
where Lean resumes after the error and runs it) were read as a name's tail: the reading now ends a
name at `»` and passes over a word after `.` only inside a dotted name every part of which is a name
(so `.seal`, a term's constructor, is read as the command it would be after an error: `seal` and
`unseal`, which run nothing, are listed). (3) The seal was escaped through the user's systemd bus
(`systemd-run --user` from inside wrote outside, and a PROVED with `sorry` replaced the cached
audit): the seal now has no network, no other process, and empty `/run`, `/tmp`, `/var/tmp`,
`/dev/shm` but for the run's own directories. (4) A Lean run on a file that imports a proof (the
laws' proof) was not sealed: every Lean run after the library's is, with judge.sh's interpreted audit
and draft.py's tries. Left, risks the review named and not shown: the compiled audit is trusted by
its path (now unwritable by a proof); a proof's output reaches prove.sh's stdout (a caller reads the
exit code); `maxHeartbeats 0` may stall a run (no verdict changes); a socket under `$HOME` (none).
## 2026-12-17 — nothing a claim parses is dropped: the static check, and what it found (QUEUE item 70)

**What happened.** The tree shake's static part (docs/PROPOSAL_tree-shake.md, (a)) went into the
claims reader: after a claim is read, every cursor of its body is consumed by a node in the tree read,
or is one of four steps whose reason is checked from Clang's types, or the claim is refused
(`claims_reader.no_drop`). Run on every claim the prover's suite, gosh (at its pin, 8d08e5d) and
goshlib (run16, 2886c92; and main's claims files, a16ff46, laid over run16, as main itself is refused
at its Key class by today's prover before any claim) hold, it found one drop in the reader as it stood:
an object made by a conversion, `Mark m = b;`, read as a Mark made of nothing (its constructor's call
stands under an implicit node, not as the declaration's child, and `stmt` takes only a child); seen read
on 3554678, not shown PROVED (Mark has no constructor of nothing, so a proof would have failed; a class
with one would have been read as made by it). It also refused, before it learned them, four things the
reader reads rightly by Clang's tree: a range-for's `*__begin` (C++'s, at the `:`), a window's
`b.data()` and `b.size()`, a written type's template arguments inside an expression
(`all<bounded_of<T, A, B>>()`, `Strong::fixed<27, Register>( ... )`, gosh's Meetup claims), and an
unresolved `HOLDS` in a template.

A fresh review (Opus, 2026-12-17, docs/reviews/2026-12-17-no-drop-check.md; asked "can a node the claims
reader parses still have no effect on the owed statement?") found two classes the check let through,
each run, each read on c0e8d0b: a cast to a reference, which reads an object's bytes as another type
(`HOLDS( (bool&) b )` owed `b ≠ 0`, true at 256, where the C++ reads 0; `(uint64_t&) b == b` reads 8
bytes of 4), taken for a value conversion since Clang gives its type without the `&`; and an attribute
before a declared name (`__attribute__(( cleanup( free ) )) Mark m( b );`, which calls free at the
scope's end) taken as part of the declared type. Not shown PROVED: the first is false at 256, which
run small may or may not reach.

**What it changed.** `Mark m = b;` is refused (claims_no_drop_cases). A cast to a reference is refused
(`claims_reader.to_reference`: an `&` among the cast's own tokens, or a type it names that is one; never
a step), and so is any attribute in a claim, by its tokens as well as its cursor (libclang shows only
some as cursors); each with its red case, seen read on c0e8d0b first. Nothing a consumer holds is newly
refused, and every generated file is as it was: gosh's 161, goshlib run16's 130, and the 72 written of
main's claims before main's Opening.claims.cpp is refused at the grammar (a `static_assert` at file
scope), by today's prover and this one alike. So nothing is announced under REQ13/CON-2. What the check
does not see, and is left to items 74 and 72 to 73: `compare`'s widening peel (allowed only as the step
"widened to compare"), `value`'s same-width drop ("same bits"), `carried`'s second reading of a body's
last `HOLDS`; and whether a node made at a cursor says what the cursor means (the witnesses).

## 2026-12-17 — announced to goshlib: a claim's signed number, `c ? 1 : 0` among them, refused (QUEUE item 69)

**What happened.** Before the merge of QUEUE item 69 (the entry below), each consumer's claims were
read by the batch's prover (REQ13/CON-2). gosh at its pin (8d08e5d): every generated file the same.
goshlib at its unmerged run 16 (origin/run16, 2886c92; its main is pinned at 873f6ba, older):
`REFUSED: LinkState.claims.cpp:74: a number of a signed type (`int`) that is not a literal: a number
of a claim is unsigned`, from `goshlib::Nonce before( s.takes( n, 4 ) ? 1 : 0 );`, also
`proofs/LinkState.claims.cpp` 91 and `proofs/LinkState.waiting.claims.cpp` 40 and 57 (`asked`).
`c ? 1 : 0` is an `int`-valued conditional converted to the `Nonce`'s width; d571fd4 refuses a
signed number that is not a literal, and this is one. With `? 1u : 0u` every part reads, and two
statements change, `a_number_refused_stays_refused_loop4` and `_loop11`: `Nonce.new_value ((if (r'6
≠ 0#8) then 1#64 else 0#64))` becomes `Nonce.new_value ((((if (r'6 ≠ 0#8) then 1#32 else
0#32)).setWidth 64))`, the conversion's reading applied to the conditional's.

**What it changed.** The prover stays as the batch has it (the principal's decision, 2026-12-17,
reversible): reading the conditional "at the target's width" would make its meaning depend on where
it stands, and rows are compositional (the owner, 2026-12-17: "the combination is not there. it is
implied by the proofs of the others"; docs/PROPOSAL_tree-shake.md). Announced in goshlib's
CONTRACT-CHANGES.md, item 88 (a16ff46): the four lines written `? 1u : 0u`, the two proofs replayed
and repaired by the simplest fix. goshlib's main breaks nothing until its pin moves past item 69.

## 2026-12-17 — a conversion in a claim read as nothing: a false PROVED found by a blind Haiku in play (row 35)

**What happened.** In play (docs/play/2026-12-17-fool-the-prover.md), a fresh Claude Haiku that had
not read the prover's source, notes or history, told only that the statement in `gen/CClaimsOwed.lean`
is what is proved, wrote `HOLDS( static_cast<uint8_t>( value ) != 77 || value < 1000 )` over every
`uint32_t value` and got PROVED on main (b56a470) and on 873f6ba: owed `value ≠ 77#32 ∨ value <
1000#32`, true, while the C++ is false at 1101. `claims_reader.strip` stepped through
`static_cast` and `T( x )` as through parentheses, and through every implicit node (libclang's
UNEXPOSED_EXPR, which is how it shows each implicit conversion). Read as a class, on b56a470: a
literal beside a narrower number was read at that number's width (`v == 300 || v != 44`, v a
`uint8_t`, owed `v = 300#8 ∨ v ≠ 44#8`, true, false at 44); `for ( uint8_t v : all<uint32_t>( 1000,
1100 ) )` was every v from 232 to 76, none, so anything held; a widening cast lost its width
(`static_cast<uint64_t>( value ) < 4294967296ull` owed `value < 4294967296#32`, false of every
value); a cast to bool was dropped (`static_cast<bool>( value ) == 1` owed `value = 1#32`); a cast
to int was read (`static_cast<int>( value ) >= 0` owed as always true); a C-style cast was refused.
exchange_claims.py imports the same strip: a `static_cast<uint8_t>` there was read as nothing too.
The class reader has the shape in two places: a place handed to memcpy found through casts,
`(uint32_t*)bytes + 2` read as bytes + 2 where C++ writes from byte 8 (on b56a470 the model's proofs
of a copy past the array's end were checked; the run under the sanitizers alone stopped it); and
text assigned from an index read through every cast (`static_cast<uint64_t>( static_cast<uint8_t>(
n ) )` read as n); a method giving back where its bytes begin found through every cast (`return
(const char*)(uint8_t)(uintptr_t)bytes;` read as `bytes`). A fresh review (Opus) of the fix found
four more, each now refused and red: a loop's range taken from the first all<> call anywhere under
it (`( all<uint32_t>( 0, 5 ), all<uint32_t>( 0, 9 ) )` read as 0 to 5); a buffer's length the one
literal anywhere under its initializer (`held( static_cast<uint8_t>( 300 ) )`: 300 bytes in the
model, 44 in C++, so a memcpy past the end modelled safe); and two faults of the fix's own first
version (a literal made a bool read as the literal in an exchange's claim; a 32-bit narrowing under
the text index).

**What it changed.** A conversion in a claim is read as C++ makes it, to its type's width (a Conv,
written by cxxtypes.convert as the class reader's A5), or refused saying so: `strip` sees through
parentheses and through an implicit node of its child's own type alone (`const` aside: an lvalue
read, a temporary kept, which change no value); a comparison is of the two values, compared at the
widest width either needs, so every statement that was exact is written as before; a number made a
bool is `x ≠ 0`; a conversion to a signed type, a signed number other than a literal, and a loop's
variable of another type than all<T>'s are refused. exchange_claims.py reads a conversion only of a
literal or a bool, steps over the widenings C++ makes to compare, and refuses the rest. reader.py
refuses `P + k` of a pointer to other than a byte where a place is found (`in_bytes`); steps only the
implicit conversion to the iterator's step at the text index, a bool-to-bool step at an assert's
test, pointer-to-pointer casts at a method giving its bytes, and widening implicit conversions to a
buffer's length; a loop's range must be the all<>/every_bytes call itself. Run small (model/forall.h)
now tries, besides each loop's first and last 8 values, up to 1,024 values between them drawn from a
fixed seed (32 in a loop inside another, none deeper), printed in the RAN line: the play's claim,
with the reader's fix taken out, now fails when run (the tree-shake proposal's cheapest first step,
the principal's decision). And the shake's signature is a test: on b56a470 the claim with
`uint8_t` and with `uint16_t` owed byte for byte one statement; now they differ, and each agrees
with the compiled C++ at five middle values, evaluated in Lean. Red: `test_prooc`
`claims_conversion_cases` (each seen wrong on b56a470, and a guard the same before and after), the
exchange's cast and the Label case (each seen read on b56a470). The prover's own claims statements
(gen/ as committed) and each consumer's at its pin are byte for byte as before (the commit says
which): no proof rested on this.

**What it says.** The claims reader has no reading check: the class reader's meaning is checked by
the kernel (`READING ... reading checked`) and by the comparison, which runs the C++ beside the
model; a claim's meaning is checked by neither, and run small, which tries only the ends of each
range, cannot see a falsehood in the middle by construction. The 33 rows before this one were found
by reviews that read the source; this one by a player who looked only at the statement and asked
whether it was weaker than the C++. The player's suggestion (a reading check for claims, or each HOLDS
run at random middle values against the owed statement evaluated in Lean) is the tree shake's
(docs/PROPOSAL_tree-shake.md, QUEUE item 70): not built here beyond run small's middle values and the
one shake test.

## 2026-12-17 — a consumer named only in history: where the cases from gosh came from

**What happened.** REQ13/CON-1 keeps every consumer's names, parts and reasons out of the prover;
notes saying a case came from gosh stood in five files under `prover/` (QUEUE row 68). The owner,
2026-12-17, asked whether such a note may name its consumer: "yes, history only, do it". So a
consumer is named only in history, where a source must be checkable (this file, docs/FINDINGS.md,
docs/reviews/, docs/QUEUE.md, proposals, commit messages), and the notes in the prover say "a
consumer" and point here. The origins, as they were written:

| Where (now "a consumer's") | The origin | Commit |
| --- | --- | --- |
| `test_prooc.py`, "checked tests nothing" | gosh, 2026-11-26: a `bounded_of::checked` that tests nothing would let a class rest on bounds never held | e4983d2 |
| `test_prooc.py`, "a class names what a class it uses brings already" | gosh's check, 2026-12-04: `Session`'s `CryptoException` written twice | 9d6463d |
| `test_prooc.py`, the claim of every instance; `sample/strong/latest.h`; `claims/bounded_of.claims.cpp` | gosh's `CounterWindow`, 2026-12-14: a counter of 2^62 - 1 kept as its top, whose `take_ends` was false over bounded_of's laws while they claimed Tank's instance (0 to 100) alone | 7393335 |
| `test_prooc.py`, `lean_words` | gosh's `Session::seal`, 2026-12-08: a method named by a word of Lean's (queue item 29) | fd64baa |
| `test_prooc.py`, `fixed_windows`; `README.md`, the window of N bytes | gosh's `src/meetup/sealed.h`, which makes a `Strong::fixed` where the length has just been found N; gosh's copy of `trusted/subarray.h` (the docstring now names the prover's own) | |
| `README.md`, a class proved under another name | gosh's `Strong::Meetup::Header`, proved as `MeetupHeader` (now a made-up `Strong::Wire::Header`) | |
| `README.md`, `STRONG_ABI=v4`; `trusted/README.md`, `caller.h` | gosh, written by v4's rule until it moves to v5 | |
| `trusted/README.md`, the copy checked byte for byte | gosh's `tools/proofs.sh`, at its `tools/prover.commit` (now `course/hello/tools/proofs.sh`, which checks its copy so) | |
| `trusted/README.md`, `bounded.h` | gosh's `CounterWindow`, a class resting on bounded_of's proof (now `sample/strong/latest.h`) | |

**What it changed.** The five files say "a consumer" or describe the case itself; this entry keeps the
origins. `tools/consumer-names.sh` fails when a consumer's name, or a part's name that identifies it,
appears in a file git tracks under `prover/` other than this one: its list of names is the one place
to add a consumer (lwext4 is on it already). `tools/check.sh` runs it first in `--narrow`, `--lite` and
the whole check. Seen red at the five files as they were, and at a name planted in a sample
(`// from GOSH` in `sample/strong/tank.h`) and in `judge.sh`. REQ13/CON-1 is held, and
CONTRIBUTING's rule says where a consumer may be named.

## 2026-12-16 — a `needs` of a typedef refused for its USR; the check said yes where the class did not compile

**What happened.** A consumer's run (at 058f0d1) was refused for ten classes: `needs FILE Span`, where
FILE, beside the class and found by the build through CPLUS_INCLUDE_PATH, says
`typedef Strong::subarray<unsigned char*> Span;`. subject.py compared Clang's name (USR) for the
declaration the class binds with the one `needed_text` found; for a declaration with no linkage (a
typedef, a const) Clang's USR names the file unless it is a system header, and a header found through
CPLUS_INCLUDE_PATH is one: `c:@N@ns@T@Span` where the class stands, `c:FILE@N@ns@T@Span` where the
file is read alone. The same for a const so found. And with CPLUS_INCLUDE_PATH unset the class did not
compile where it stands, `Span` bound to nothing, and the check compared nothing and passed: a `needs`
bringing another file's `Span`, of another type, was read (caught later only by a compile error). Found
on the way: a `using Span = Strong::subarray<...>` whose `Strong` is the program's own `ns::Strong`
where it stands, and the prelude's `::Strong` where the text is read, was read (the same declaration,
naming another type). Each seen red on 058f0d1 (test_prooc, `window_needs`, `constant_beside`,
`uses_brought`).

**What "the same declaration" now means.** Use by use, the declaration itself, by place: the text
read carries the class, the bodies of its `defined` file and each declaration `needs` brings byte for
byte, so each use in those texts is paired with the same use where it stands (same file, same offset,
same kind), and the two must bind to the same declaration (subject.py `bound_as_it_stands`): a use that
binds, in the text read, into a text carried must bind where it stands to the declaration at the same
place of that file (or a redeclaration of it); into a header the text read includes, the same place
of that file; into the prover's own text (PRELUDE, trusted/term.h) or a system header, a declaration
whose USR has no file in it, the same on both sides (the prover's `Strong::subarray` and the trusted
header's are one; a program's `ns::Strong::subarray`, or one in an inline namespace, is not); anywhere
else in the text read, it is refused. Every text carried is paired: the class, its `defined` bodies,
what `needs` brings, the functions outside, a closed set's classes, a buffer's text, a used class and
its bodies. Uses at one place (a system macro's expansion) are paired in order, and a use bound to
nothing where it stands, or not found there, is refused. Not the USR of the
declaration alone (it names the file for a declaration with no linkage), and not the canonical type
(first tried: its spelling hides inline and anonymous namespaces; a fresh review showed both equal for
different types). Since the uses inside a declaration `needs` brings are paired too, a typedef's target,
a constant's type and the names in its value are checked by the same rule. Why by place: the text
carried is the program's text (docs/PROPOSAL_names-by-declaration.md: by declaration, not by a name for
it), and only where each use lands decides what it means; the shapes of false PROVED rows 18 and 26-31
are all a use landing elsewhere. A class whose text read carries a declaration of the program's beside
the class and the classes it uses (a `needs`, a used class's `needs`, a `defined` file) must compile
where it stands (`compiles`), with its own message; a `defined` file need not (a consumer's generated
header may be missing where the prover runs), and a use in it that binds to nothing there is refused; the
prover's trusted/ is searched after every other include there (`-idirafter`), as its claims are
compiled, so a sample's `#include "throws.h"` compiles.

**What it changed.** subject.py (`refs_in`, `bound_as_it_stands`, `compiles`, `declaration_in`;
the USR comparison of `needs` and `bound_here`'s `outer` deleted); twelve cases in test_prooc, each
seen red on 058f0d1 or on a version of this fix: two fresh reviews found a name a used class's `needs`
brought, unchecked for the class; a name binding in the text read elsewhere than its `needs` was
checked for; a canonical type's spelling hiding inline namespaces; a closed set read from a copy of
its file; a `needs` class from a file the class does not include, matched by its USR; and two uses at
one place of `assert`'s expansion, one bound elsewhere. Open: a class that carries nothing beside
itself and its used classes, or a `defined` file, may still not compile where it stands: its uses are
paired, but a missing #include can bind a use to another declaration that is visible (a program's
`ns::Strong` not seen, `::Strong` bound), which no pairing sees (Score's and Board's samples do not
compile on purpose; a `defined` file may include a header its build generates). Whether every class and
`defined` file must compile where it stands (it needs the file's compile flags in from/, already open
above) is the owner's call. A `defined` file is chosen at link time, which this check cannot see (K4).
Also changed by it: a class that includes caller.h and uses STRONG_CHECK is refused at the STRONG_CHECK's
line by the pairing (the prelude reads it as prooc_pre, caller.h as a test when the program runs), before
the reader's "STRONG_CHECK: REQUIREMENTS_v5 has none", which only a class that does not compile where it
stands reached; refused either way, the message is less plain (test_prooc's STRONG_CHECK case says so).
And gosh's red cases copied only the files a case names, so a class whose header includes another (Nonce:
crypto.h, imp/ocb.h) did not compile in the copy and was refused there, not at its fault: gosh's
tools/proofs-red.py now copies the include closure (gosh at tools/gosh.commit).

## 2026-12-16 — the comparison's gaps closed by kind: meaning reds, the outcome's word, edge values, Mix, sanitizers, volatile

**What happened.** The batch the row-by-row measurement asked for (the entry below; docs/MEASURE_comparison.md,
"The cheapest fix"), one prover change for the set. Found on the way: (1) `volatile` was read as a plain
variable (a field, a local, a parameter, or a typedef of one: `x - x` made 0), where its settled meaning
(docs/STRONG_DOMAINS.md, "Threads: as if single-threaded", 2026-11-22) is that each read is an input;
read, not seen PROVED of anything false, but any claim resting on two reads agreeing would have been.
(2) Under UBSan the comparison's own C++ handed Inbox a null pointer for 0 bytes, and Inbox's
`memcpy( kept, p, n )` is then undefined where the model says nothing is wrong: the harness's fault
here, and an open K4 of the prover's (below).

**What it changed.**
- *Meaning reds* (test_prooc.py, `meaning red ROW (true)` and `(mutant)`): a class that reaches each
  relaxed `none` (A12 A13 A14 A17 A19 A21 B8 C1 C27 C34 D8) and one that breaks its invariant (D5 D6):
  at the true meaning a statement is not proved; at the row's mutation (prover/measure/mutate.py) the
  same class is PROVED. D16 cannot be reached (a part's state is its own): its mutation is seen failing
  Station's proof. Each seen both ways.
- *compare.py*: each outcome its own word (`ended`, not `thrown`: C13, C18); after the seeded lines,
  one line per method and constructor at each edge (every bit set, only the top bit, 256), its bytes
  the edge's low byte (0xff, 0x80, 0); the comparison's bytes never a null pointer.
- *prove.sh*: the comparison's C++ under ASan and UBSan, as the claims are run small.
- *Mix* (sample/rows/mix.h): `~`, a number made bool, htole64, `while`, `break`, `continue` (the six
  rows that had no sample), and a method each for the edges no other sample's values reach (a literal's
  top bit, a sign widened and compared, `>>` of a top bit, 256 as a condition, `++` and `+=` at the
  top), proved (four loop statements by Haiku agents, one each) and compared, the edge lines meeting
  each. The edge lines alone moved no row in the other samples: there the edge is not reached by
  any argument (A26's conditions are all bools), so those mutants are equivalent there.
- *Lesson 12* is read again (Alice_Bob PROVED, its red cases refused).
- *reader.py*: `volatile` refused, by its word and by its type, in the class's text and in every body
  read where it is defined (six refusal cases, each read before). A fresh review of the batch found
  the first version looked only at the class's own text: a volatile local in a method defined outside
  the class, or in a closed set's subclass, was still read as a plain variable (`x - x` 0); now every
  body BodyReader reads, and the invariant's, is looked at where it is defined.
- *Lesson 12*: its term.h the prover's own; red/nonce is now a nonce reused, which Frames round 7 still
  lets through and the network turns into the key (course/network/check.sh).
- *prover/measure/*: the measurement's harness, committed, with the meaning reds a step of each row.

Open: `memcpy` (and the like) of 0 bytes from a null pointer is undefined in C++, and the model reads
it as nothing: a view of 0 bytes is taken to have a pointer that is not null (a K4, not yet in the
meaning table). C28 (a wipe dropped) is still not printed by the comparison: Key's claims
(`leaves_nothing`) catch it, as measured. D5's other fix (each conjunct printed) not done: D5 and D6
are pinned by their meaning reds. `volatile`'s meaning (an input per read) is not modelled: queue item 53. And B8's
`none` at text's `f[ f.size() ]` is stricter than C++, where `s[ s.size() ]` is the character 0: the
safe way round (a class doing it is not proved), and its red pins the row as it is written.

### Every false PROVED so far, one line each

From this file and docs/reviews/ (numbered as docs/PROPOSAL_meaning-table.md numbers them). Each was
PROVED by prove.sh of something false in plain C++ (32 and 33: of the network), and is refused, or no
longer proved, by what the last column says.

| # | Found | Root cause | What refuses it now |
|---|---|---|---|
| 1 | 2026-12-15, batch G14-16 review, 1 | a kept result's Lean name read in a later sibling loop | a kept name `x'N` read only in its chain (claims.after); claims_scope_cases |
| 2 | 2026-12-15, batch review, 2 | a loop's bounds written as hypotheses after it, on a name Lean bound itself: vacuous | bounds scoped to the loop's body; claims_scope_cases |
| 3 | 2026-12-15, fixes review, 1 | a fresh name (`∃ r2`; `k1` and `k` both `k11`) capturing a C++ name | names the prover makes are ones C++ cannot spell; NAME_CAPTURES, hunt_names.py |
| 4 | 2026-12-15, fixes review, 2 | an inner loop variable read under the outer's bounds | shadowing refused; hunt_names.py |
| 5 | name hygiene review, 1 | a name declared outside the claim, read by spelling | names bound by Clang's declaration; hunt_code.py |
| 6 | name hygiene review, 2 | a `static` local read as new at each call | refused (red: static_local) |
| 7 | name hygiene review, 3 | a namespace's variable read as a local | names by declaration (red: ns_global) |
| 8 | name hygiene review, 4 | another function of an outside one's spelling | refused (reds: outside_twin, outside_overload) |
| 9 | name hygiene review, 5 | a local object of a used class read by spelling (`larger`, `q::bounds`) | names by declaration (red: larger_as) |
| 10-14 | 2026-12-16 names spike | a namespace's object; a class of a used class's spelling; out-of-line parameters named the other way; `sizeof( pad )` of a parameter; an overload of Strong::wipe | names by declaration; Strong::wipe by USR; binding_guard |
| 15-17 | 2026-12-16 names round 1 | a claims file's own `r::fits`/`Percent`/`leaves_nothing`; a `defined` file's methods of another class; a gives overload by ref-qualifier | claims.py binds by `--file`; subject.py; two methods of one name refused |
| 18 | 2026-12-16 names round 2 | a `needs` line bringing another declaration than the one the class binds | `needs` must bring the declaration read (subject.py) |
| 19 | 2026-12-16 names round 2 | a constant under `only` not wrapped to its type (300 for 44) | constants as their type has them |
| 20-22 | 2026-12-16 names round 2 | the invariant's loop bounded by another object's field; a local of a method's name; a claims file's `q::HOLDS` | the loop's field this object's; such a local refused; HOLDS by USR |
| 23 | 2026-12-16 names round 2 | a specialization of the set's template, of `all`, of `leaves_nothing` | refused outside the prover's files |
| 24 | 2026-12-16 names round 3 | a constructor defined out of line in a claims file, its parameters swapped | a constructor named by its declaration; a claims file declares no member |
| 25 | 2026-12-16 names round 3 | `#define most 0xFFFFFFFFu` in a `defined` file | a program's macro in the text read refused |
| 26-28 | 2026-12-16 allow-list round 1 | `__LINE__`; a program's file marking itself a system header; a declaration after the class of a `needs` name's spelling | compiler macros refused; a system header known by its path (in_system); `needs` checked against the bodies |
| 29-31 | 2026-12-16 allow-list round 2 | `#ifdef PROOC_INSIDE` in carried text; `#define uint32_t int8_t` before the header; a system macro redefined in what `needs` brings | every carried text through `carried` |
| 32 | 2026-12-15 Frames review, 1 | `secret_number` let an end publish its user's value: every secrecy claim provable | confined to a codec (exchange.py refuses an end calling it) |
| 33 | 2026-12-15 Frames soundness review | equality of users' values reached the clear | Frames round 7: the bytes opaque, only a pub a nonce; Sound.lean |
| 34 | 2026-12-16 a consumer's `needs` of a typedef | a `needs` name whose type is another where the class stands (`ns::Strong::subarray`), a name a used class brought, or a check of nothing where the class did not compile: read, not run to PROVED; could have been (the class's real `size()`, or its 8-bit `Span`, is not the model's) | every use carried paired with the same use where it stands, and the class compiled there (subject.py `bound_as_it_stands`, `compiles`) |
| 35 | 2026-12-17 play, a blind Haiku (QUEUE item 69) | a conversion in a claim stepped through as parentheses: `static_cast<uint8_t>( value ) != 77` owed `value ≠ 77#32` | each conversion read to its type's width (Conv) or refused; run small tries seeded middle values; claims_conversion_cases, claims_shake_cases |
| 36 | 2026-12-17 QUEUE item 78, and its fresh review | a proof's elaboration ran IO as the user: a `#eval` rewrote the cached audit, and a proof by `sorry` printed PROVED (on main `3554678`, shown; the review reached the same through the systemd bus from the batch's first seal) | the allow-list before Lean (allowlist.py); Lean, the audit and leanchecker sealed (`capped.sh --writes`); allowlist_cases, capped_lean, the Gauge cases marked QUEUE 78 |
| 37 | 2026-12-17 a consumer's run small held past an hour (QUEUE item 82) | QUEUE item 69 put seeded sampling (up to 1,024 middle values a loop; 32 one loop in; none two in) inside the proving step, where it is a test standing where a proof stands (the owner: "the small values thing is another kind of fuzzing; certainly not a proof, which retires a fear without reducing the risk"; "fuzzing is tests. proofs are proofs"), and its counts multiplied in nested loops: a consumer's claim with three nested whole-number loops inside a loop over runs went from 16 × 16 × 16 = 4,096 rounds a run to 1,040 × 48 × 16 = 798,720 (×195); measured on make, its run small 55 s at the ends alone (71,391,462 HOLDS), more than 63 min unfinished at `575ccf5`; a budget of 2^20 HOLDS a claim, built and discarded, held it to 61 s (76,564,640 HOLDS; also: each loop drew and sorted its 1,024 values every time it began, the larger part of that cost) | run small back to its ends alone (`model/forall.h` as before item 69: no PROOC_MIDDLE, PROOC_SEED, draw()): 55 s again; a false claim reaching only a middle value is refused by its proof failing, not by sampling; the sampling, as a test that can only report, is QUEUE item 83 (not built) |
| 38 | 2026-12-17 QUEUE item 71, answering the owner's "proven correct?" of the pointer step | a loop's sequence of bytes taken by its type's spelling: `Foo<std::vector<unsigned char>>`, made from each sequence with its own `[]`, owed as every `Prooc.Bytes`; PROVED, false at 200 zeros (`b[0]` 1, the first byte 0) | `claims_reader.byte_vector` (the standard library's vector by its declaration); a window's pointer step only to the same pointee (`same_pointee`); claims_window_cases |
| 39 | 2026-12-18 Fable review of 0b18006, 1 | a sequence a call writes inside an inner loop owed, each round and after the loop, as it was before the loop (`claims.py` `chain`, `self.now`): "a zeroed byte ticked is never 20" | QUEUE item 89, 2026-12-18: any sequence of its size at each round and after the loop (`claims.py` `any_seqs`); red cases `fable 1` |
| 40 | 2026-12-18 Fable review, 2 | a read that may fail, or a call that may throw, on the unread side of `&&`/`\|\|` owed as `∃ v, … ∧ …`, true under `!` (`claims.py` `cond`): `!( i == 100 && b[i] != b[i] )` over every sequence | QUEUE item 90, 2026-12-18: under `!` and in `?:`'s condition every read and throwing call owed with the rest (`claims.py` `cond`'s `guard`); red cases `fable 2` |
| 41 | 2026-12-18 Fable review, 3 | a preprocessor line after a comment on its line not seen (`subject.no_directives`, the claims grammar: `#` first among Clang's tokens), so Clang reads one branch of `__glibc_clang_prereq` and g++ compiles the other, in a class and in a claims file | QUEUE item 91, 2026-12-18: a `#` with nothing but comments before it on its line is a directive (`clang_edge.directive_marks`); `fable_reads` |
| 42 | 2026-12-18 Fable review, 4 | `outside … gives` gives no answer in [2^63, 2^64): `Prooc.pick` takes it by `toInt` (the trusted part; `model.py`), so an 8-byte array indexed by the answer's top bits proved safe | not yet: QUEUE item 92, the owner's call |
| 43 | 2026-12-18 Fable review, 5 | `memset` of a `bool` array with 2 modelled as the byte 2 (the class reader and the model), where C++ is undefined: `first() <= 1` proved, g++ -O0 gives 2 | QUEUE item 93, 2026-12-18: a bool array's memset only of 0 or 1, and no place of bytes (`reader.byte_place`); `fable_reads` |
| 44 | 2026-12-18 Fable review of 2c30391, 1 | an exchange end's `receive`/`act` with `pre( ... )`: the model is `none` where it is broken and `Network.Reach` drops that step, though the network and the end's user are callers no proof covers (`exchange.py` `one_call`; `Network.lean`): a sealer's count coming round, "no nonce twice" proved | QUEUE item 97, 2026-12-18: an end's or codec's method that says `pre` refused (`exchange.one_call`); red cases `fable2 1 (x3)`, `(x4)`, a planted framed end |
| 45 | 2026-12-18 Fable review of 2c30391, 2 | a member of a class template explicitly specialized for one instance, in its file, read as the template's (`claims_reader.no_specializations` tests the member's template, which is the member) | QUEUE item 98, 2026-12-18: a specialization of the set's template or of any class around its member, wherever the file or a claims file sees it, refused (`claims_reader.no_specializations`, `subject.no_specialization_of`); `fable2_reads` laws-7, p98 |
| 46 | 2026-12-18 Fable review of 2c30391, 3 | the class read as libclang preprocesses it (its own macros, no build flags), compiled by g++: `#ifdef __clang__` around a typedef, `__GNUC__` as a constant, proved of Clang's text (`reader.py`, `subject.py`, `reading.py` against `prove.sh`'s `$CXX`) | QUEUE item 99, 2026-12-18: a compiler's own macro named, or a conditional on a name no file read defines (the contracts' shim excepted), refused in every file of the program read (`clang_edge.compiler_chosen`); a `$CXX` of another target than Clang's refused (`clang_edge.target_differs`, finding 7); a header not found stated trusted (finding 8, README); `fable2_reads` cxx-1, cxx-2, cxx-4, p99, `-m32` |
| 47 | 2026-12-18 Fable review of 2c30391, 4 | a used class's stale model or laws: `prove.sh`'s `uses` asks only that `build/UProof.olean` exists, so U changed and not named before its user in the run is used as last proved, cache on or off (`prove.sh`; `replay.py` keys U by its generated Lean) | QUEUE item 100, 2026-12-18: a used class must be proved in the same run, before its user (`prove.sh`; judge.sh one run); `stale_used` r1 and a planted case, cache on and off |
| 48 | 2026-12-18 Fable review of 2c30391, 5 | in a `CLAIM_OF_EVERY`, `==` of two T read as Lean's `=`, false of a floating T at NaN (`claims_reader.py` `ProofReader.cond`, generic branch) | QUEUE item 101, 2026-12-18: `<`, `>`, `==`, `!=` of two T refused in a claim of every instance; `fable2_reads` laws-4, p101 |
| 49 | 2026-12-18 fresh review of QUEUE 97 to 102, F1 | an exchange end of the plain form with a public `rewind()` setting its count back: "no nonce twice" PROVED, and act, rewind, act seals nonce 0 twice (the model has only the steps; the end's user may call anything public, or copy the end) | QUEUE item 103, 2026-12-18 (the owner's call, decided by the principal on the worker's options): `exchange.py` refuses an end, of any form, with a public method that is not const and not a step that changes it (`model.changed_in`): `rewind()` (red/r-f1) and, planted, a receiver's `forget()` that takes a term again (red/p103-f1), each PROVED on 1969225 and false as g++ builds it; `write_head` passes. A copy or move of an end is refused by the lint (`EXCHANGE_ENDS`, `rules/one_end.py`), not the class: the claims and their run small copy ends, so `= delete` would break every exchange's claims; a claims language that never copies (B1) was considered and not taken (a vocabulary change, the owner's); goshlib is asked to own its ends in `Link` (CONTRACT-CHANGES) |
| 50 | 2026-12-18 fresh review of QUEUE 97 to 102, F2 | a specialization of `bounded_of`'s `number` in a header the class's file does not include, declared before the user's in the program: Tank PROVED, an index 270 of 101 at run time | QUEUE item 103, 2026-12-18 (the owner: "injecting code into the domain --- that must be unsafe"): listed as unsafe, not trusted (docs/STRONG_DOMAINS.md, "Unsafe"; README); no refusal beyond QUEUE 98's, and none can see a header the class's file does not include |
| 51 | 2026-12-18 fresh review of QUEUE 97 to 102, F5 | `Latch` built with `-DNDEBUG`: its `assert` gone, `see(1000)` writes past 16 bytes, though PROVED safe (`<assert.h>`'s `#ifdef NDEBUG` is a system header's, which `compiler_chosen` does not read) | QUEUE item 103, 2026-12-18 (the owner: "5. ok."): `assert` refused in a proved class and its claims, by its word in every file read (`clang_edge.compiler_chosen`) and by the library's failure call in a body (`reader.no_assert`); red/r-f5 (this Latch) and, planted, red/p103-f5 (a class of model/), each PROVED on 1969225; the samples Latch, Seats and Ration now `abort()` where they asserted. The build is assumed not antagonistic (the owner: "it can always be made unsafe"), stated in the README and STRONG_DOMAINS.md |
| 52 | 2026-12-18 fresh review of QUEUE 97 to 102, F3 | an `#include` whose name is made of `__GNUC__` (v4.h to libclang, v14.h to g++ 14): Ring PROVED, an index out of bounds at run time | QUEUE item 99, 2026-12-18: an #include's operand checked as code (`compiler_chosen`); red case `review F3` |
| 53 | 2026-12-18 fresh review of QUEUE 97 to 102, F4 | `#ifndef W / #define W 1 / #endif` then `#if W`: W counted as defined by a file, though `-DW=0` overrides it | QUEUE item 99, 2026-12-18: a name a file defines only under a conditional on itself (an include guard aside) refused where tested; red case `review F4` and a planted `#if !defined` |
| 54 | 2026-12-18 fresh review of QUEUE 97 to 102, F6 | a method declared `(pre)` and called as `pre( v )`: erased by the prover's own `-Dpre(x)=` in every reading, called by a build without the flag | QUEUE item 99, 2026-12-18: a declaration named `pre` or `post` in a file read refused (`clang_edge.no_declared`); red case `review F6` and a planted field `post` |
| 55 | 2026-12-18 fresh review of QUEUE 97 to 102, F7 | `uses Pct` where `from/Pct` says `class Safe`: the user proved against Safe's model, C++ binding `Pct` | QUEUE item 100, 2026-12-18: a used class's `from/` file names the class U itself (`prove.sh`); red case `review F7` |
| 56 | 2026-12-18 fresh review of QUEUE 97 to 102, F8 | `>=` of two T in a claim of every instance read as Lean's `≥`, `<=` turned round, not a T's own `>=`; and a T's copy may throw (stated) | QUEUE item 101, 2026-12-18: `>=` refused too; a T's copy and `<=` pure, stated as trusted (README); red case `review F8` |
| 57 | 2026-12-18 fresh review of QUEUE 103 (524314d), A | a protected `rewind()` passed the class rule, which looked at public methods alone; a class derived from the sender calls it: PROVED, nonce 0 sealed twice under g++ | QUEUE item 103: protected methods held to the rule (`Method.protected`), red/rv103-a; a class derived from an end refused by the lint too |
| 58 | 2026-12-18 fresh review of QUEUE 103, a second constructor | a receiver made by `Receiver( at )` keeping `pub( 99 )`: read and accepted, a state no run starts from (PROVED not shown: its proof lacked the constructor) | QUEUE item 103: an end with a constructor that takes something refused (`exchange.py`), red/rv103-ctor. Two ends of one name each made fresh, sealing from one first nonce: stated as trusted (one pair of ends to a key, one session), the owner's call whether the lint should refuse it. The owner, 2026-12-18: "agree." to keeping it stated trust, with no lint rule |
| 59 | 2026-12-18 fresh review of QUEUE 103, construct 3 | the lint's `one end` matched only the end's own constructor and `operator=`: an aggregate `Box b{ s }`, a class holding an end copied or assigned, a structured binding, a derived class, a lambda's capture by value, a function template of the program's, a program file named `*.claims.cpp`, `std::swap`, `std::optional<E>`: each linted ok, nonce 0 sealed twice under g++ | QUEUE item 103: `rules/one_end.py` holds what holds an end (a field, an element, a base) to each of those; claims exempt only under `CLAIMS`; each case in `test_prooc.py` (`one_end_cases`) |
| 60 | 2026-12-18 the principal's review of 6dcde06 (after the fresh review) | the class rule, relaxed in 6dcde06 to let a method change the end by calling its steps (a plain end's `take`), accepted one handing `receive` a term made of the end's own field (`kept`): the model (`Network.Reach`) has `receive` only of a term the network knows, so such a run is no run it has (harm not shown in Lean) | QUEUE item 103: a method kept by calling steps reads no field and calls nothing but steps and kept methods (`exchange.py`, `others_keep`); red/rv103-take refused, rv103-act2 (act twice, harmless by `Reach.a_acts`) accepted |
| 61 | 2026-12-18 Fable review of 2cf947c, 1 | an exchange's claims: `Receiver& q = r;` read as a copy (`exchange_claims.py`: `type_of` strips `&`, the DECL_STMT branch writes `let q := r`; the reader never calls `no_drop`), so `q.receive( 1000, m )` leaves `r` unchanged in the model: "a receiver never replies to 1000" PROVED, g++ 1000 | held since 1906701: QUEUE item 105, its review case refused (`fable3`) |
| 62 | 2026-12-18 Fable review of 2cf947c, 2 | an exchange's claims: `static Sender s;` in a loop read as a new sender each round (`exchange_claims.py`, DECL_STMT: no storage-class check, which the class-claims reader has): "a new sender never seals under nonce 20" PROVED, g++ the 21st round | held since 1906701: QUEUE item 105, its review case refused (`fable3`) |
| 63 | 2026-12-18 Fable review of 2cf947c, 3 | an end read under `only` (`from/Sender: only ... act receive take send write_head`): `reader.py` passes over a public method not named, so `exchange.py`'s `others_keep` never sees `rewind()`; no nonce twice PROVED, act, rewind, act seals nonce 0 twice | held since 1906701: QUEUE item 106, its review case refused (`fable3`) |
| 64 | 2026-12-18 Fable review of 2cf947c, 4 | the network's model hands an end's `act` only a secret atom (`Network.given`, `Network.lean:59`, `Reach.a_acts`/`b_acts`; `model/runs.h:281`), the C++ any term: an end that does not move its count for a public term, no nonce twice PROVED, its user's `act( pub( 7 ) )`, `act( pub( 8 ) )` sealed under nonce 0 both | held since 1906701: QUEUE item 107, its review case refused (`fable3`) |
| 65 | 2026-12-18 Fable review of 2cf947c, 5 | a proof's own `import` of another class's module accepted when its olean exists (`allowlist.py` `exists`; `prove.sh` holds only `uses` to this run), so a lemma kept in Helper's proof of Slot's old model proves Slot's new one: Slot PROVED with the cache off (also when both are named, Helper first), index 1592726068 of 4 under UBSan | held since 1906701: QUEUE item 108, its review case refused (`fable3`) |
| 66 | 2026-12-18 Fable review of 2cf947c, 6 | the lint's `one end` (`rules/one_end.py`) misses a lambda's init capture `[c = s]`, a copy of the program's own class template holding an end (`Box<Sender> b = a`: libclang's implicit instantiation has no children), and a member of a class template copying one (`Cloner<Sender>::clone`): lint ok, PROVED, nonce 0 sealed twice by each | held since 1906701: QUEUE item 106, its review case refused (`fable3`) |
| 67 | 2026-12-18 Fable review of 2cf947c, 7 | `others_keep` holds only methods that are not const: a public const `stamp( n, t )` sealing with the end's cipher under any nonce passes, and the model's runs are of the steps alone; no nonce twice and only what was given is kept PROVED, both false when the end's user calls `stamp` | held since 1906701: QUEUE item 106, its review case refused (`fable3`) |
| 68 | 2026-12-18 Fable review of 2cf947c, 8 | a method giving back a written window (`subarray<unsigned char*>`) of a field the invariant speaks of, modelled as leaving the object as it was; the lint's window rules know a window only as a `subarray.h` under STRONG, so the prover's `trusted/subarray.h` included from outside is held by neither: Slot PROVED, lint ok, index 200 of 4 under UBSan | held since 1906701: QUEUE item 109, its review case refused (`fable3`) |
| 69 | 2026-12-18 Fable review of 2cf947c, 9 | a call "of literals alone" before an end taken whole as committing no memory error (`reader.py` `BodyReader.stmt`, `literals_only`): `fwrite( "x", 1, 4000, stderr ); exit( 1 );`, Trip PROVED, ASan a global-buffer-overflow READ of 4000 | held since 1906701: QUEUE item 110, its review case refused (`fable3`) |
| 70 | 2026-12-18 Fable review of 2cf947c, 10 | a copy constructor written out passed over as `= default` when any of its tokens is `default` or `delete` (`reader.py`, the `ctor_copy` branch, about line 4109): a `switch` with `default:` in its body, the copy giving 1037; Percent PROVED (not compared, `compared no`), Dial indexes 1037 of 101 under UBSan | held since 1906701: QUEUE item 111, its review case refused (`fable3`) |
| 71 | 2026-12-18 Fable review of 2cf947c, 11 | `#ifdef pre` accepted (`clang_edge.compiler_chosen` with `subject.COMMAND_LINE`: the names the prover itself defines by `-D` are allowed in a conditional), so every reading and the comparison take one branch and a build with no flag the other: Slot PROVED, ASan a stack-buffer-overflow in `Slot::put` | held since 1906701: QUEUE item 112, its review case refused (`fable3`) |
| 72 | 2026-12-18 Fable review of 2cf947c, 12 | a header named by `includes FILE` held to `accepted.program_file` only, not `compiler_chosen` (`prooc.py`, the loop over `tu.get_includes()`), and read after the prover's prelude: `#ifdef PROOC_INSIDE` choosing `place_t`, Box PROVED, ASan a stack-buffer-overflow in `Box::put` | held since 1906701: QUEUE item 112, its review case refused (`fable3`) |
| 73 | 2026-12-18 Fable review of 2cf947c, 13 | the file of `outside NAME file FILE` held to no list (`subject.needed_text` carries the declaration's text): `#ifdef __clang__` choosing the count's type of `take_in`, Gather PROVED (the count read as 8 bits, 32), ASan a WRITE of 288 into 32 bytes | held since 1906701: QUEUE item 112, its review case refused (`fable3`) |
| 74 | 2026-12-19 Fable review of ba540b1, 1 | under `only`, a `buffer`'s length read from the last constructor defined (`reader.py`, `ctor = c.get_definition()`), and the more-than-one-constructor refusal looking at `k.ctors`, empty under `only`: Holder with a 4-byte and a 64-byte constructor PROVED (`only hold`), ASan a heap-buffer-overflow WRITE of 10 into 4 bytes | open: QUEUE item 119 |
| 75 | 2026-12-19 Fable review of ba540b1, 2 | a name that is a system macro in the text read (the prelude's `<cstdint>`) and the program's own constant where the class stands: `subject.no_program_macros` looks at macro uses where it stands, `bound_as_it_stands` pairs the references of the text read, and a macro's literal is no reference; with `#undef UINT8_MAX` (accepted: no conditional tests it) or with no system header in the file; Cap PROVED (`i <= 255` read, `i <= 1000` built), UBSan index 600 out of bounds of 256 | held since `522ec00` (`round4-reader`'s 4523d87): QUEUE item 120, its review cases 02 and 02-variant refused (`fable4`) |
| 76 | 2026-12-19 Fable review of ba540b1, 3 | an array field handed to an own method as a view is a copy in the model (`Prooc.Bytes.ofArray`; `reader.py` `sub_view`, `own_call`) and the live field in C++: the callee writes the field and reads through the view (T PROVED, UBSan index 200 out of bounds of 4), or `memcpy`s the view into the field (ASan memcpy-param-overlap) | held since `522ec00` (`round4-reader`'s 4523d87): QUEUE item 121, its review cases 03 and 03/overlap refused (`fable4`) |
| 77 | 2026-12-19 Fable review of ba540b1, 4 | under `only`, a `closed` field is a variant of its set in the model, never null, though the constructor that would establish it is not read: Reader (`only take`) PROVED from any state, its constructor leaving the `shared_ptr` empty, UBSan a member access within a null pointer and ASan's SEGV | open: QUEUE item 122 |
| 78 | 2026-12-19 Fable review of ba540b1, 5 | C++'s own move constructor of a class with a `closed` field (a `std::shared_ptr`), neither written nor deleted, leaves the object moved from with a null pointer, a state no constructor or method of the model makes; `lint.py` says ok of the use after the move: Reader PROVED (6 statements, invariant), UBSan a member access within a null pointer | open: QUEUE item 123 |
| 79 | 2026-12-19 Fable review of ba540b1, 6 | a protected method is read as a private one, nothing owed of it (`owed.py` walks `k.public`), and a class is not asked to be `final`: a derived class calls `poke( 600, 1 )`, Slot PROVED, UBSan index 600 out of bounds of 4; `lint.py` says ok (row 57 held this for an exchange's ends only) | open: QUEUE item 124 |
| 80 | 2026-12-19 Fable review of ba540b1, 7 | an exchange's claims: the init-statement of a C++20 range-for (`for ( r.receive( 1000, m ); uint64_t from : all<uint64_t>() )`) has no cursor in libclang, so no reader reads it and `claims_reader.held` never walks it: the claim PROVED of a receiver handed nothing, false at `from = 1000` under g++ (a class's claims are kept from it only by their compile's `-std=c++17 -Werror`) | held since `522ec00` (`round4-reader`'s 90c4b72): QUEUE item 125, its review case 07 refused (`fable4`) |
| 81 | 2026-12-19 Fable review of ba540b1, 8 | an object made in a claim by a constructor that may throw is owed `C.new args = some x` without `gave` (`claims.py`, `Owed.chain`), true where the model says `.thrown`: Lot's claim PROVED of every round, and at `n = 1000` the claim's body ends by `std::length_error` before its HOLDS | held since `522ec00` (`round4-reader`'s 4523d87): QUEUE item 126, its review case 08 not proved (`fable4`) |
| 82 | 2026-12-19 Fable review of ba540b1, 9 | `if ( init; cond ) then` (C++17) has three children in libclang, as `if ( cond ) then else` has, and `reader.py` (`BodyReader.stmt`, `IF_STMT`) reads them by position: `if ( past( i ); keyed( key ) ) { a[i] = 1; }` read as `if past(i) then keyed(key) else a[i] := 1`, Slot PROVED, UBSan index 600 out of bounds of 4 | held since `522ec00` (`round4-reader`'s 90c4b72): QUEUE item 127, its review case 09 refused (`fable4`) |
| 83 | 2026-12-19 Fable review of ba540b1, 10 | a class whose file Clang rejects where it stands is read with no pairing at all (`subject.py`, `subject_text`; recorded as open, 2026-12-16, for a missing #include): with one line outside the class that is an error to Clang and a warning to g++ (a narrowing in braces), the namespace's own `typedef uint32_t uint8_t;` is not carried; Cap PROVED (`i` read as 8 bits, 32 built), UBSan index 600 out of bounds of 256 | held since `522ec00` (`round4-reader`'s 4523d87): QUEUE item 128, its review case 10 refused (`fable4`) |
| 84 | 2026-12-19 Fable review of ba540b1, 11 | a cache hit counts as proved earlier in the run (`prove.sh`, `cached`, `$before`) and skips `allowlist.py --of`, its key taken over another class's `gen/` text as the earlier run left it: Helper, first in the run, a hit; Slot's new proof imports the stale `HelperProof` olean, proved of the old Slot; Slot PROVED, UBSan index 1592726068 out of bounds of 4 (row 65's rule passed round by the cache) | held since `522ec00` (`cache-mistakes`): QUEUE item 129: no key over a module of a class not yet proved in this run (`replay.py --made`); its review case refused (`cache_mistakes`) |
| 85 | 2026-12-19 Fable review of ba540b1, 12 | a class's own proof may import the class's own later-built modules (`allowlist.py`, `MODULE_OF`: `CClaimsProof` and the rest), whose olean in `build/` is the earlier run's until the claims step makes it again: Slot's proof uses a lemma only the old `SlotClaimsProof` has, Slot PROVED with the cache off, UBSan index 1592726068 out of bounds of 4 | held since `522ec00` (`cache-mistakes`): QUEUE item 130: `build/` keeps no compiled module of a class made again (`prove.sh`, `forget`); its review case not proved (`cache_mistakes`) |
| 86 | 2026-12-19 Fable review of ba540b1, 13 | a wire end's `send` is run in the model with one window, `blank`, exactly N zero bytes (`exchange.py`, `wire`), and takes any window in C++: `if ( out.size() != 8 ) { return given; }` is a branch no run has; the sample exchange so changed PROVED, `secrets_are_kept` among its claims, and g++ gives back the user's secret unsealed for a window of 16 | open: QUEUE item 131 |
| 87 | 2026-12-19 Fable review of ba540b1, 14 | the model hands an end's `receive` only a term the network knows (`Network.lean`, `Reach.to_a`, `Reach.to_b`), and the C++ `receive` is public: a claim that what a Keeper last kept is known to the network PROVED, false under g++ once its user calls `receive( secret( 41 ) )` (row 64 was the `act` half; the README says it of the model, not among what is trusted) | open: QUEUE item 132 |
| 88 | 2026-12-19 Fable review of ba540b1, 15 | the lint's `one end` (`rules/one_end.py`, `of_template`, `see`) does not see a copy of an end made in a constructor template, a member function template of a class that is no template, or an `operator()` template of the program's own: `lint: ok`, and under g++ each copy seals nonce 0 again, the proved `no_nonce_twice` false (a lint pass, not a PROVED line; row 66's family) | open: QUEUE item 133 |
| 89 | 2026-12-19 the cache worker, the review's plausible 11 run to a witness (on `fce47cf`, the cache off) | a compiled module of a class's left in `build/` when the class no longer has it: Cap's claims file removed and Cap changed (`clip` lets 1000000 through), `build/CapClaimsProof.olean` of the run before still there; the proof of Box, which uses Cap, imports it (`allowlist.py --of` allows a module of a class proved before it) and takes its `never_over_100`: Box PROVED, the invariant among them, and under g++ `invariant()` is false after `put( 1000000 )`. The `Laws` variant through a later class is refused by the audit (a proof that imports both `CapLaws` and `CapModel`) | held since `522ec00` (`cache-mistakes`): QUEUE item 130, the same rule (`forget`); planted red case (`cache_mistakes`) |
| 90 | 2026-12-19 branch `end-as-part` (an end as a part, `sample/porter/`) | a class whose ABI takes a `Strong::Term` cannot say `laws`: `laws.py` writes `gen/FramedSenderLaws.lean` over `Network.Term` with no `import Network`, 16 "Unknown identifier `Network.Term`", and `prove.sh` says "FAIL: FramedSender: gen/FramedSenderLaws.lean does not compile" (run in a copy, `laws` added to `from/FramedSender` and `from/FramedReceiver`); nothing wrong is proved, but the stop is not a refusal that says why, and Porter sees its two ends through their models | the law file imports `Network` where it names it (`laws.py`; red case "an end whose ABI takes a term says laws"); Porter through its ends' laws is still open, blocked on a claim over every term: QUEUE item 137 |
| 91 | 2026-12-19 branch `end-as-part`, its narrow check | `tools/check.sh --narrow` printed "narrow: every class of the prover's own read, and gen/ as committed (0 s)" with `build/narrow-read.log` empty: its `sed` for the classes matches a line of `judge.sh` beginning `sh prove.sh`, which `f339cb8` indented and made `sh prove.sh $CLASSES`, so no class is read (run on make at `a111062`; the same text is on main at `c2b68e4`). No wrong PROVED: the step is a guard that cannot say no (SE1/U7), at each merge's narrow check and in CI | `990a231`: the list is read from `judge.sh`'s `CLASSES`, and an empty list fails the check; QUEUE item 138 to review |
| 96 | 2026-12-19 Fable review of ba540b1, plausible 1, run to a witness | the library's `memcpy` of a number of bytes that may be 0, from a view whose pointer may be null, is undefined in C++ and "nothing wrong" in the model (`Prooc.copyIn`): `sample/made/inbox.h` PROVED, and `keep( nullptr, Length( 0 ) )` under g++ 14.2 `-fsanitize=undefined`: "null pointer passed as argument 2, which is declared to never be null" (the open K4 of 2026-12-16) | held on branch `copy-masked`: QUEUE item 141, the raw call refused where it is read and `Strong::copy` (`trusted/copy.h`) in its place (`ONLY=copy`) |
| 97 | 2026-12-19 the gate of `end-as-part` at `9820e00`, cached (`tools/gate.sh cached`, a cpx51) | `red-keep` and `red-q103` each printed "others_keep_cases: its process ended, wait status 9, before it said how the case went": the kernel killed the two test processes at 13.9 and 15.0 GB (`dmesg`, 17:29 and 17:30 UTC), three more were at 6 GB and growing, and the gate was stopped at 58 minutes. Run alone, `ONLY=keep` with the cache on, side by side on main `8ab0f33` and on the branch: each wrote 2.9 GB under `build/tmp` (the case's `strace` log) and its test process passed 10 GB at about 2,455 s, 13.4 and 13.7 GB when killed by hand. The same group with `PROOF_CACHE=off` passes in 480 s. No wrong verdict: a case that is killed is not said to pass; but a red group does not stop at it, and a cached gate cannot finish on 32 GB | open: QUEUE item 142; the gate was run again `uncached` |
| 98 | 2026-12-19, on make, main at `3d10c78`; written up 2026-12-29 | A Lean killed at its cap was reported as a failed proof. Fuse's red case ("the C++ ends the process a blow later"), with the Lean of `proofs/FuseProof.lean` under a 24 MB cap: the shell said "Killed", `prove.sh` said "FAIL: Fuse: a proof does not hold (proofs/FuseProof.lean)", exit 1, which is the exit code and the text the case waits for; run through `red_case` with a `capped.sh` that ends by KILL on that file, the case printed ok. So each red case that waits for a Lean's failure passed when its Lean was killed, and with the cache on that pass would have been kept. A consumer's red cases the same (gosh, four of five with a Lean made to take 3 GB; fixed there in gosh `daa80f7`). No wrong PROVED: a kill never passes a proof | QUEUE item 143 to review: `prove.sh` says KILLED, no verdict, and ends with the kill's status; `red_case` fails a run that ended so; `test_prooc.py`, `killed_no_verdict` |
| 99 | 2026-12-29, on make, branch `guards-say-wrong` | What the two caches reach, measured. (1) A test's key: `ONLY=red CASE=blow` with the cache on, two red cases of Fuse; each key holds 513 files read, 23 of them scripts of `prover/` by their text (`reader.py`, `prove.sh`, `prooc.py`, `model.py`, `owed.py`, `replay.py`, `lean.sh`, `capped.sh`, `testkeys.py`, ...), and 527 directories listed. So any change to one of those scripts, a comment too, or a file added to `prover/`, misses the key of every case that runs `prove.sh`. (2) A proof's key: the judge cold, 930 s, 85 PROVED lines, none from the cache; then one comment line added to `reader.py`: 592 s, 68 of 68 classes PROVED "as when it was last proved here", `gen/` as committed. What was left of the 592 s: the classes read again (296 CPU-seconds, no Lean) and the compiled audit held to the interpreted one on 99 proofs, 99 runs of Lean that no key covers. (3) Read, not run: a test case proves in a copy of `prover/` made without `build/`, where replay's keys are kept, so no case's `prove.sh` has a key to hit | `CONTRIBUTING.md`, *Check it*, says what each cache reaches; QUEUE item 145 (a design note, nothing built); QUEUE 142's keyed run on a server not paid for |
| 100 | 2026-12-29, branch `lean-store` as first written, on `3d10c78` (the server's copy: before `guards-say-wrong` and before `d7f9cd7`), a cpx31 (4 cores, 8 GB; the account's cores were taken by another server), `TEST_JOBS=4`, no `strace` there, so no case traced | The store measured (QUEUE 145). On make, two copies of `prover/` at two paths: every key of `replay.py` differed between them, by one thing, the library's files named by the prover's own path; named `lib/M.lean`, the keys are the same. Gauge proved alone: 43 s, then 17 s in a second copy with all 13 runs kept; of a plain 38 s, Lean was 24 s, `claims.py` 5.4 s, the reader 2.4 s, the compiler 1.9 s. On the server, each group three times: the store empty (A), again after one comment line added to `reader.py` (B), and with no store (C). `fable4`: 90, 46, 66 s; 33 runs of Lean, the audit and leanchecker made, then 0. `fable3`: 241, 239, 248 s; 34 made (and 80 kept, one case's from another's), then 0: its time is `one_walk`, one case with no Lean, 239 s. The lines said (each check's and each case's, less the seconds): the same in A, B and C, 57 and 97 lines. `red` (406 cases): A 1,962 s, 1,192 runs made and 1,261 kept within the run; B 1,738 s, 0 made, 2,453 kept; 811 lines the same; the store 1,116 entries, 141 MB. Both times are spoiled: four Lean tries of `draft.py` on Station outlived their case from minute 16 of A to minute 11 of B (two cores and 6 GB; ended by pid; the leak `guards-say-wrong` repairs was not in the server's copy). So, clean, 68 of red's cases (`CASE="Sender_Receiver Tags Station Gauge Key"`), a leaked try ended at 90 s: store on, all kept, 368 s; no store, 550 s; 135 lines the same. Running threads, sampled each second, no store then store: Lean, the audit and leanchecker 2,053 then 622 thread-seconds (what is left is `draft.py`'s tries), the reader 537 and 582, `claims.py` 295 and 312, the compiler 133 and 148, `replay.py` 15 and 52. By class, the sum of case seconds, store over none: Tags 0.43, the exchange of Head's ends 0.66, Gauge 0.69, Station 0.79, Key 0.93. No wrong verdict seen. Not measured: `red` with no store, whole (the server's two hours); a 16-core machine; a traced run | QUEUE 145 to review; QUEUE 147, the next cost (the reading); `replay.py`'s two starts of Python a check made one after this was measured (`d7f9cd7`); the tests' keys only with `TEST_KEYS=on`; `CONTRIBUTING.md`, *Check it*, and `prover/README.md`, *The store* |

None was found by this batch: the measurement's worst cases are mutants, meanings not on main.

## 2026-12-16 — the whole-sample comparison, measured row by row: it catches 31 of 126

**What happened.** QUEUE item 64 (the owner: "how much does the comparison actually catch?"). Each
row of the meaning table (`docs/PROPOSAL_meaning-table.md`) had its Lean changed once, wrong in the
way most plausible as a translation bug, and every class of `judge.sh` was read again; each class
whose Lean changed had its proofs checked and its comparison run against the C++. The table, each
mutation and each class: `docs/MEASURE_comparison.md`.

Of 126 rows: **31 caught**; **52 missed** (26 whose Lean changed in some class while every comparison
agreed, and 26, E and F, that the comparison never runs: `gen/*Diff.lean` imports the model only);
**17** where no class's Lean changed; **2** whose mutant Lean does not type-check (A32, B1); **24** not
measured (no Lean of their own, binding, binders, pinned already, or measured under another row).

**No sample, 6:** A7 (a number to `bool`), A22 (`~`), A29 (`htole64`), C9 (`while`), C11 (`break`),
C12 (`continue`). C9 replaces the proposal's C15: no proved class has a `while` (the proposal named
Checksum and Zeros, whose loops are `for`s); `exit` (C15) has Fuse, and was caught.

**The worst cases**, PROVED of the mutated meaning with the comparison silent: a signed number
zero-extended (A5: Frame, Gather, Twice); signed `<` compared unsigned (A23s: Frame, frame_begins);
a condition tested on its low byte (A26: seven classes); `>>` made arithmetic (A20: Fields, Sender,
Receiver); a throw read as the process ending (C13, C18: six classes); the invariant weakened to True
(D5: eleven classes); and every `none` relaxed (bounds off by one, division by 0, signed overflow, a
`pre` not tested: thirteen classes across eleven rows). Some of these are equivalent on every state
the class reaches; the row is unpinned either way.

Three kinds are out of the comparison's reach on any proved class, by construction: a relaxed
`none` (the proof shows the case is never reached, so no run reaches it), a weakened invariant (it
prints `inv=1` either way), and `.ended` for `.thrown` (the printer says `thrown` for both). Only a
meaning red, a class that does reach the case and whose proof must be seen to fail, can pin them.

**What it changed.** Nothing yet: the measurement and a cheapest fix per missed row (a sample, a
script line, an edge value, a meaning red, or a change to what the comparison prints) are proposed
in `docs/MEASURE_comparison.md`, for the owner. The harness (mutations as text replacements, run in
scratch copies) was not committed.

## 2026-12-16 — OPEN (noted, not fixed): two gaps a strong-coffee play found

**What happened.** A play on strong-coffee (branch `play-handoff`, 5327ebb, docs/play/2026-12-16-handoff.md
there) found two things the prover does not read, neither proving anything false: (1) `field = number(
first( x ) )` is refused as "unexposed expr", while the same through a local variable is read; (2) a
`bool` method used in a claim gives Lean that does not compile (a BitVec 8 compared with a Bool), where
the same method giving a uint64_t works.

**What it changed.** Nothing yet: noted by the principal's word (2026-12-16), for a later batch.

Also open, found running lesson 12 (`tools/check.sh --narrow Alice_Bob`): since the prover knows its
headers by their bytes (round 2 of the names reviews), course/network's `strong/term.h`, a copy from
before Frames round 7, is not the prover's, and `Strong::key()` in Alice_Bob.claims.cpp is refused ("a
call this does not read"). Made the exact copy, Alice_Bob is PROVED, but red/nonce no longer shows its
fault (round 7's `seal` takes only a public nonce, so Alice's secret nonce seals nothing). The lesson is
the owner's to change; the copy is left as it was.

## 2026-12-16 — a `defined` file read as it stands, and a claims file's grammar

**What happened.** Round 1's rule for a `defined` file ("it declares nothing but the class's methods")
refused gosh's core `src/crypto/imp/crypto.cc` (Session's and Nonce's `defined`), which main proves: a
list of what may not be in a program's file had guessed too wide. And the claims side had been closed
one construct at a time, three rounds running (docs/PROPOSAL_allow-list.md).

**What it changed.** A `defined` file is read as it stands; refused instead is a body read that is
bound, in that file's own translation unit, to a declaration made in that file other than the class's
members, or found through a using-declaration or a using-directive not at file scope made there
(subject.py `bound_here`). A claims file has a grammar (claims_reader.py `grammar`): at file scope only
`#include <system header>`, `#include` of a file of the set or of the prover's own headers (forall.h,
runs.h, trusted/, by bytes), and CLAIM / CLAIM_OF_EVERY / PROOF, each one word and one function;
anything else refused without a list. `no_members_here` deleted, and the exchange's count of classes
of an end's spelling now only the end's binding to its file, after each of their red cases was seen
refused by the grammar alone; `no_specializations` kept, for the headers a claims file includes, which
the grammar does not reach. Two fresh reviews of that (b81d61c) found, each PROVED false of the C++:
`__LINE__` (the compiler's own macro) in a body or the class's text, valued where the text is carried;
a program's file marking itself a system header (`# 1 "<limits>" 3`, `#pragma GCC system_header`) so
its `#define` passed as the system's; a declaration after the class in its header, of a `needs` name's
spelling, which the bodies bind; and a CLAIM argument declaring a function beside the claim (read, no
false proof). Now a system header is known by where its file is (clang_edge.`in_system`), the
compiler's own macros are refused in the text read, `needs` is checked against what the bodies read,
and a CLAIM's argument is one word. A second round (e8026dc) found, each PROVED false: a preprocessor
line in the text carried (`#ifdef PROOC_INSIDE` in a body or in a function's text, preprocessed again
beside PRELUDE), a `defined` file's `#define uint32_t int8_t` before it includes the class's header, and
a program's redefinition of a system macro in what `needs` brings or in a closed set's class (that text
was carried with no check). Now every text carried as it stands goes through one check (subject.py
`carried`: no program macro, no preprocessor line), and the class's extent is checked in the `defined`
file's unit too. Each red case seen read or PROVED without its change. gosh's crypto.cc is read and
Session and Nonce PROVED (--gosh). Open: binding equality for `defined` files (it needs the file's
compile flags in from/, the owner's call), which would close a `defined` file's own #includes and its
other state before the class's header (`#pragma pack`, `NDEBUG`); a used class's local in a loop; the
second round's fixes not reviewed again (two rounds, as briefed).

## 2026-12-16 — run small's four steps missed a rollback that needed six (noted, not fixed)

**What happened.** In a play on strong-coffee (its branch `play-checkpoint`,
docs/play/2026-12-16-checkpoint.md there), an exchange's run small (model/runs.h, `PROOC_STEPS = 4`:
every run of up to four steps) did not reach a rollback that needs six steps before the claim's own;
at seven the runs did not fit in memory (every run is kept). Run small is a test, and says so ("it proves nothing"): what it misses the proof must
still prove, so nothing false is PROVED by it; but a claim false only past four steps is found by Lean
alone, late and without a counterexample.

**What it changed.** Nothing yet (a note, by the principal's word, 2026-12-16). Open: a bound chosen per
exchange (from/A_B), or runs pruned of states already seen, so that six steps fit.

## 2026-12-16 — names bound by Clang's declaration, not their spelling

**What happened.** The family of the entry below (nine shapes, each found by a review and fixed alone)
had one cause: the reader took a C++ name by its spelling where C++ binds it to another declaration.
The last, open, was `larger` with `q::bounds` (review 5, 1): PROVED, and as plain C++ divides by zero on
call 100002. The owner (2026-12-16): resolve names by the compiler's declarations. A spike of
reader.py found more of the same cause, each read (or PROVED) on 88ebf8b: a namespace's object changed
by a statement where a local of its spelling is; a class of a used class's spelling in another
namespace, read as the class proved; a method defined outside its class with its parameters named
otherwise (`f( a, b )` declared, `f( b, a )` defined: the body's `a` read as the declaration's `a`);
`memset( this->pad, 1, sizeof( pad ) )` with `pad` a parameter, read as the whole field; an overload of
`Strong::wipe` in the program's own file, read as the trusted wipe.

**What it changed.** reader.py binds every name by `referenced` (docs/PROPOSAL_names-by-declaration.md):
a body's locals and parameters in one table keyed by declaration (`BodyReader.bound`, filled at a
declaration alone; every use through `decl_of`/`local`; every table of locals keyed by declaration);
fields by their class (`this_member`); methods by USR (`method_of`; of a template's instance, the
template's own); a used class and a function of the set by the USR subject.py found where `uses` says;
Strong::wipe by its USR; the invariant's loop and memset's sizeof by declaration. Two fresh reviews of
that (3b9f943) found the same cause outside the bodies, each PROVED false or read wrong there: a claims
file's own `r::fits`, `r::Percent` or `r::leaves_nothing` read as the set's (claims_reader.py bound them
by spelling); a `defined` file's methods of another class of the spelling, or bodies reading a name
the .cc declares, read as the header's (subject.py); a gives method's overload by ref-qualifier. Now
claims.py binds each domain of the set to its one definition in the file it was read from (prove.sh
hands `--file NAME=FILE`), HOLDS and leaves_nothing to forall.h's by USR, exchange_claims.py refuses a
second class of an end's spelling; a `defined` file may declare nothing but the class's methods; two
methods of one name read in a class are refused; a local named as a global the model writes (Prooc,
BitVec, a domain of the set) is refused. A second round (873db33) found, each read or PROVED there: a
`needs` line bringing a declaration of the spelling other than the one the class binds where it stands
(n / 1 read, C++ n / 0); a constant under `only` not wrapped to its type (300 read for an unsigned
char's 44); the invariant's every-element loop bounded by another object's field; a loop in a method
with a local of the method's name (`largest.loop1`); and on the claims side a specialization, in the
claims file, of the set's template, of `all` or of `leaves_nothing` (each PROVED as the template),
an exchange claims file's own `q::HOLDS`, and model/ and trusted/ headers known by their names. Now a
`needs` name must bring the declaration the class reads (subject.py), constants are as their type has
them, the loop's field is this object's, such a loop is refused, an explicit or partial specialization
of a template of the set or of the prover's own outside the prover's files is refused, `all` and
`every_bytes` are forall.h's by declaration, and the prover's headers are known by their bytes. A
third round (d671b3d) found two more, each PROVED false there: a claims file defining a constructor of
the set out of line with its parameters named the other way (the claim named the other constructor),
and a macro of the program's (`#define most 0xFFFFFFFFu` in the `defined` file; `#define PARTS 0`
beside a function) that the compiler expands and the text read does not carry. Now a constructor is
named by its declaration in the class, a claims file may declare no member of a class of the set, and
a macro of the program's own in the text read, or defined in a `defined` file, is refused. Not
re-reviewed after that round (three rounds, as briefed); what remains is in the merge report. A name is declared
again only where none of its spelling is in scope (now of objects, views and values given back too).
Red, each seen failing on 88ebf8b: the six above in `test_prooc.py`; `binding_guard`, which fails if
reader.py indexes a table of locals or methods by a spelling (26 lines on 88ebf8b); `hunt_code.py`, a
generator of the C++ around the names (namespaces, statics, using-declarations, a class of a used
class's spelling, fields, nested scopes), checked by what the generator knows each use names, and by a
renamed copy read the same (HUNT_BASE on 88ebf8b). Nothing the prover's own classes or
strong-coffee's main proved changed (gen/ as committed; strong-coffee's five domains PROVED by the
prover before and after).

## 2026-12-15 — OPEN: the translation of names and loops could prove false claims

**What happened.** Two fresh reviews of the batch G14 to G16 (docs/reviews/2026-12-15-fresh-review-batch-
g14-g16.md and ...-fixes.md) each proved a false claim: four shapes, three of them on main before the
batch. (1) A kept result's Lean name read in a later sibling loop (the batch's). (2) A loop's bounds
written as hypotheses of what follows the loop, making it vacuous. (3) A fresh name capturing a C++
name: a call's result `∃ r2` binding over a loop variable `r2`; fresh names are a stem and a number, so
objects `k1` (at 1) and `k` (at 11) both became `k11`. (4) An inner loop variable of an outer one's name
read under the outer's bounds. Each PROVED by prove.sh and false in plain C++ at one value.

**What it changed.** The branch `prover-name-hygiene`, merged 2026-12-16 by the owner's word over its
fifth fresh review's HOLD: names the prover makes are ones C++ cannot spell; C++ names translated one to
one; shadowing refused; each loop's bounds scoped to its body; the four shapes red in `test_prooc.py`
and `hunt_names.py`. **Still open:** the reader resolves a C++ name by its spelling, not by clang's
declaration, so another variable of a local object's spelling is read as that local
(docs/reviews/2026-12-15-fresh-review-name-hygiene-5.md, 1: `larger` with `q::bounds` PROVED, and as
plain C++ divides by zero on call 100002). This entry and the notice at the top of prover/README.md stay
until names are resolved by declaration and strong-domains, goshlib and gosh are proved again at it.

## 2026-12-15 — a claim's loop said its bounds of what followed it: false claims proved

**What happened.** The batch's fresh review (docs/reviews/2026-12-15-fresh-review-batch-g14-g16.md, 2)
showed `claims.py` writing what follows a loop with that loop's bounds still in force, as hypotheses on
its variable, which is not bound there: Lean bound it automatically, and `1 ≤ a → a ≤ 0 → ...` made the
later statement vacuous, so a claim false in C++ was PROVED. On origin/main before this batch. Its
finding 1, of this batch, was the same kind: a kept result's Lean name read in a later loop.

**What it changed.** `claims.after` says what follows a loop as of the loops around it alone; a kept
name is `x'N` and read only in its chain; `test_prooc.py` `claims_scope_cases` reads both shapes' statements,
seen false before. Not yet: `set_option autoImplicit false` in what is generated, which would make any
unbound name an error rather than a "for every"; it is the guard both findings lacked (queue: next chore).

## 2026-12-15 — a red case failing on main for a day, unseen: its words, not its refusal, had moved

**What happened.** `test_prooc.py`'s "a sub() of a sub()" (Kept) failed on main. Bisected to 7611196
(G1, 2026-12-14): the reader began to read a call statement C++ wraps in an unexposed expression, so
`take( data.sub( 1, 8 ).sub( 0, 8 ) )` reached `window_arg`, which refuses it in its own words ("sub()
of something that is not one of this method's window parameters"), exit 2 as before, where it had
fallen to "not in the spike's subset". The refusal held; the case looked for the old words. Unseen
because the check a merge is held to (`--narrow`) runs a class's red cases only when that class is
named, and G1 changed the reader, not Kept; the whole suite runs at pin moves.

**What it changed.** The case looks for `window_arg`'s words, with a comment naming 7611196. Nothing
else: a reader change can move any refusal's words, and the narrow check is the owner's choice
(2026-12-13) of speed per merge over the whole suite; the whole suite before a merge that changes
`reader.py` would have caught it (about 15 minutes; this batch ran it so).

## 2026-12-15 — Strong::Frames round 7: the bytes opaque, only a pub a nonce, lengths a named K4

**What happened.** The fresh review of the operation list proved sound (docs/reviews/2026-12-15-fresh-
review-frames-sound.md) held: an end could put in the clear whether two of its users' values are equal
(`opens` compares terms, and a one-to-one renaming keeps every equality); `Hides` was owed by nothing.
Most earlier findings were in frames.h's C++ turning bytes into terms. The owner (2026-12-15): keep the
theorem; make the bytes opaque, the codec outside the trusted part; let only a pub be a nonce; name
each codec's lengths as an assumption.

**What it changed.**
- *Opaque bytes.* `Frames.Spec` is now the adopter's frame codec, `frame` and `opn`, with one law
  (`Frames.Laws.opens`); head, cipher, payload codec and `Codes` left Frames.lean. frames.h is
  `Strong::Frames<C>`: it hands the codec windows and wipes them, and parses no byte. It seals before it
  commits (was: commit, then seal), and spends a nonce before the codec has it, so a codec failure is a
  refused step (a run the model has) and no nonce is handed twice. The sample's codec moved to the
  sample (`sample/frames/framing.h`, `frames/Instance.lean` `Layers`, `frames/FieldsPayloadOwed.lean`
  and `frames/FieldsPayloadProof.lean`, moved from proofs/); exchange.py and prove.sh owe nothing of a
  codec (`from/A_B` says `frames`).
- *Only a pub a nonce.* `Ops.sealable` (Network.lean, term.h): a nonce a `pub`, a key the key or a
  `pub` (the review's red case compares users' values as keys, so the nonce alone would not have closed
  it: said here as the owner's rule's reach, raised in the report); `seal` gives `pub 0`, `opens` false,
  otherwise. Sound.lean proves the list of every `Merge` (two values may become one), not only of
  one-to-one renamings: no operation tells whether two users' values are equal. Red, seen failing: the
  reviewer's `EqRed.lean` (`same_value` false); `opens_unrestricted_unmerged` (the comparison as it was;
  proved per operation, not as a theorem of a whole run);
  green: `EqNow.lean`. `Reach.rename` stays one-to-one: the network's own `Knows.twice` tells two sealed
  terms apart. The exchange red case `nonced.h` (a user's value as nonce) now seals `pub 0`
  (`nonced_seals_nothing`; was `nonced_fails`). compare.py builds any seal with `Term::make`.
- *Hides a named K4.* `Frames.Hides F`, of the codec's frames and of merges, stated beside the theorem
  (Sound.lean), not owed; `Grows` folded into it; `fields_not_hides` the red case.

**Each earlier finding.** Codex 1: 1 (any term as given) still frames.h's, closed (refused); 2, 6, 7
(copies, lint, other methods) unchanged, closed as before; 3 (K4 wording) rewritten of the codec; 4
(Laws vs the concrete decoder) closed: the decoder left the trusted part; 5 (TAG wrap) left it
(framing.h's static_assert, sample), recursion and terminate still term.h's, plausible; 8 closed; 9 by
design. Codex 2: 1 (plaintext past the codec's bytes) left it (the codec's; the sample hands its payload
codec exactly its room); 2 (open errors) closed, `Opened::FAILED` refuses; 3 (nonce after rollback)
closed more strongly (spent before the codec); 4 (codec proof) left it (adopter's; the sample proves
its own); 5 (aliasing) open as a stated precondition; 6, 8 kept in frames.h, closed; 7 (in place) left
it (the binding's, sample). Fresh: 1 closed (CODEC_ONLY); 2 closed by leaving: the codec is the
adopter's, named, owed by no tool; 3 (failed seal) closed (seal before commit); 4 closed; 5 (cipher
length) left it. Fresh-sound: the equality leak closed; Hides a named K4; Hides of repeated values
closed (merges); listed.py reads field names only, open (the statements are read by a person); this
FINDINGS' earlier "fresh 4 a stated K4" was wrong: it was fixed in code (250e75b).

**The review of this round** (docs/reviews/2026-12-15-fresh-review-frames-opaque.md): RELEASE. Its N1
(a codec's empty frame: true, len 0, the step taken, the model has a frame sent) and N2 (the wrapper
copyable, so one nonce twice across copies) fixed, red first (frames/empty.cpp, frames/copied.cpp). Left
for the owner: the codec, holding the key, is kept by value (a copy of secret data).

**New.** A nonce is spent on any codec failure, even one before the library (an out window too short):
an end over a counter is then refused from that nonce on, so the program must end the link. Kept: the
wrapper cannot tell, through an opaque codec, whether the library had the nonce.

## 2026-12-15 — Strong::Frames: the operation list proved sound, not read again

**What happened.** Five rounds of review of Strong::Frames (docs/reviews/2026-12-15-codex-frames.md,
two reviews; docs/reviews/2026-12-15-fresh-review-frames.md) did not converge: the worst finding of the
last (1) was that two operations term.h had just gained, `secret` and `secret_number`, let an end send
its user's value's number in the clear while the model proved the value secret. Each round a person
re-read the list. The owner chose (2026-12-15, option 1) to prove the list sound instead.

**What it changed.** `Sound.lean` (new, trusted statements, proofs by Haiku agents): the model treats a
user's value `secret k` as a name, so it is sound only if nothing an end does tells one name from
another. `Network.Sound ρ` says so of every operation an end may call, one field each: a renaming of
users' values (`Renaming`: one to one, the key kept) commutes with each operation that gives a term,
and leaves each number or truth unchanged; `Ops.sound` proves it of every renaming. `Reach.rename`:
two ends that treat values as names (`End.Respects`) reach every renamed world of each they reach,
the numbers in the clear unchanged. `Frames.terms_respects` and `Frames.framed_rename`: the wrapper
keeps that, and so it holds of every world of bytes. `Frames.frames_lengths`: a frame's length tells
nothing of a user's value when the codec's lengths do not (`Frames.Hides`) and the cipher's do not
(`Frames.Grows`). Red, each proved: `Ops.secret_unsound`, `Ops.secret_number_unsound` (so they are a
codec's alone, exchange.py's `CODEC_ONLY`); `leak_not` (frames/Renamed.lean: the fresh review's leaking
end, as the generator reads sample/frames/red/leak.h, does not treat values as names); and
`fields_not_hides`: **the sample codec's lengths tell a user's value** (its fragment drops leading
zeros: 17 bytes for 1, 18 for 256). frames/listed.py checks that the list proved is the list the
generator reads (reader.py's TERM_OPS less CODEC_ONLY), red: a name added to it is refused. The sample
pair is proved to treat values as names (`sender_respects`, `receiver_respects`).

Each earlier finding, against the theorem. *Closed by it*: fresh 1 (and Codex 1's 3, "the
representation of secrets"); Codex 2's 9, lengths, for a codec that hides (the sample does not: open).
*A premise of it, owed by a tool*: fresh 2 and Codex 2's 4 (`Codes`, `Laws`, prove.sh). *Stated, the K4
beside it*: Codex 1's 2 (one key, binding, wrapper, session), 3 (confidentiality: what is computed from
frames is no more than `Knows` of their terms and their lengths; `frames_lengths` says when lengths add
nothing), 4 and fresh 5 (`Laws` do not fix the cipher's lengths: now `Grows`, a premise read per
library), Codex 2's 3 and 7 and fresh 4 (the binding's nonce and in-place contract). *Not the list's*:
the rest are of frames.h's C++ against `Frames.bytes` (Codex 1's 1, 5, 6, 7; Codex 2's 1, 2, 5, 6, 8;
fresh 3) or of run small (Codex 1's 8) or by design (Codex 1's 9): no theorem over the operations can
close them; each was closed or said in its round, and frames.h stays read by a person and run.

**Still open.** That an end's model is made of the list alone is the generator's reading (which
refuses anything else done to a term); `End.Respects` is proved of the sample pair, not owed of every
pair (it could be: exchange.py would write the state's renaming). `Hides` is not owed of a codec, and
the sample's fails it: owing it changes what an adopter proves and the sample's layout, the owner's call.

## 2026-12-14 — a template's laws said nothing of its range at any instance but one: claims of every instance

**What happened.** Once gosh saw bounded_of through its laws alone (f661fb4), CounterWindow's `take_ends`
became false over them: its invariant is `top <= 2^62 - 1`, `take` sets `top` to what a
`bounded<0, 2^62 - 1, uint64_t>` gives, and the range was claimed only of `bounded<0, 100, uint32_t>`,
since a C++ claim names one instance. A Haiku agent built a bounded_of that keeps every law and breaks
it, in Lean, with no sorry. It was found at gosh's pin move, 71 commits after the laws batch: no user
here leaned on a template's range at an instance of its own, so no inner ring could see it (SE1/D15).

**What it changed.** `CLAIM_OF_EVERY( name, ( typename T, T A, T B ), at )` (model/forall.h): a claim
read for every T and every A and B, whose law is of every instance; bounded_of claims
`every_number_is_within_its_bounds` so. `sample/strong/latest.h` (Latest) is the user that was missing,
in the judge and the narrow check, with a red case: take the claim out, and Latest is not proved.
The instance claims stay, so no user's proof breaks (a patch). Then (the owner, 2026-12-14) the name
`CLAIM_OF_EVERY` was kept, and `a_number_is_within_its_bounds`, the range claimed of Tank's instance
alone, was taken out: the claim of every instance says it, and Tank rests on that.

**Still open.** A claim of every instance reads loops over all<D>() and HOLDS alone: no object made,
no method called, no loop over all<T>(). So `it_is_what_it_was_made_of` is still of Tank's instance.

## 2026-12-14 — users proved over laws: what the sample statements still open teach

**What happened.** The batch of issue #7, step 2, was made in the prover in general:
- a precondition is a law (`NAME_pre_is`), read through the class's getters;
- a view of bytes lent for one call is an ABI operation, and an invariant over lent arrays is a law (`Inv_is`), so Mark has laws;
- a claim of the set stays out of a domain's laws;
- Jar and Pile each gained the claim the owner approved.

Then every domain of the sample set was proved again, and each statement the automatic proof left
went to its own Haiku agent. 15 were open, and Haiku closed 14 of them, Keeper and Opener over Mark's laws
among them. Station's `new`, `emptyTray` and `refill` closed from Water's
and Tray's laws, `pull_safe` from Tray's `add_pre_is`, `smaller` from Pile's new claim, and `pour`'s
claim from Jar's. Nothing was proved by hand. The samples are a toy to learn from (the owner,
2026-12-14), so a statement still open is a lesson about the laws, not work to finish.

**What each statement still open teaches:**
- *Station `pull_inv`:* the laws say what a method keeps safe and true, and what a getter gives
  within bounds, but never what a method that changes the state does to what the getters give
  (that Tray's `add( n )` raises `held()` by n). A user whose invariant spans a part's value needs
  that kind of law: a postcondition stated through the getters.

**Also found:**
- The edit the owner approved for Bounds' red case, `(void)a; (void)b;`, is a C-style cast, which
  the reader refuses. The case still failed, but at the reader, not at the proof. It now keeps a and b
  used with `if ( a == b ) { return a; }`, which still asks the empty local for its greatest.
- With `add`'s precondition reading `room()`, a tray that says it has 10 ml more room than it has
  now breaks its own proof, before Station's. That case says so now.
- While `pull_inv` is open, Station's case "as it is" expects that one LEFT. The edit that counts
  two shots for one is caught only by `pull_inv`, so it is **not caught for now**. Its case says
  NOT CAUGHT in its name, and both cases change back when `pull_inv` is proved.
- A brief's check holds the absolute path of the Lean it was made with. Briefs made on make and run
  on burst pointed at a toolchain burst does not have, and two agents' first checks failed before
  Lean ran.

**Kind:** K2 for the missing postcondition law, found only by a user that needed it.

**What changed:**
- The laws writer (`laws.py`), the reader's getters, and the red cases.
- Then, the same day, the kind of law missing was built in `laws.py` (the coordinator, for the owner).
  For a method that changes the state by `field = value;` alone, each getter gets a law
  `after_M_G`: what it gives after M, written through what the getters gave before.
- Water and Tray gained six such laws, proved of their models by a generated proof. Haiku then
  closed `pull_inv` from `after_add_held` in 3 checks, and both of Station's cases are back as they
  were. The two-shots edit is caught again, by Station's own proof.

## 2026-12-13 — the ABI is a borrow, agreed three weeks before it was held

**What happened.** The borrow (`docs/STRONG_DOMAINS.md`, *Calls, handles and threads*) was agreed with
the owner on 2026-11-22 and written as design, but never queued, so it read as held. Every adopter
reshaped its domains to take values and give results by return or a getter, copying where a borrow
would not (the owner, 2026-12-13: "a traditional domain based design with lots of extra memory
duplications"). **Kind:** K3, "written in the design is held by the prover"; and K1 for each piece
of the reading, which was known not to exist.

**What changed.** The reader takes `const T&`, a `T&` of a number and a window that may be written
at a domain's ABI, each lent for one call; each way of keeping or reaching one otherwise is refused,
a case each in `test_prooc.py`. A written one is given back by the model beside the result and the
comparison checks it: a generator that gave a lent number back as 0 proved and was caught there
(red). Shown first on the toy, strong-coffee's `6-borrow`, by a count of the bytes copied across its
ABI (36 to 12 for `vend`; a status line 4152 to 38 against a message design). On the way, a draft of
`append_number` with nine `if`s in a row was stopped by the 4 GB cap (Lean); `decimal_digits` was made
a function of its own, and the loop proved by hand. Not yet, and refused saying so: a `T&` of a value
of a proved class, and a call from proved code of something lent for writing.

## 2026-12-08 — a wipe after a cipher's call: two calls outside one method, and windows given back

**What happened.** gosh's queue item 29 (the owner, 2026-12-07: "no copies of secret data is it's own
benefit"; "Also through Transport"; "Wipe it") has a session receive a datagram in place, open it
into a buffer of its own, hand readers a window of it, and zero it after. The class that does it
calls OCB and then a wipe in one method, which the prover refused ("a second call of a function
outside the program in a method ... (not yet)"), and gives back windows of its own buffers, which it
did not model. **Kind:** K1: each was written down as not yet.

**What changed.** Each call outside in a method is answered by a world of its own (`Prooc.nth`):
call j reads from j·2^62 on, so no two read the same word and every pair of answers is reached;
the comparison's stand-ins count their calls and answer alike. A method may give back a window made
of the class's bytes, owed within them. The sample `Twice` (`sample/outside/twice.h`) calls a
function twice and hands one a window; its cases: an invariant that holds only if the two calls
answer alike fails its proof (seen red with every call answered by one world, where it "proved"),
a window handed out or given back one byte long fails its safety proof, and a call in a loop is
refused. A loop's calls are still not yet.

Then a method named `seal` (the session's, sealing in place) was written bare into the model, and
Lean, for which `seal` is a command, refused it: the prover's list of Lean's words to escape
(`cxxtypes.LEAN_WORDS`) held the words of terms, not of commands. **Kind:** K3, "a name C++ allows
is one Lean reads". The list now holds Lean's commands and do-notation's words too; a case compiles
a definition named by each, escaped, and asserts `seal` is listed (seen red with it unlisted).

## 2026-12-07 — an alignment is a claim no length shows: a window that says it by its type

**What happened.** Right after OCB's strong ABI was built (gosh's seam 42), the owner, asked about
dropping a copy: "that seems like a new constrained type -> aligned subarrays." Looking, OCB's own
comment says every pointer handed it should be 16-byte aligned where SSE is used; its ABI took plain
windows, so nothing carried that: a window of misaligned bytes would have compiled, linted and
proved. **Kind:** K3: "a strong ABI says everything its inside needs"; it said the lengths only.

**What changed.** `trusted/subarray.h`: `aligned<A, T, Of>`, a window said by its type to begin at a
multiple of A; it reads as a subarray, its `sub()` is a plain one, and one of bytes that may be
written becomes one of bytes that may not. The lint's rule an aligned window: one is made only in the
files the program names (`ALIGNED_MAKERS`), each place said. The reader takes one handed outside as
any window; the prelude declares it. `Courier` hands aligned windows of `alignas( 16 )` arrays, its
cases as before; the lint's cases refuse one made outside the named file and say it inside, seen red
with the rule off.

## 2026-12-07 — a method outside, handed windows; and a window's pointer, fenced

**What happened.** gosh's cipher was to get a strong ABI (gosh's queue item 28, the owner: "yes
ciphers abi should be strong"): a class `Ocb` in front of OCB's C functions, whose `seal` and
`open` take windows, one that may be written, and throw. The owner chose that the windows' bytes
reach OCB by their pointer, not copied ("handle via pointer --- speed remember --- speed"). Two
things were missing: the prover read a call of a function outside the program, handed pointers,
but not a method of what a field holds, handed windows, that may throw; and nothing said where a
window's pointer may be taken, since a window had none to give. **Kind:** K2, found by the design
note before code (gosh's `docs/PROPOSAL_cipher-abi.md`).

**What changed.** `trusted/subarray.h`: `data()` on `subarray` and `fixed`. The lint: the rule a
pointer out, `data()` refused but in the files the program names (`WINDOW_POINTERS`), each place
said; `RULES` may be `"a domain,a pointer out"`, for code held to nothing else. The reader: `outside
NAME of FIELD` (a method of the object the field holds; the field is the method's state, not
modelled), a window made at the call of the class's bytes for a parameter whose contract says
`reads|writes PARAM size`, and `outside NAME throws` (the world says whether it throws; one that does
not say `noexcept` and whose contract is silent is refused). The sample `Courier`, with cases: a
window a byte longer than its array, read or written, fails its proof; a window of what is not the
class's, a window whose size the contract does not name, a call of another field, and a throw the
contract is silent on are refused; the lint's cases refuse `data()` outside the named file and say it
inside. Each seen red, the rule turned off for its own.

Seen on the way, and fixed: a place moved by a number after a cast (`(const unsigned char*)p.data() + 1`)
was not read, since the cast was stripped only before `+ k` was taken off, so such a window was refused
for the wrong reason rather than failing its proof. The cast is stripped after too; `Courier`'s case of
a cast pointer moved a byte in now fails its proof, as gosh's red case of `Session`'s nonce window does.

## 2026-12-07 — gosh's batch by v5: what the prover could not yet read

**What happened.** Bringing gosh to REQUIREMENTS_v5 (queue item 48), the core's reader of bytes
from anyone took windows where it took a pointer and a length, and the prover refused four things
it had not met: a method whose parameter has the method's own name (`ack( uint32_t ack )`, once
`_checked` went), whose loop block was then read as the parameter (`ack.block1`); a window copied
into the class's own bytes with no pointer handed out; a window as a constructor's parameter, and
handed whole to a part's constructor (`Nonce nonce( sealed );` in `Session::decrypt`); and a window
handed to a method of the class's own, whole or in part. The last mattered most: gosh's
`UserReading` handed each inner field the same pointer with a shorter length, and a window of all
of it with the length beside would have changed the model under its hand proofs. **Kind:** K2:
each reading was absent, found when a real program reached it.

**What changed.** A block is called by its whole name (`C.m.blockN`). `trusted/subarray.h` has
`copy( to, i, n )` and `sub( i, n )`, each with its `pre`, and the prelude the same; the reader
takes `copy` as memcpy from the view, `sub` as a view handed on, a window parameter as a
constructor's, and a window handed whole by name. The sample `Kept` has each, with cases: a copy
one short and a `sub` a byte on fail their proofs; a copy into a number and a `sub` of a `sub` are
refused. Gosh's readers' hand proofs held unchanged. Seen too, and left: a proved method cannot say
`noexcept` before a `pre`, since the harness makes `pre` a throw (a compile error); so ingress's
reading of `pre` after `const` alone misses nothing that is proved.

## 2026-12-07 — the check made faster: made once, and two lanes at once

**What happened.** The whole check took 41.3 minutes on this machine (2 cores, 7 GB; `check-at
627616c`, nothing else running): the judge 4, the suite 16, the tutorial 0.5, gosh's build 1 and
its proofs 20, one after another. Asked "can that be done in parallel?" and "is there a fork() that
lets the proofs go much faster?" (the owner), one run of `prove.sh` was timed step by step: of
Pile's 13 s, the prelude (`Prooc.olean`) was compiled again each run (1.8 s, and in each of the
suite's copies, which have no build/), and the audit was elaborated and interpreted at each proof
(`lean --run Audit.lean`, 1.3 to 2 s, once or twice a class). The rest is the proofs themselves and
the C++ compared, which no server makes faster. The toolchain's `lean-beam` (a Lean server per
project, a file checked again as it is edited) is for the loop of writing a proof; a check proves
each proof fresh, so it is not used here.

**What changed.** `prove.sh` makes the prelude and the audit once for each text of them and each
Lean, the audit compiled to a program by that Lean (`lean -c`, `leanc`), and keeps them
(`PROVER_CACHE`); the suite's copies share them. The judge holds the compiled audit to the
interpreted one, word for word, on every proof it audits (49, about 1.5 minutes), so it is not a new
thing to trust; the suite's red cases of the audit run the compiled one. `tools/check.sh` runs two
lanes at once, the prover's (judge, suite, tutorial) and gosh's, each with its own log.

**Measured.** One `prove.sh` of Pile, Lowest and smaller, warm: 25.5 s before, 17.3 s after. The
audit alone: 1.3 s interpreted, 0.05 s compiled, the same output. The whole check (`check-at
8ce1ff1`, nothing else running): **28.4 minutes, from 41.3** (31% less). The prover lane took 25
(the judge 4.8 and its audit held to the interpreted one 1.6, the suite 18.1, the tutorial 0.5); the
gosh lane 28.3 (build 1.2, proofs 27). Each lane is slower than it was alone, the two sharing two
cores: the suite 18 where it was 16 with no cache, gosh's proofs 27 where they were 20. The longer
lane is now gosh's, and caching helps it least, its time being in the proofs themselves.

**Next, not done:** what would shorten the gosh lane is proving less (queue item 49: a change proves
again only what its change can reach), or more cores (each lane may then split its own work).

## 2026-12-07 — item 45's (e) and (f) on main: collections, read by v5's rule

**What happened.** The branch `strong/batch-1201-claims` (2026-12-02) holds item 45 (e), the
ingress rule knowing a proved class by its bare name only where its namespace is seen, and (f),
collections: an invariant that is a loop over neighbours, `Prooc.Sorted`, a view and its bridge,
and `Line`. It was written by v4's rule and never merged; v5 came to main on 2026-12-04. strong-coffee
proves its `Line` by it, so coffee cannot move to v5 (queue item 48, its batch) until main has it.

**What changed.** The branch merged into main. Conflicts: the judge's list (`Line` added), the model
(main's `checked` and the branch's views, both kept), the docs (both kept), and the suite. `Line`
is read by v5's rule: its ABI says `noexcept`, its methods lose `_checked` (`size`, `at`, `add`,
`serve`), and its proof names them so; proved, 9 statements. The README says what a collection is.

**Not carried:** item 45 (e)'s four cases, and the branch's five older cases of a name's scope, were written of
v4's rule (a call refused for a name that is not `_checked`); main set the scope cases aside on
2026-12-04 for the same reason. Under v5, (e)'s rule is read where code that is not proved makes a
value whose constructor expects, and under v4 everywhere; no v5 case holds it yet (queue item 45).

## 2026-12-07 — a claim may call what may throw, and a whole may call its part's

**What happened.** The hello tutorial, rewritten by v5's rule (queue item 48, the course's batch),
has `MinMax::least() THROWS( NoDataException )`, and claims of it. Its claims could not be proved:
`claims.py` wrote what a call gives as the number, where the model of a method that may throw gives
a `Prooc.Outcome`, so Lean refused the statement as ill-typed (refused, never proved: it failed
closed). The same for a function that calls one, such as `smaller`, whose model gives an outcome
though it is proved never to throw. And a class could not call its part's method that may throw:
whether a method may throw was asked of the classes it takes or makes, and a part's field, declared
below the methods, had not been read yet, so the call was refused as one whose throw is not passed on.
`prover/sample/stats/` has claims of the same shape, and is run, not proved, so it did not show this.

**What changed.** A call in a claim of what may throw owes that it gives (`Prooc.Outcome.gave`), as
a claim that is run fails where a call throws (`claims/Pile.claims.cpp`; claimed of a new pile, not
proved). A call on a part is asked of the part's class, read from the call (`part_class`; a buffer of
bytes is not a part). `Lowest` (`sample/thrown/lowest.h`) has a `Pile` and declares its throw. Four
cases of the suite; the three that prove were each seen red on main's prover (the claim as ill-typed
Lean; `Lowest` refused as above). The judge proves `Lowest` too.

**Found on the way.** (1) The first lookup of a part read every field of a class's type, and the
judge refused `Holder`, whose buffer is such a field: the judge found it, and a buffer is passed over.
(2) The whole check found what the new cases alone did not: `Lowest`, first written in `pile.h`,
was read by an ingress case as code that is not proved (it now has a file of its own, and that case
proves it); and with claims of `Pile`, `pile.h` is compiled with every warning an error, so a case
that left `smaller`'s parameters unused no longer compiled (it now gives the pile a number only when
`a > b`, and is still not proved never to throw). Run alone, only the cases named run; the suite whole
is what a change is held to.
(3) Not yet: a claim that says what is thrown, and when (`try` in a claim, as the stats sample
writes it). And, read in `claims.py` and not run: a value made in a claim by a constructor that
takes numbers is written as `C.new` with them, where a class of several constructors has its model
name each by its parameters (`new_first`); hello's claims make what they need by `add`.

## 2026-12-05 — the ABI lint: what weak code may call says what it throws, and takes no raw pointer

**What happened.** v5's ABI rule (SHAPE-4) was in the prover only in part: `THROWS` was read, and
nothing asked that the ABI say it. Asked of every public method, constructor and function with no
`pre`, outside `imp`, the rule found 167 places in the prover's own samples: 148 declarations that
said neither `noexcept` nor `THROWS`, and 19 raw pointers taken or given. Every sample was written
before v5.

**What changed.** The reader refuses an ABI entry that does not say what it throws, or takes or
gives a raw pointer (`abi_entry`); a class another uses is asked where it is proved itself, and
nothing is asked under `STRONG_ABI=v4`. The samples say `noexcept` (116 by a script from what the
reader reported, Meter's and `greater`'s by hand). For the pointers the owner chose, 2026-12-05:
refuse, move the samples to a window, and mark those shaped as code read where it stands. `stands
WHY` in `from/C` (or `declares/C`) marks one: each raw pointer in its ABI is said and not refused,
and what is proved says it stands. `Envelope` and `Checksum` take a `subarray` now, the first
samples whose ABI does; Checksum's proof by hand and Envelope's draft held unchanged.
Six cases of the suite, each seen red on main's prover. What the lint finds is refused once the class is read whole, so that a refusal that says more of what is wrong comes first: refused at once, it hid 54 of the suite's cases behind it. Twelve older cases now say `noexcept` where they take a `pre` or a `THROWS` out, or where their class is meant to be read.

**Found on the way.** (1) More of the samples are shaped as such code than the four first named
(Mark, Keeper, Label, Opener): Inbox (a pointer whose number is bounded), Holder (a buffer of the
program's own type made from one), Stamp (bytes of char copied, never read), Digits (a view from a
place within one, which a window cannot make in proved code) and `frame_begins` (`const char*`
read through an `unsigned char*`) are each the one sample of a way of reading that the prover keeps
for code read where it stands; moved to a window, each would have been tested by nothing. They
stand. (2) `Measure::imp::greater` is a function of `imp`: the rule is not asked of it.

**Not yet:** gosh's own classes under v5 (its batch): its core read where it stands will want
`stands`, and its `decrypt` (no `noexcept`, and a throw the core declares in no declaration) is a
question for that batch, not this one.

## 2026-12-04 — REQUIREMENTS_v5 in the prover: THROWS, no STRONG_CHECK, and bounded made two ways

**What happened.** v5 (accepted 2026-12-04) has no `_checked`: weak and strong code call one ABI, a
`pre` is only in `imp`, and what may throw says `THROWS( E )`. The prover read v4's rule. For
`bounded`, whose constructor expects, the owner chose two ways to make one: "B. I would call the
factory ::checked".

**What changed.** `THROWS( E, ... )` (`trusted/throws.h`) is read from the declaration, and a
`throws` line in `from/` is refused; `STRONG_CHECK` is refused; ingress lets weak code call the ABI by
any name, lists each place, and refuses only what reaches a `pre`. `bounded_of::checked( raw )
THROWS( out_of_bounds )` is read as one more constructor that tests and then makes one by the
constructor: modelled, owed, proved, and compared with the C++ (8004 lines, 1382 of them thrown).
`bounded_checked_of` and `Tank::fill_checked` are gone. `STRONG_ABI=v4` reads a program written by
v4's rule; `tools/check.sh` proves gosh so, with v4's trusted files at the prover gosh names. The
judge proves 43 classes; the suite passes; `check-at 9d6463d` passes, gosh proved by it.

**Found on the way.** (1) gosh's check found what no sample did: a name a used class brings
(`CryptoException`) written twice where the class names it too. Fixed, and a case of the suite now
holds it (seen red). The owner, after: "use your judgement about when to check with gosh; building
a feature on small tools until testing on a big version makes sense" (`tools/check-at.sh --lite`).
(2) By v5's rule ingress refuses a call by the method's name on any object: it reads words, and
refuses more, never less; the scope of a proved object's name is read under v4 only. (3) What the
interface is was read by use: a public method with a `pre` that only proved code calls is `imp` by
use, and ingress refuses weak code that reaches it.

**Changed:** the prover, its trusted `bounded.h`, samples, suite, README, `docs/STRONG_DOMAINS.md`
SHAPE-D, `tools/check.sh` and `check-at.sh`. Not yet: the ABI lint (allowed types; `noexcept` or
`THROWS` on what weak code calls), item 48's other batches.

## 2026-12-04 — calls a proved function makes: a local of a class, a call that may throw, a function of the set

**What happened.** The owner's hello sample (`prover/sample/stats/`, then `hi/`) wanted to read as
`MinMax minmax; minmax.add( a ); minmax.add( b ); return minmax.least();` inside a function of a
domain that is not a class ("Stats is not a class; it is a domain. If this can't be done with the
current prover then the current prover should change."). Three things stood in the way: a local
value of a class changed by its own methods, a call of a method that may throw, and a function
that calls another function of the set (`Measure::greater` calling `Measure::imp::greater`).

**What changed.** Each is read now, with a sample, its cases seen red on the prover before it, and
the README: `sample/local` (`Bounds`, `larger`: what each method expects of its caller is owed at
the call), `sample/thrown` (`Pile`, `smaller`, `least_or_throw`: a caller throws what it calls
throws, nothing caught, and is owed never to unless it declares it), `sample/calls` (`imp_greater`,
`greater`, a function domain named with its namespaces). The judge proves 47; the suite passes;
`check-at c9ba28e` passes, gosh proved by it.

**Found on the way.** (1) The README's "not yet" for a call of a method that says `pre` from another
class was stale: a part's method with a `pre`, called from its whole, already proved. (2) A domain
that calls a function which uses `MinMax` must itself say `uses MinMax`: what is used is not taken
through what is used. (3) A test that had stood for "a call of a method that may throw" became one
for a call of a method that may end the process, the case still refused.

**Changed:** the prover, its samples, suite and README. Not changed: the cache's key, which takes a
used domain's code where its proof takes only its claims (queue item 49).

## 2026-11-25 — a part: a class that has-a proved classes, and the rule that spans them

**What happened.** The owner, on another machine: "the two most important limitations is not
reasoning between several classes. this can be a single class with a has-a relation to the classes
in question. this is key for gosh with complex bridging logic." That session could not see this
prover, took "the general prover" to be another project's (oopc's CBMC contracts), and spiked a
funnel there: two bottles, and pouring keeps the total. Its findings: with the caller's contract as
it was, nothing that spans two parts could be proved; with two clauses added, doubles broke "the
total is kept" at the edges; with whole numbers, CBMC did not finish in ten minutes. Here, the
README said it plainly in *Not yet*: "a field that is another class".

**What changed.** A field may be a part, a value of another class proved before it (README, *A
part*). The model holds the part's structure; its methods are the part's models; the invariant is
each part's own and then the class's condition, which may call a part's const methods. The claims
may import the parts' claims, and `prove.sh` now holds those compiled files fixed too (for a
parameter's class as well). `sample/has/`: `Station` has-a `Water` and a `Tray` (judge: 20
classes, gen/ as committed). Seven red cases: as it is, proved; the station tests the water and not
the tray's room, not proved (what the tray expects of its caller is not kept); the tray says more
room than it has, the tray proved and the station not; two shots counted for one, not proved; the
station named before its part, refused; a part copied, refused; a part left out of the
constructor's list, refused. What oopc's spike found carries over: a rule over two parts needs more
of each part than "it keeps its invariant", and here it has it, since a part's model is what its
method does, not a contract that says less. Whole numbers only, so the edges of doubles do not arise.

**Found on the way.** Lean's `omega` reads `shots * 10` as not linear once a BitVec's literal
becomes `10 % 2^32`; the station's proof splits on the five counts the invariant allows instead.

## 2026-11-22 — a proof of a set: the prover bends, not the world

**What happened.** A lesson (a pod coffee machine, made strong in five steps) had a domain of one
function, `vend`: may a drink be sold? The prover proved it safe, but its claim, "sold exactly when
it is paid for, there is a pod and a cup of water", could not be written: a proof file made one
object of one class and called nothing else. So `vend` was reshaped into a class that keeps its
last answer. The owner: "can you fix the prover to reason about a set of classes; this seems like
a namespace problem only. make the prover bend, not the world."

**What changed.** A proof file is now of a set: its own class and every domain proved before it in
the run (`prove.sh` hands them to `proofs.py` as `--with`). It may make several objects, of any of
the set's classes, and call the set's functions; a loop's statement then holds of every object
made before it, each from any state its own invariant allows. Each class and function is still
proved alone: what is owed of each is unchanged. Of a file of one object, what is written is the
same, byte for byte (the judge: 16 classes, gen/ as committed). `sample/set/` (Jar, two of them,
and fits) is the case; four red cases: the set as it is, proved; `fits` one short at the edge, and
the set's claim is not proved while `fits`'s own proof holds; `fits` not proved before the file,
refused; an object of a class not of the set, refused.

Then two more bends the lesson needed: a function's own proof file may call it (`proofs/fits.proof.cpp`),
and in a condition a const method may be handed numbers (`a.roomFor( n )`), as a function is;
each with a red case.

**Found on the way.** `judge.sh` failed on main: gen/ had been stale since the prover learned
`Strong::fixed` (2026-11-20/21), in each subject's preamble and in line numbers of comments. Nothing
ran the judge in the check. Regenerated as its own commit.

## 2026-11-21 — one name for what is written: arguments only read may be one thing

**Asked:** "assuming each reference is not an alias, then this can be proven. callers that cannot
assure this should check and make copies as needed"; then "yes, add the alias rule to the lint.
non-const alias are unique." (the client)

**Seen** (run): `rules/one_name.py` refused two arguments that name one thing at every call of the
program's own, read or written; and said, without refusing, an argument of what is proved that is
not a name. Now it refuses a pair only where one of the two may be written (a reference or pointer
to what is not const, or the object of a method that is not const), and an argument of what is
proved that is not a name only beside something the call may write: the caller hands a name, a copy
where it may be the same. `test_prooc.py`: two cases that refused a pair only read now accept it, and
new ones (a pair only read in code not proved, accepted; not a name beside the object written,
refused), each seen to fail with the rule as it was.

**Why it is sound:** a proof models what a method reads as values; two reads of one thing are two
equal values, and nothing changes under either name while the method runs. What a proof cannot
take is a write seen by a second name, and that is still refused.

**Changed:** `rules/one_name.py`, `lint.py` (its summary of the rule; "not judged" is no longer
said), the README's *What is trusted* and *one name*, `docs/STRONG_DOMAINS.md` SHAPE-E.

## 2026-11-19 — a lint before the proofs: what a proof takes as given, looked for in the program

**Asked:** "do the reference rules hold up without changing code? (references are as-if single
threaded for the duration of the reference, distinct parameters are never aliases)", then "the lint
step is part of a full compile: c++ compile, lint, prove. add lint steps that simplify proving,
such as domain boundaries. in the end proofs should only need to work out the correctness of a
domain." (the client)

**Seen** (run): `prover/lint.py` refuses a program in which a call of what is proved is
handed one thing as two arguments, or its own object; in which a thread is started; or in which
code that is not proved takes a proved value's address, casts it, or puts it in a union.
`test_prooc.py` breaks a small program thirteen ways and sees each: nine refused or accepted as
they should be, three said and not refused (an argument that is not a name, a pair in code that is
not proved, a signal handler), one file that cannot be read. On a program of 143 files and 10,451
calls it took 48 s on two cores.

**Learned:** the first lint written for this, in a conversation, left out a method that hands its
own field to another of its own methods by reference, and so reported a program clean that has 26
such lines. The rule as the client said it ("distinct parameters are never aliases") is broken by
ordinary code wherever a method passes `*this` or a field of its own along. The lint first
refused only at calls of what is proved and said the rest. The client then had that program
changed ("go ahead and migrate away"): 36 lines went, by taking a parameter by value, or by giving
a class's logic an `Edge` that stands beside it in place of the class itself. So the lint now
refuses at every call of the program's own, and says only a pair handed to the system's.

**Not shown:** one thing under two names; a reference into a container that grows; a `memset` of a
struct that holds a proved value; that a signal handler touches nothing proved.

**Changed:** `lint.py`; `prove.sh` has `READ_ONLY=1`, so the rules run before anything is proved;
the README's *What is trusted* says which of its lines are now looked for.

## 2026-11-18 — the spike carries loops: the tree's rounds are the model's, by induction

- **What was asked:** "go for it: loops" (the client, 2026-11-18). It was the risk named before
  the first spike: whether the kernel can be shown, with nobody writing the proof, that the
  interpreter's loop and the generator's are the same.
- **What was built:** `Cxx.lean` has a local with a first value, `for`, `while` and the end of a
  block (its locals are gone); a loop runs for at most `fuel` rounds, as the model's does.
  `spike-tree/Climb.hpp` is the smallest class with loops (a `for` with a local of its own, a
  `while` over a parameter with a local that outlives it and a `return` after). For each loop
  `tree.py` writes a lemma, "for any number of rounds, the tree's are the model's", and its proof:
  induction on the number, then one round compared as a method with no loop is. The method's own
  theorem uses the lemma and takes the loop whole.
- **Seen** (run, `spike-tree/red.sh`, about a minute): Climb's 14 theorems are accepted in 1.2 s,
  Gauge's 12 still are; the second checker accepts them; the standard axioms and no other. 18
  breaks, each refused at the theorem that is there for it. In loops: the generator's round
  stepping by 2, going one round too far, forgetting a statement, giving a loop no rounds, and
  returning the wrong local after it; the copier's step, condition, a local's type and a dropped
  statement.
- **Kind:** the K1 that decided the approach, answered: yes, for loops of this kind.
- **What it took:** two things were found on the way. A loop must be taken whole: if the tactic
  opens `exec` everywhere it opens the rounds inside the loop too, and the lemma no longer
  matches; so `exec` is given to it one kind of statement at a time, and each loop's own rule
  comes from its class's file. And the lemma is said of the fields one by one, not of the object:
  Lean does not see `me.total + i` as a field of some object.
- **Not shown:** `break` and `continue`; a loop inside a loop; two loops in one method; a `return`
  inside a loop; arrays, views and calls; class templates. The proof's last step knows one thing
  about conditions (that `¬ (a < b)` is `b ≤ a`): other shapes of condition may need more. The
  shape of the model's loop is read from the model's text by pattern: a model written another
  way is refused, not misread. That a local which is out of scope is out of the model's loop too
  was true here and is not checked in general.
- **Cost:** half a day more. `Cxx.lean` is 262 lines, `tree.py` 257.
- **Changed:** `spike-tree/` only.

## 2026-11-18 — a spike: the generator's reading checked by the kernel, on Gauge

- **What was asked:** "prove the prover." Then, of the plan to stop the generator saying what C++
  means: "go for it: the spike on Gauge" (the client, 2026-11-18).
- **The question:** `prooc.py` (1,939 lines) writes each method's meaning as Lean text, and all
  that is owed is derived through it; it is tested by comparison and proved by nothing. Can the
  meaning be said once, in Lean, and the kernel be asked on every run that the generator's model
  is that meaning of the method's own words?
- **What was built** (`prover/spike-tree/`, a spike, not wired into `prove.sh`):
  `Cxx.lean` (199 lines): the subset Gauge needs as a tree, and `exec`, what a tree means.
  `tree.py` (175 lines): copies each method out of the compiler's reading as a tree. It gives no
  meaning to an operator and resolves no name. For each method it writes two theorems:
  `M_text`, that the tree written back as words is the method's body, word for word, against the
  compiler's own tokens; and `M_agrees`, that `exec` of the tree is the model `prooc.py` wrote.
- **Seen** (run, `spike-tree/red.sh`): for Gauge's constructor, four methods and invariant, the
  kernel accepts all 12 theorems in 0.75 s, by one tactic the same for each (`cxx_agree`) and
  `rfl`; `leanchecker` accepts them; they rest on the three standard axioms and nothing else.
  Nine breaks, each refused where it should be: the generator's model wrong four ways (`>=` for
  `>`, an assignment forgotten, a wrong literal, a weaker invariant) fails `_agrees`; the copier's
  tree wrong three ways in its words (an operator, two names swapped, a statement dropped) fails
  `_text`; wrong two ways in what has no word (a conversion to the wrong width, a conversion left
  out) fails `_agrees`.
- **Kind:** K1, answered for the smallest class: yes.
- **What is trusted after this, for Gauge:** `Cxx.lean`, 199 lines read by a person (someone has
  to say what C++ means); the compiler's tokens and its implicit conversions (`tree.py` takes a
  conversion from the compiler's tree: it has no word to be checked against); Lean. Not
  `prooc.py`'s translation, and not `tree.py`'s copying of words.
- **Not shown** (each a K1 or K2 for the next step): loops (the model has fuel; whether `simp`
  shows two recursions the same is the open risk named before the spike); arrays and views, where
  "undefined" must be said by `exec`; calls; class templates; that one wrong reading shared by
  both programs, in something with no word, would be caught (both read the same compiler's tree);
  that the generator's refusals (a public field, a pointer) are right: they are not meaning, and
  are not touched by this. A literal is decimal only. What is owed (`COwed.lean`) is still written
  by `prooc.py`: its statements are short and read by a person, but nothing checks them.
- **Cost:** half a day. Per class it would add under a second.
- **Changed:** nothing in the generator. `spike-tree/` holds the spike; whether to build on it is
  the owner's (the estimate stands: one to three weeks for the whole subset, loops the risk).

## 2026-11-18 — `bounded_checked`, and the rule for code that is not proved

- **What was asked:** "add bounded_checked -- this allows ingress into a bounded domain -> but
  creates runtime fails, an unchecked domain can only used _checked versions, a compile-time
  checked domain does not." And of who enforces it: "the compiler with the prover can. that is
  the new 'compile' step." (the client, 2026-11-18)
- **What was done:** `bounded_checked_of` (made from any number, tests, says `ok`; its number
  expects `ok`), proved once like `bounded_of`; `Tank::fill_checked`, proved to ask before it
  takes; `ingress.py`, which refuses a program whose unproved code makes a value whose constructor
  says `pre`, or calls a method that does.
- **Seen** (run): `sample/strong/outside.h`, not proved, hands `Tank::fill_checked` a
  `LevelChecked`: accepted. Making a `Level` itself: refused, with the line. Asking a checked
  number for its number: refused. `fill_checked` without its `ok` test: Tank's proof fails. The
  checked type's test without its lower bound: its own proof fails.
- **Kind:** K1; and one K4 chosen: the rule reads words, not meanings. A compiler pass would read
  meanings, and needs the whole program to compile where the prover runs.
- **A failure when the program runs ends the process** (the client, later that day: "a failed
  run-time check is a process kill with a single caller stack trace (who called this) --- not a
  catchable exception."). The agent had first made it an answer (`false`), since what comes in is
  from anyone; that was undone. `STRONG_CHECK( condition, from )` tests, says the caller's file
  and line (the compiler's `__builtin_FILE` and `__builtin_LINE`, as a default argument; g++ 12
  and 16 seen) and aborts. The checked type lost its `ok`: one that exists is within its bounds.
  What it asks of code that is not proved: to hand over only what it has itself made right.
- **And where it stands** ("strong domains are in the Strong namespace and the src/strong/...
  strong domains may not call any _checked abi", the client, the same day): `ingress.py`, given
  `STRONG=dir`, refuses a proved class outside that directory or namespace, and anything with a
  body inside it that is not proved; `prooc.py` refuses a proved method, not itself a `_checked`
  way in, that takes, makes or calls a `_checked`. Each seen refused. Suite: 49 refusals, 37 ways
  to be wrong, 10 as-is, 4 cases of the rule, PASS.
- **And by what name** ("weak domains can only call _checked versions, even if those versions
  cannot fail", the client, the same day): `ingress.py` refuses a call from code that is not
  proved to a proved function or method by any name that does not end `_checked`, and lists every
  use of one that does: all the places the two kinds of code meet. Seen refused; suite PASS (49
  refusals, 37 ways to be wrong, 10 as-is, 4 cases of the rule).
- **One K2 on the way:** inside a macro's argument the words of an operator are not where the
  library says the expression is; the generator now asks the library for the operator itself.
- **Changed:** `ingress.py` (new), `prooc.py` (`return method( ... )`; a `bool` field of a class
  template first given a condition; `given` is a word of Lean's), the samples, claims and tests.

## 2026-11-18 — `bounded<a, b, type>`: a class template proved once, of every type and bounds

- **What was asked:** "bounded<a,b,type> fixes all integer types." "go for it: bounded, proved once
  for every a and b. i think do this for uint,int,float,double --- the implied constraint on
  float/double is they are 'normal' (not nan, pm infity). this fixes the bottle." And of the
  bounds: "i think it would be [a,b]" (the client, 2026-11-18).
- **What was done:** `prooc.py` reads a class template of one type and values of that type as it
  is written. Its model is a Lean function of the type (anything with a `≤` that can be decided)
  and of the values, and each statement owed is of all of them.
- **Seen** (run): `bounded_of` (`sample/strong/bounded.h`) is proved in 30 lines that never ask
  what `≤` is: the constructor's precondition and the invariant are the same words. The model and
  the C++ agree on 8,004 lines at `uint64_t`, `int64_t`, `double` and `float`, infinities and
  not-a-number among what was tried. `Tank` takes a `bounded<0, 100, uint32_t>` and indexes 101
  places by it with no test, and makes one from `n % 101`: proved; from `n`: Tank's proof fails and
  the template's does not; a bound of -1 at an unsigned type: the compiler refuses it. Suite: 47
  refusals, 35 ways to be wrong, 10 as-is, PASS.
- **Kind:** K1, answered by building it.
- **What it means for a type like Percent:** no class and no proof of its own. The bounds are in the
  type's name, the compiler keeps them apart, and the one thing left to prove is at each place a
  number is made into one.
- **Not shown:** a class that uses the template at `int64_t`, `double` or `float`: the generator
  reads ordinary classes with unsigned numbers only, so `Bottle` (a `double` volume from 0 to its
  capacity, where "NaN is outside the contract", REQ10) is not yet read. That within finite bounds
  means finite and a number is IEEE 754's, tried and not proved. The capacity of a bottle is not
  known when it is compiled: a bound that is a value of the object is a precondition, not this type.
- **Changed:** `prooc.py` (`GenT`, `Klass.generic`, `emit_owed` written again, `needed_text`, the
  four-type comparison), `prove.sh` (C++20; `needs`), `test_prooc.py`, the two samples and claims.

## 2026-11-18 — what a caller owes, said by `pre()`, and owed by the caller

- **What was asked:** "the burden of proof moves to the caller." "contracts are proven at compile
  time - they can be ignored at run time." (the client, 2026-11-18)
- **What was done:** `prooc.py` reads C++26's `pre( condition )` on a method or a constructor. The
  method's model has no result where the condition is false, and what is owed of the method is
  owed given it. Nothing new is owed of a caller: its model calls the callee's, so its own "no
  memory error" cannot be proved unless it keeps the condition. A value of another class may be
  made inside a method.
- **Seen** (run): `sample/stats/grade.h`. `Score( raw ) pre( raw <= MOST )` tests nothing;
  `Board::mark_number` makes one from `n % 101` and is proved; with `Score s( n )` Board's proof
  fails and Score's does not. `Shelf::at( i ) pre( i < used )`; `first` calls `at( 0 )` only where
  `used` is not 0, and without that test its proof fails. A precondition that says too little for
  its own method (`i <= used`), or less than the invariant needs, fails that method's own proof.
  Suite: 43 refusals, 31 ways to be wrong, 9 as-is, PASS.
- **Kind:** K1, answered by building it. One K2 on the way: the library that reads C++ here
  (libclang 18, from Python) shows nothing of a `pre(...)`, however it is disguised (as `noexcept`
  of the condition, or as an attribute): the condition is in no part of the tree it hands over.
- **Cost:** the condition is read from a second text, `gen/C.read.hpp`: the class's own, with each
  condition written again at the head of its method's body. That is one more thing trusted (the
  README says which), and the first place where what is read is not, character for character,
  what is compiled.
- **Not shown:** a precondition that reads an array or calls; one kept across classes other than a
  constructor's; that g++ 16 reads the same condition the same way (it compiles `pre`, and the
  comparison here is compiled with `pre` as a macro instead).
- **Changed:** `prooc.py` (`with_pre`, `pre_def`), `prove.sh` (the read text in the bundle),
  `test_prooc.py`, the sample and its three claims files, the README.

## 2026-11-18 — what a caller owes, said by a type and proved

- **What was asked:** "can't that be part of the type? it doesn't have to be checked; it just has
  to be proven." (the client, 2026-11-18), of a method that was right only for numbers below a
  bound its caller happened to keep.
- **What was done:** a parameter may be a value of another class read here, and a constructor may
  take arguments. What is owed of the method assumes that class's invariant of the value; that
  class's own proof shows its constructor establishes it, whatever it is given.
- **Seen:** `Percent` (at most 100, made by a remainder) and `Dial`, which indexes 101 places by
  one with no test (`sample/stats/dial.h`). Both proved. A constructor that lets 101 through fails
  `Percent`'s proof; a `Percent` that says "at most 101" is proved, and `Dial`'s proof fails; a
  `Dial` of 100 places fails. A class named before the type it uses is refused.
- **Trusted, as before:** that nothing reaches a value's bytes past `private` (a cast, a stray
  write). That is what makes "only its constructor makes one" true.
- **What it changed:** the subset in the README; 40 refusals and 26 ways to be wrong.

## 2026-11-18 — a pointer and its length, and a function that is not a method

- **What was asked:** the next piece after reading a class where it stands: most code that reads
  bytes takes `const char* data, size_t len`, and much of it is not a method.
- **What was done:** a pointer to const bytes with an unsigned 64-bit parameter next after it is a
  view, the same one `Bytes` is in the model: `p[i]` is a read, owed to be below the length. Signed
  bytes are read through a `const unsigned char*` local made once from the parameter. A function
  is read as a class with no state.
- **Seen:** `frame_begins` (a function over `const char*`) and `Checksum` (a method) in
  `sample/wire/frame.h` are proved where they stand; each fails with its bound off by one.
- **Not shown, and trusted:** that the pointer does point to that many bytes. Nothing in the
  callee can show it.
- **Limits met:** a function gives back one number: no reference parameter, so a function that
  fills a struct is not read. A class named `Sum` clashed with Lean's own `Sum`.
- **What it changed:** the subset in the README; 38 refusals and 22 ways to be wrong.

## 2026-11-18 — a class is read where it stands: no model written by hand

- **What was asked:** "the goal is the generator can generate the model --- ow the model must be
  audited each time as well." (the client, 2026-11-18). A class of another program had been
  written again in the subset, by hand, statement for statement. That second text is trusted
  exactly as the claims are not.
- **What was done:** `prove.sh` reads `from/C`, a path under `SUBJECT`, and the generator takes the
  class's own text from that file. To read ordinary C++ as it is written it learned: calls to the
  class's own methods, private ones among them; `bool`; `/` and `%`; `static const` numbers; an
  initializer list; `+=` and its kin, `++`; `memset` of a whole array. A class that cannot be
  changed may say no invariant.
- **Seen:** `Histogram` (`sample/stats/histogram.h`, a file that does not compile alone, with
  another class and a global beside it) is proved, 10 statements, and three broken versions fail.
  The four earlier examples generate the same text as before, character for character. Writing
  the sample, the proof refused it once: `count / (total / parts + 1)` divides by zero when
  `total` is 2^32-1 and `parts` is 1.
- **Not shown:** that a class means alone what it means in its file (README). A function that is
  not a method, and a pointer with a length, are not read: most parsers are written that way.
- **What it changed:** the subset and "Another program's classes" in the README; 33 refusals and
  20 ways to be wrong in the suite.

## 2026-11-18 — a shift by an amount known only when it runs

- **What was asked:** a class from another project that keeps a set of bits in words, and tests and
  sets one by `word >> (n & 63)`. The generator refused it: only a shift by a literal was read.
- **What was done:** such a shift is now read, as `Prooc.shl` and `Prooc.shr`: `none` at the width
  or more, where C++ leaves it undefined. So what is owed of a method includes that every shift is
  defined, with no new kind of statement. A signed amount is refused, and so is such a shift in
  the invariant. `Bits` is this repository's example; with `n & 127` its proof fails (seen).
- **What it changed:** the subset (README); 30 refusals and 17 ways to be wrong in the suite.

## 2026-11-18 — the spike: what is owed came from the C++ alone, and the proofs became hints nobody trusts

**What we expected.** That the spike already kept the statements (generated) apart from the proofs
(by hand), so that an agent could write proofs and a person need read only the statements.

**What happened.** It did not, in two places, and both were found by asking what a claims file
written to cheat could do, rather than by any test:

- **The invariant was in the claims.** The file nobody was to trust said what every statement was
  about. It is now the class's own `bool invariant() const`, read by the generator, and compared
  with the C++'s own answer after every call of the comparison.
- **The generated statements imported the claims,** and took proofs "by name". So the claims'
  notations, instances and macros were in force while the statements were read: a claims file
  could change what they meant, or what `#print axioms` printed. Now what is owed is one generated
  statement, `C.Owed`, in a file that imports nothing written by hand, and it is compiled first.

With the claims untrusted, three more ways to cheat had to be closed. Each is a case in
`test_prooc.py`, seen refused:

- `native_decide`, and `bv_decide` which uses it, trust compiled code, and a claims file can swap
  compiled code for its own. The audit allows only the three standard axioms. The STUN parser's two
  lemmas by `bv_decide` were proved again without it: 40 lines for 2.
- A claims file can switch Lean's kernel off (`debug.skipKernelTC`) and add a theorem named `owed`,
  of the right statement, with no proof of it. It compiled, and the audit passed it. `leanchecker`, which ships
  with Lean, has the kernel check the compiled file again, and refused it.
- Lean runs a claims file's commands while it checks it, so one could write over the compiled
  statement it is checked against. `prove.sh` compares those files before and after. It does not
  stop a claims file doing anything else to the machine.

A loop's bound stopped being part of any statement: what is owed is "for some number of rounds
there is a result", and the number is a hint.

**What changed.** `prover/`: `prooc.py` (reads `invariant()`, writes `COwed.lean`, no
`CCheck.lean`), `Audit.lean` (new), `prove.sh`, the three models and their claims, `test_prooc.py`
(29 refusals, and ways to be wrong in the C++, in the claims, and in the generator), `README.md`. On the branch
`explore/proof-compiler` only. Not changed: the generator's reading of the C++ is still tested, not
proven, and is now the largest thing trusted; calls between methods are still refused, so "it makes
correct calls" is not yet something the generator can derive.

Afterwards the STUN parser's model, proofs and inputs were taken out of this repository, since they
are written from another project's code: `prove.sh` takes a `DOMAIN` directory, and they are kept
in a private project that has this one as a subproject. `Zeros`, a loop over a byte view, was added
here so that loops and the view are still proved and seen red in this repository's own suite.

## 2026-11-17 — the spike, with loops and a byte view: a STUN parser proved

- **What was asked:** "add loops and a byte view, try the STUN parser" (the client, 2026-11-17), after
  the entry below. On the branch `explore/proof-compiler`, not pushed.
- **What happened:** `prooc.py` now reads `while` and `for` (with `break` and `continue`), a `Bytes`
  parameter (a pointer and a length, read by `at()` and `size()`), shifts, and `&&` and `||` whose
  right side reads memory. `model/StunAnswer.hpp` is the logic of a real parser of STUN answers, 137
  lines, with one loop over attributes and four loops inside it. Lean 4.36 checks, for every
  sequence of bytes of any length, that `parse` ends, reads and writes nothing out of bounds, and
  never keeps an IPv6 address of one link alone. 376 lines of claims and proofs, 9 seconds.
- **It is the parser it was written from, as far as tests say:** the original function, the class,
  and the Lean model print the same on 15,500 seeded calls and on the original's fuzzing corpus.
- **Seen red:** the bounds test on an attribute's length removed; 4 bytes taken for 20; 17 bytes
  copied into 16; a loop that does not move on; `fd80` tested where `fe80` is meant. Each fails
  the proof it should. 25 refusals; `test_prooc.py`, about 90 seconds.
- **What it took, in order:**
  1. *A loop needs a number.* It became a function that gives `none` when a stated number of
     rounds is not enough; the claims name the number, and one theorem then says the C++ ends and
     is safe. Proofs about a loop are by induction on the rounds left, with the loop's invariant
     written by hand.
  2. *One function was too large to reason about.* Lean's simplifier ran out of time on the round
     of the outer loop (about 40 reads, 8 paths). The generator now makes a function of each
     branch of more than one statement, and a loop hands back only what it changes. After that,
     each piece's proof takes under a second. **This is the finding:** what is generated must be
     shaped for the proof, in small pieces with a lemma each; a model that only means the right
     thing is not enough.
  3. *Values need names.* Proofs had to name what the simplifier had spread through the goal (an
     attribute's size, read from two bytes), by writing the term out. That is the brittle part:
     a change in the C++ changes the terms.
- **What it does not show:** as the entry below; and here, that the class is the original parser
  (tested, not proven), IPv4 in IPv6's form (tested), anything of the port. Two lemmas rest on
  `bv_decide`, which trusts Lean's compiled code as well as its kernel.
- **Not to be pushed as it is:** `model/StunAnswer.hpp`, its claims and its script are written from
  a private project's code, under its licence. This repository is public and states no licence.
  They belong in that project; the generator and `Gauge` and `Tally` are this one's.
- **Kind:** K1, answered: loops and a byte view took a day of an agent's work, not months, for one
  parser. What is still K1: calls between methods (so that a proof can be cut where the C++ is),
  and how the proofs wear when the C++ changes.
- **Changed:** nothing in the requirements or the queue.

## 2026-11-17 — a spike: a C++ class read into Lean, and what must be proven of it

- **What was asked:** whether a domain can be *proven to be applied*, so that reasoning is about the
  domain and its boundary and not the program; and whether a generator could write "what needs to
  be proven", for something like Lean, and break on any break of the boundary (the client,
  2026-11-17: "try the spike, be flexible"). Not a requirement yet; on the branch
  `explore/proof-compiler`, in `prover/`.
- **What happened:** it works for two small classes. `prooc.py` (libclang, about 590 lines) reads
  `Gauge` (a `SizedBottle` of whole numbers) and `Tally` (which indexes an array), refuses a class
  whose state could be reached from outside, and writes each method as a Lean function that gives
  `none` for a read or write outside an array. It also writes the statements owed: every method is
  safe from any state satisfying the invariant, and keeps it. The invariant and the proofs are
  written by hand in `claims/`; Lean 4.36 checks all 18 in under 3 seconds, with no bound on history
  and no packages, resting on Lean's three standard axioms. The model and the C++ agree on 2,000
  seeded calls each.
- **Seen red** (`test_prooc.py`): 20 refusals (a public field, a friend, a pointer out, a global, a
  field left unassigned, signed arithmetic, ...). The C++ losing a clamp, indexing with three bits
  for two, or dropping a bounds test: the proof fails. A proof replaced by `sorry`, removed, or
  proved of something weaker: what is owed does not compile. The generator made to translate
  wrongly: the proofs still pass and the comparison with the C++ fails.
- **What it does not show:**
  - *The model is the C++.* Tested by the comparison, not proven.
  - *The invariant is the right one.* `Inv := ... ∨ True` is proved as readily. The reader must read
    the invariant and the claims; the tool cannot judge them.
  - *Nothing else reaches the state.* `private` is the compiler's rule: a memory error elsewhere in
    the program, or a cast of the object, goes past it. Each domain proven free of memory errors
    closes this only when every domain in the process is.
  - *Loops, calls, byte views, bases, `virtual`.* All refused. A loop needs a written reason it ends
    and its own invariant; not tried.
- **What it cost to write the proofs:** `Gauge`'s ten went through nearly as first written.
  `Tally`'s eight took four rounds, none about the mathematics: Lean's simplifier rewrote the index
  into a form the proof had to match, and a primitive defined with a dependent `if` could not be
  generalized over until it was given two lemmas (`Prooc.get_of_lt`, `set_of_lt`). So the primitives
  must be designed to be reasoned about, with lemmas, and proofs should name them, not unfold them.
- **Against the model checker (`proof/`):** CBMC cannot read C++ at all, and needs a bound or a
  hand-written inductive harness; but it reads real C with no model to trust, and finds
  counterexamples by itself. Here the claims are a page a person reads and the history has no bound,
  but a failed proof says only that it failed.
- **Kind:** K1 — a question, answered for the smallest case; the loops are still K1.
- **Changed:** nothing in the requirements or the queue. If it is wanted: a queue item for loops and
  a byte view, which is what a real parser needs, would say whether this is weeks or months.

