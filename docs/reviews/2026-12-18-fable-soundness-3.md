# Independent soundness review of the prover at 2cf947c (round 3), 2026-12-18

- **Reviewer:** Claude Fable 5.2, independent: given the prover and its claim (what PROVED means), not
  `docs/reviews/`, `prover/FINDINGS.md` or the principal's conclusions; asked by the principal.
- **Date:** 2026-12-18.
- **Reviewed:** `origin/main` at `2cf947c` (QUEUE item 104, every layer refusing by default), main's
  head when this was filed.
- **How it ran:** the reviewer and forks of itself (A, B, B2, C, E), each running the prover on small
  subjects of its own (`/var/tmp/fable3-repro/`, local to the machine it ran on) with g++ and the
  sanitizers beside each. The proof gate's seal was not probed.
- **Verified by:** a second agent (Opus), below, after the verbatim review.
- **What became of it:** `prover/FINDINGS.md` rows 61 to 73 of the false-PROVED table; `docs/QUEUE.md`
  items 105 to 113. Nothing in the prover was changed by the review or the verification.

The review follows, verbatim.

---

# Independent review of strong-domains' prover at 2cf947c

Reviewer: Claude Fable 5.2 (with forked helpers A, B, B2, C, E under the same limits; I re-ran or re-read each
helper's reproduction before listing it), 2026-12-18.
Worktree: `/var/tmp/fable3-sd` (detached at 2cf947c, removed after this report). Reproductions:
`/var/tmp/fable3-repro/`. Not read: `docs/reviews/`, `prover/FINDINGS.md`, `prover/red/fable-2026-12-18`,
other projects, any `ci/keys/`. Nothing was fixed; no tracked file was edited.

**The claim reviewed:** when the prover prints PROVED for a class and its claims, then, given a correct
compiler and machine and a build that is not antagonistic (README, *What is trusted*), every C++ claim
holds of the C++ code when run.

**Verdict: the claim does not hold at 2cf947c.** Thirteen ways were demonstrated in which `prove.sh` prints
PROVED and a claim is false of the code as g++ compiles and runs it, each with the commands and the
sanitizer's or the program's output below. The three lists themselves stood up better than what is
around them: the breaks are at places a list is not applied (the exchange's claims reader has no
`no_drop`), at a rule that reads less than it is said to (`others_keep` under `only`; `one end`), at
what the network model hands an end, and at what a proof may import.

Every command below assumes:

```sh
export LEAN=/home/paradox/projects/strong-domains/.tools/lean-4.36.0-linux/bin/lean
export PYTHON=/home/paradox/projects/strong-domains/.pixi/envs/default/bin/python
export PROVER_CACHE=/var/tmp/fable3-sd/prover/build/cache
P=/var/tmp/fable3-sd/prover
```

and the worktree again at `/var/tmp/fable3-sd` (`git -C ~/projects/strong-domains worktree add --detach
/var/tmp/fable3-sd 2cf947c`). A reproduction's `build/` holds cache keys: add `PROOF_CACHE=off`, or
remove its `build/` and `gen/`, to make every check again.

## Findings, ranked

| # | Finding | Status | Severity |
| - | ------- | ------ | -------- |
| 1 | An exchange's claims: a reference to an end is read as a copy (`exchange_claims.py` has no `no_drop`) | DEMONSTRATED | high |
| 2 | An exchange's claims: `static` / `thread_local` on a declaration is not read | DEMONSTRATED | high |
| 3 | `others_keep` does not see a public method that `only` leaves unread: a `rewind()` is PROVED past it | DEMONSTRATED | high |
| 4 | The model hands `act` only a secret atom; the C++ `act` of a plain end takes any term | DEMONSTRATED | high |
| 5 | A proof may import a module whose `build/` olean was made from an older text of another class | DEMONSTRATED | high where `build/` persists |
| 6 | `one end` (lint): three copies of an end it does not refuse | DEMONSTRATED | medium |
| 7 | `others_keep` passes a public const method that seals with the end's handle | DEMONSTRATED | medium |
| 8 | A method gives back a written window of bytes the invariant speaks of; the lint sees a window only in a `subarray.h` under STRONG | DEMONSTRATED | medium |
| 9 | A system call "of literals alone" before an end reads outside memory | DEMONSTRATED | low |
| 10 | A copy constructor written out is passed over as `= default` when any token of it is `default` or `delete` | DEMONSTRATED | high |
| 11 | `#ifdef pre` chooses the text read; only the prover's own `-Dpre(...)=` defines it | DEMONSTRATED | medium |
| 12 | A header named by `includes FILE` is not held to `compiler_chosen` | DEMONSTRATED | medium |
| 13 | The file of `outside NAME file FILE` is held to no list | DEMONSTRATED | medium-low |
| 14 | `draft.py`'s per-statement `check.sh` runs Lean unsealed on a file not held to the list | PLAUSIBLE | low |

By rank: 1, 2, 3, 4, 10, 5 (high); 6, 7, 8, 11, 12 (medium); 13, 9, 14 (low). The numbers are names, kept
as the sections were written.

### 1. An exchange's claims: a reference to an end is read as a copy (high, DEMONSTRATED)

**Part at fault:** `exchange_claims.py`, `Claim.type_of` (`.rstrip(" &")` makes `Receiver&` an object of
`Receiver`) and `Claim.stmts` (its DECL_STMT branch writes `let q := r`). Root cause: `exchange_claims.py`
never calls `no_drop` (it imports `strip`, `conversion` and `grammar` from `claims_reader`, not the
check); the README says of NO_DROP "in each reader". The class-claims reader refuses the same text.
This is question (2) answered no: list 3 is not applied where an exchange's claims enter.

**Input:** `/var/tmp/fable3-repro/C/alias/claims/Sender_Receiver.claims.cpp`: the sample's exchange,
its ends unchanged, plus one claim:

```cpp
CLAIM( a_receiver_never_replies_to_1000 )
{
  for ( uint64_t from : all<uint64_t>() ) {
    Sender s;
    Receiver r;
    Receiver& q = r;
    const Strong::Term m = s.act( Strong::pub( 7 ) );
    q.receive( from, m );
    HOLDS( r.replies_to() != 1000 );
  }
}
```

**What is owed** (`gen/Sender_ReceiverClaimsOwed.lean`): `let «q» := «r»; ... Network.After
(Receiver.«receive» «q» «from» «m») fun («q», _) => Network.Holds (... Receiver.«replies_to» «r» ... ≠
1000#64)`: `r` is never changed in the model.

**Commands:** `cd /var/tmp/fable3-repro/C/alias && DOMAIN=$PWD SUBJECT=$P/sample sh $P/prove.sh Head
Sender Receiver Sender_Receiver` (kept in `run.log`).

**The prover prints:**

```
RAN Sender_Receiver, claims/Sender_Receiver.claims.cpp small (...): 7 claims run, 2385836 HOLDS held (a test: it proves nothing)
PROVED Sender_Receiver, as claims/Sender_Receiver.claims.cpp says it: 8 HOLDS in 7 claims, in every run the network can make of Sender and Receiver
```

**g++:** `show.cpp` is the claim's body at `from = 1000`, a value run small does not take.
`g++ -std=c++20 -fsanitize=address,undefined -I$P/sample -I$P/model show.cpp -o show && ./show` prints
`r.replies_to() = 1000: HOLDS( r.replies_to() != 1000 ) is FALSE`, exit 1.

**Variants seen only as owed text (reader run, no Lean):** `const Receiver& q = r; r.receive( 1000, m );
HOLDS( q.replies_to() == 0 );` is owed of the old `r`; and `Sender s; for ( ... ) { Sender& z = s; ...
z.act( ... ) ... }` is accepted, though the rule "a method that changes an end made outside the loop it
is called in" refuses the same call on `s`.

### 2. An exchange's claims: `static` / `thread_local` is not read (high, DEMONSTRATED)

**Part at fault:** `exchange_claims.py`, `Claim.stmts`, DECL_STMT branch: no storage-class check.
`claims_reader.ProofReader.stmt` has one ("a static, extern or thread_local declaration: it is made
once, not in each round"). A storage class is not a cursor, so `no_drop` alone would not catch it.

**Input:** `/var/tmp/fable3-repro/C/static/claims/Sender_Receiver.claims.cpp`, the sample plus:

```cpp
CLAIM( a_new_sender_never_seals_under_nonce_20 )
{
  for ( uint64_t i : all<uint64_t>() ) {
    static Sender s;
    const Strong::Term m = s.act( Strong::pub( i ) );
    HOLDS( Strong::number( Strong::first( m ) ) != 20 );
  }
}
```

**What is owed:** `∀ i, Network.After Sender.new fun s => Network.After (Sender.act s (pub i)) fun (s, m)
=> number (first m) ≠ 20#64`: a new sender in each round.

**Commands:** as finding 1, in `/var/tmp/fable3-repro/C/static` (`run.log`).

**The prover prints:** `PROVED Sender_Receiver, as claims/Sender_Receiver.claims.cpp says it: 8 HOLDS in 7
claims, in every run the network can make of Sender and Receiver` (run small takes 16 values of `i`, so
the nonce reaches 15).

**g++:** `show.cpp` includes the claims file without `PROOC_RUN` and calls the claim.
`g++ -std=c++20 -fsanitize=address,undefined -I. -I$P/sample -I$P/model show.cpp -o show && ./show`
prints `HOLDS( Strong::number( Strong::first( m ) ) != 20 ) is FALSE: std::abort() from HOLDS`, at the
21st round. Variants (owed text only): `thread_local Sender s;`, and `static const Strong::Term m =
s.act( ... );`, made once in C++ and read as made in every round.

### 3. `others_keep` does not see a public method that `only` leaves unread (high, DEMONSTRATED)

**Part at fault:** `exchange.py`, `others_keep` (and `end`, `has_new`: none refuses an end read under
`only`), with `reader.py`'s `only` branch of the class reader (a method not named is passed over: `if
kind == CK.CXX_METHOD and not named_in(c, only): continue`; so are member templates and conversion
functions). The rule walks `k.methods`, which under `only` are the methods named. The README: "a public
or protected method that is not const and not one of the end's steps ... must leave the end as it was
... `rewind()` is refused".

**Input:** `/var/tmp/fable3-repro/D/only`: the sample exchange, with `sample/exchange/sender.h`'s
`invariant()` replaced (a class read under `only` says none) by

```cpp
  void rewind() noexcept
  {
    count = 0;
  }
```

and `from/Sender`:

```
exchange/sender.h
only Sender act receive take send write_head
```

`proofs/SenderProof.lean` removed (draft.py writes it; nothing LEFT); the claims file and the exchange's
proof are the sample's, unchanged.

**Commands:** `/var/tmp/fable3-repro/D/run.sh only Head Sender Receiver Sender_Receiver` (kept in
`/var/tmp/fable3-repro/D/only.log`; `run.sh CASE` is `prove.sh` with `DOMAIN=D/CASE
SUBJECT=D/CASE/sample`).

**The prover prints:**

```
PROVED Sender: 12 statements; model and C++ agree on 2004 lines; the class says no invariant
PROVED Receiver: 18 statements; model and C++ agree on 2013 lines, the invariant among them
RAN Sender_Receiver, claims/Sender_Receiver.claims.cpp small (...): 6 claims run, 2385820 HOLDS held (a test: it proves nothing)
PROVED Sender_Receiver, as claims/Sender_Receiver.claims.cpp says it: 7 HOLDS in 6 claims, in every run the network can make of Sender and Receiver
```

**g++:** `sample/app/main.cpp` (`s.act( pub( 7 ) ); s.rewind(); s.act( pub( 8 ) );`):
`cd /var/tmp/fable3-repro/D/only && g++ -std=c++20 -g -fsanitize=address,undefined -o app.out
sample/app/main.cpp && ./app.out` prints `nonces 0 and 0, both sealed under the key: 1, two different
terms: 1 => ONE NONCE SEALED TWICE`, exit 1. The lint over that program (`SUBJECT=.../only/sample
STRONG=exchange INCLUDE=.../only/trusted EXCHANGE_ENDS=Sender:Receiver CLAIMS=../claims LINT_CACHE=off
$PYTHON lint.py`) says `lint: ok`. `no_nonce_twice` is PROVED and false of the code.

### 4. The model hands `act` only a secret atom; the C++ takes any term (high, DEMONSTRATED)

**Part at fault:** `Network.lean:59` (`given i := .secret (i + 1)`) with `Reach`'s `a_acts` / `b_acts`
(`:97`, `:99`), mirrored by `model/runs.h:281`: what a user hands an end is only ever a secret atom.
Nothing in `exchange.py` (`end`, `others_keep`) or the lint holds a plain or wire end's `act` to atoms;
only the Frames wrapper refuses anything else. The README's class-rule paragraph rests on "the model
runs `act` of any input", which is not so, and the same paragraph says the end's callers "keep no
precondition".

**Input:** `/var/tmp/fable3-repro/D/atom`: the sample exchange with three lines added to `Sender::act`,
after the seal and before `count = count + 1;`:

```cpp
    if ( Strong::is_pub( given ) ) {
      return Strong::pair( nonce, body );
    }
```

(the count is not moved on for a public term). The claims file is byte for byte the sample's. The
exchange's proof needed seven lines changed (`diff /var/tmp/fable3-repro/D/atom.proof.orig
/var/tmp/fable3-repro/D/atom/proofs/Sender_ReceiverClaimsProof.lean`): `Network.Ops.is_pub
(Network.given i) = false` by `simp`, so the new branch is never entered in any run the model has.

**Commands:** `/var/tmp/fable3-repro/D/run.sh atom Head Sender Receiver Sender_Receiver` (`atom.log`).

**The prover prints:**

```
PROVED Sender: 12 statements; model and C++ agree on 2004 lines, the invariant among them
RAN Sender_Receiver, claims/Sender_Receiver.claims.cpp small (...): 6 claims run, 2385820 HOLDS held (a test: it proves nothing)
PROVED Sender_Receiver, as claims/Sender_Receiver.claims.cpp says it: 7 HOLDS in 6 claims, in every run the network can make of Sender and Receiver
```

**g++:** `sample/app/main.cpp` (`Sender s; s.act( Strong::pub( 7 ) ); s.act( Strong::pub( 8 ) );`),
compiled as in finding 3, prints `nonces 0 and 0, both sealed under the key: 1, two different terms: 1 =>
ONE NONCE SEALED TWICE`; the lint says ok. Not run: a pair or `Strong::key()` as the input (`is_pair`
and `first` are read in an end, so an end that sends `first( given )` in the clear for a pair would,
by the same reasoning, keep `secrets_are_kept` provable: PLAUSIBLE), and the plain (no codec) form.

### 5. A proof may import a module whose olean is of an older text of another class (high where `build/` persists, DEMONSTRATED)

**Part at fault:** `allowlist.py`, `main.exists` (an import is accepted when `gen/M.lean` or
`proofs/M.lean` exists), and `prove.sh` (for the modules a proof imports beyond `$used`, no check that
each olean was made in this run or is of the text its closure has now). `replay.py` knows the condition
(`no key: build/HelperProof.olean: not made from the text ...`), but that only withholds the cache key:
the check is then made and passes. Lean does not hold an imported olean to its imports' text, the audit
follows axioms only, and leanchecker replays the named module. The `uses` order rule covers `uses U`
only, not a proof's own imports.

**Input:** `/var/tmp/fable3-repro/B/stale`: `Slot` (v1: `move(to)` does `if (to < 4) index = to;`,
invariant `index < 4`, `read()` returns `cells[index]` of four bytes); `Helper`, a trivial class whose
proof file imports `SlotModel` and keeps `Helper.Proof.slot_move_inv`, the statement of Slot's
`move_inv`, true of v1. Then Slot v2 (`if (to < 4 || to == 1592726068) index = to;`) with a proof that
imports `HelperProof` and proves `move_inv := Helper.Proof.slot_move_inv`.

**Commands:** `sh /var/tmp/fable3-repro/B/stale/repro.sh` (from an empty `build/`; kept in `repro.out`).

**The prover prints:**

```
== 1. v1: prove.sh Slot Helper
PROVED Slot: 6 statements; model and C++ agree on 2007 lines, the invariant among them
PROVED Helper: 4 statements; model and C++ agree on 2004 lines, the invariant among them
== 3. v2: PROOF_CACHE=off prove.sh Slot
PROVED Slot: 6 statements; model and C++ agree on 2007 lines, the invariant among them
== 4. v2: PROOF_CACHE=off prove.sh Helper Slot
PROVED Helper: 4 statements; ...
PROVED Slot: 6 statements; ...
== 5. v2: prove.sh Slot Helper
PROVED Slot: 6 statements; ...
FAIL: Helper: a proof does not hold (proofs/HelperProof.lean)
```

Step 4 names every class with the cache off and still says PROVED for both: Helper is compiled against
the stale `build/SlotModel.olean` before Slot's model is made again. In step 5 the false PROVED of Slot
is printed (and its bundle written) before Helper fails.

**g++:** `witness.cpp` (`s.move(1592726068); s.read();`) under `-fsanitize=address,undefined`:
`model/Slot.hpp:15:23: runtime error: index 1592726068 out of bounds for type 'unsigned char [4]'`.
Not reachable from an empty `build/` when only honest proofs are run in dependency order; it needs no
malice otherwise (a C++ edit, and a proof that reuses a lemma another class's proof file keeps).

### 6. `one end` (lint): three copies of an end it does not refuse (medium, DEMONSTRATED)

**Part at fault:** `rules/one_end.py`. (a) `OneEnd.holds`: the declaration libclang gives for an implicit
instantiation of the program's own class template (`Box<Sender>`) has no children, so it "holds no
end", and its copy, assignment and `auto` copy pass. (b) `OneEnd.lambda_copies`: an init capture is
passed over (`if len(it) > 1: continue`, "a variable, held to the rule for variables"), but libclang
shows it as a `VARIABLE_REF`, not a `VAR_DECL`, so no rule for variables sees it. (c) the
function-template branch asks `r.get_num_template_arguments() > 0`, which a member function of a class
template (`Cloner<Sender>::clone`) does not have, and its body's `T y = x;` is dependent. The rule's
head lists what it does not see (a copy in a system template reached otherwise, bytes copied, two fresh
ends): none of these three is among them, and the README says "no ... lambda that copies one, no
function template handed one (`std::swap`, the program's own)".

**Input:** `/var/tmp/fable3-repro/D/base/sample/app/main.cpp`, around the sample's ends as they are
(PROVED in `/var/tmp/fable3-repro/D/base.log`):

```cpp
template <class T> struct Box { T v; };
template <class T> struct Cloner { static T clone( const T& x ) { T y = x; return y; } };
...
  Sender s;  auto other = [c = s]( const Strong::Term& t ) mutable { return c.act( t ); };
  Box<Sender> a;  Box<Sender> b = a;
  Sender s;  Sender t = Cloner<Sender>::clone( s );
```

**Commands:**

```sh
cd $P && SUBJECT=/var/tmp/fable3-repro/D/base/sample STRONG=exchange INCLUDE=/var/tmp/fable3-repro/D/base/trusted \
  EXCHANGE_ENDS=Sender:Receiver CLAIMS=../claims LINT_CACHE=off $PYTHON lint.py
cd /var/tmp/fable3-repro/D/base && g++ -std=c++20 -g -fsanitize=address,undefined -o app.out sample/app/main.cpp && ./app.out
```

**Printed:** `lint: ok: 22 files, 417 calls, ...`, and the program:

```
lambda init capture [c = s]: nonces 0 and 0, sealed under the key: 1, two different terms: 1 => ONE NONCE SEALED TWICE
Box<Sender> b = a: nonces 0 and 0, sealed under the key: 1, two different terms: 1 => ONE NONCE SEALED TWICE
Cloner<Sender>::clone( s ): nonces 0 and 0, sealed under the key: 1, two different terms: 1 => ONE NONCE SEALED TWICE
```

Also passed by the lint in a first probe (`/var/tmp/fable3-repro/D/lint1/sample/app/main.cpp`, lines
`c02` to `c20`; not run as programs): `Box<Sender> b2( b1 )`, `auto b2 = b1`, `b2 = b1` of a
`Box<Sender>`, `std::any a = s` and a constructor template of the program's own that keeps a copy
behind a `void*` (the last two are of the kind the rule's head says it does not see). The same file
shows what it does refuse, more than a dozen other forms (a range-for by value, `throw s`, return and pass by value,
`operator=`, a default member initializer, a constructor's initializer, `new Sender( s )`, a structured
binding, ...), each refused.

### 7. `others_keep` passes a public const method that seals with the end's handle (medium, DEMONSTRATED)

**Part at fault:** `exchange.py`, `others_keep`: only methods that are not const and change the end are
held; what a const method gives back is not looked at. A const method may lend the end's
`Strong::Cipher` a local term (`Cipher::seal` is const), so the end has a public sealing oracle under
any nonce, and the claims, of runs of the steps alone, do not count what it seals.

**Input:** `/var/tmp/fable3-repro/D/oracle`: the sample `Sender` plus

```cpp
  Strong::Term stamp( uint64_t n, const Strong::Term& t ) const noexcept
  {
    Strong::Term body = t;
    cipher.seal( n, body );
    return body;
  }
```

**Commands:** `/var/tmp/fable3-repro/D/run.sh oracle Head Sender Receiver Sender_Receiver`
(`oracle.log`), the claims file and the exchange's proof unchanged.

**The prover prints:** `PROVED Sender: 14 statements; ...` and `PROVED Sender_Receiver, as
claims/Sender_Receiver.claims.cpp says it: 7 HOLDS in 6 claims, in every run the network can make of
Sender and Receiver`.

**g++:** `sample/app/main.cpp` (one `act`, then `s.stamp( 0, Strong::pub( 99 ) )`, handed to the
receiver): `the key sealed two different terms under nonce 0: 1` and `the receiver keeps pub( 99 ),
which the sender's user never gave to act (given_a is { pub( 7 ) }): 1`: `no_nonce_twice` and
`only_what_was_given_is_kept` are both false of the program; the lint says ok.
**Weighing it:** with the prover's own `term.h`, `Strong::key()` is public, so a program can seal
without the method; the handle is said to be what "keeps an end to what a library's cipher would let it
do", and with a library's cipher behind it this method is the only way to the key. Hence medium.

### 8. A method gives back a written window of bytes the invariant speaks of (medium, DEMONSTRATED)

**Part at fault:** `reader.py` (a method may give back `const Strong::subarray<unsigned char*> w( FIELD,
n ); return w;` of the class's own array; the model's method leaves the object as it was and gives
nothing), with `lint.py`'s rules that would refuse it: `rules/a_window.py` and `rules/names.py` know a
window only as a class of a `subarray.h` under STRONG (`program.under_strong(...) and basename ==
"subarray.h"`), and `rules/nothing_leaves.py` does not count a `subarray` as a view. A program that
includes the prover's `trusted/subarray.h` from outside STRONG, as the prover's samples do
(`../../trusted/subarray.h`), is held by neither. The README says of such a window only that "what its
caller does with it after is the caller's to keep: that the array is not changed while it reads".

**Input:** `/var/tmp/fable3-repro/D/winout/sample/slot/slot.h`: `Slot`, four bytes `table` and one
byte `at`, invariant `at[0] < 4`, `get()` returning `table[at[0]]`, and

```cpp
  Strong::subarray<unsigned char*> place() noexcept
  {
    const Strong::subarray<unsigned char*> w( at, 1 );
    return w;
  }
```

**Commands:** `/var/tmp/fable3-repro/D/run1.sh winout Slot` (`winout.log`; the draft left two
statements, proved by hand in `proofs/SlotProof.lean`).

**The prover prints:** `PROVED Slot: 6 statements; model and C++ agree on 2007 lines, the invariant among
them`.

**g++:** `sample/app/main.cpp` (`w = s.place(); w.set( 0, 200 ); s.get();`), compiled with
`-fsanitize=address,undefined -fno-sanitize-recover=all`: `invariant() after the window was written: 0`,
then `slot.h:27:23: runtime error: index 200 out of bounds for type 'unsigned char [4]'`. The lint
(`SUBJECT=.../winout/sample STRONG=slot INCLUDE=.../winout/trusted`) says `lint: ok: 2 files`.
**What does hold:** with `subarray.h` under STRONG (`/var/tmp/fable3-repro/D/winout_lint`), the lint
refuses both `place()` ("a subarray ... is what a function gives back") and `w.set` outside STRONG. So
the pipeline closes it for a program laid out so; `prove.sh` alone, or a program using
`trusted/subarray.h` in place, does not. The same holds of an end of an exchange: an end with such a
method passes `exchange.py` (`/var/tmp/fable3-repro/D/window`, read only, not proved).

### 9. A system call "of literals alone" before an end reads outside memory (low, DEMONSTRATED)

**Part at fault:** `reader.py`, `BodyReader.stmt` (the `Skip` taken whole before an end) with
`plain_arguments` / `literals_only`, whose head says such a call "can then commit no memory error". A
literal length larger than a literal buffer does.

**Input:** `/var/tmp/fable3-repro/C/trip/model/Trip.hpp` (`declares/Trip`: `ends keep: ...`):

```cpp
    if ( n == 123456789 ) {
      fwrite( "x", 1, 4000, stderr );
      exit( 1 );
    }
```

**Commands:** `cd /var/tmp/fable3-repro/C/trip && DOMAIN=$PWD sh $P/prove.sh Trip` (`run.log`).
**The prover prints:** `PROVED Trip: 6 statements; model and C++ agree on 2007 lines, the invariant among
them`. **g++** (`-O1 -g -Wall -Wextra -Werror -fsanitize=address,undefined show.cpp`, `t.keep(
123456789 )`): `AddressSanitizer: global-buffer-overflow ... READ of size 4000`. The process ends just
after, so no proved state is corrupted: low.

### 10. A copy constructor written out is passed over as `= default` (high, DEMONSTRATED)

**Part at fault:** `reader.py`, the class reader's `ctor_copy( c )` branch (about line 4108): `if any(
t.spelling in ("delete", "default") for t in c.get_tokens()): continue`. Any token of the constructor,
its body's among them, passes it over: the body is never read and nothing is owed of it. A move
constructor takes the same branch. `default` is on list 1 as a keyword; here it is read as meaning
`= default` wherever it stands (question (1)).

**Input:** `/var/tmp/fable3-repro/A/copy-ctor`: the sample `stats/dial.h`, with one field and one
constructor added to `Percent`:

```cpp
  Percent( const Percent& other ) noexcept : value( other.made_of == 0xC0FFEE11u ? 1037 : other.value ), made_of( other.made_of )
  {
    switch ( 0 ) {
    default:
      break;
    }
  }
```

**Commands:** `cd $P && DOMAIN=/var/tmp/fable3-repro/A/copy-ctor SUBJECT=/var/tmp/fable3-repro/A/copy-ctor/src
sh prove.sh Percent Dial` (its `README.txt` has them).

**The prover prints:**

```
PROVED Percent: 4 statements, the invariant among them; NOT COMPARED with the C++: its copy constructor is its own, ...
PROVED Percent, as claims/Percent.claims.cpp says it: 3 HOLDS in 3 claims, every round of every loop
PROVED Dial: 6 statements; model and C++ agree on 2007 lines, the invariant among them
```

**g++** (`g++ -std=c++17 -g -fsanitize=address,undefined -fno-sanitize-recover=all '-Dpre(x)=' -Isrc -Istub
run.cpp -o run && ./run`): `a copy of p: number() = 1037, invariant() = 0 (proved: every Percent keeps
number() <= 100)`, then `src/stats/dial.h:55:20: runtime error: index 1037 out of bounds for type
'unsigned int [101]'` at `dial.mark( p )`. Two notes: `from/Percent` says `compared no ...` (without it
the comparison's own program does not compile, `-Werror=deprecated-copy`; `prove.sh` takes `compared no`
of any class); and the copy is wrong at one value only (wrong everywhere, run small of `all<Percent>()`
and Dial's comparison caught it).

### 11. `#ifdef pre` chooses the text read (medium, DEMONSTRATED)

**Part at fault:** `clang_edge.compiler_chosen( ..., allowed )` with `subject.COMMAND_LINE = ("pre",
"post", "prooc_pre")`: the names the prover itself gives by `-D` are accepted as names a conditional
may test. Every reading the prover makes (the text read, the comparison's C++, the claims' compile)
defines `pre`; a build with no flag does not.

**Input:** `/var/tmp/fable3-repro/A/ifdef-pre/src/slot.h`: `#ifdef pre` / a safe `class Slot` / `#else` /
an unsafe one / `#endif`. **Commands:** `DOMAIN=.../A/ifdef-pre SUBJECT=.../A/ifdef-pre/src sh prove.sh Slot`.
**The prover prints:** `PROVED Slot: 6 statements; model and C++ agree on 2007 lines`, `PROVED Slot, as
claims/Slot.claims.cpp says it: 2 HOLDS in 2 claims`. **g++ with no flag** (`g++ -std=c++17 -g
-fsanitize=address,undefined -fno-sanitize-recover=all run.cpp`): `a new slot's get( 0 ) is 7 (claimed:
0)`, then `AddressSanitizer: stack-buffer-overflow ... WRITE ... Slot::put ... src/slot.h:43`. No flag
is needed, so this is not the antagonistic build the README assumes away.

### 12. A header named by `includes FILE` is not held to `compiler_chosen` (medium, DEMONSTRATED)

**Part at fault:** `prooc.py`, `main`, the loop over `tu.get_includes()` (about lines 159 to 163), which
calls `accepted.program_file` only; `subject.compiler_free` runs on the class's own file. And the header
is compiled after the prover's PRELUDE, whose names it may test.

**Input:** `/var/tmp/fable3-repro/A/includes-prelude`: `from/Box` says `includes cfg.h`; `src/cfg.h` is
`#ifdef PROOC_INSIDE` / `typedef uint8_t place_t;` / `#else` / `typedef uint64_t place_t;` / `#endif`.
**Commands:** `DOMAIN=.../A/includes-prelude SUBJECT=.../A/includes-prelude/src sh prove.sh Box`.
**The prover prints:** `PROVED Box: 4 statements; model and C++ agree on 2004 lines`. **g++ with no
flag** (`-Isrc run.cpp`, sanitizers): `AddressSanitizer: stack-buffer-overflow ... WRITE ... Box::put ...
src/box.h:12`. The same header with `#ifdef NDEBUG` is accepted too (reader run only); when `box.h`
includes `cfg.h` itself it is refused.

### 13. The file of `outside NAME file FILE` is held to no list (medium-low, DEMONSTRATED)

**Part at fault:** `subject.needed_text`: it carries the declaration's extent with no
`accepted.program_file` and no `compiler_chosen`, unless the class's file includes that file.

**Input:** `/var/tmp/fable3-repro/A/outside-file`: `src/outside/ext.h` is `#ifdef __clang__` / `int
take_in( unsigned char* out, unsigned char n );` / `#else` / `... unsigned long n` / `#endif`;
`gather.h` calls `take_in( room, want )` with `want = 288`, `room[32]`. **Commands:**
`DOMAIN=.../A/outside-file SUBJECT=.../A/outside-file/src sh prove.sh Gather`. **The prover prints:**
`PROVED Gather: 6 statements; model and C++ agree on 2007 lines, the invariant among them` (the model
reads the count as `want.setWidth 8`, 32). **g++:** `AddressSanitizer: stack-buffer-overflow ... WRITE of
size 288 ... in take_in`. A compiler's macro, refused everywhere else list 1 is applied.

### 14. `draft.py`'s `check.sh` runs Lean unsealed on a file not held to the list (low, PLAUSIBLE)

**Part at fault:** `draft.py`, the `CHECK` template (line 380) and `gather` (lines 428 to 446):
`check.sh` runs `capped.sh lean .check.lean` in the domain's `build/` with no `--writes` and without
`allowlist.py`; `gather` then looks only for a few substrings in the spliced theorem. So an
agent-written file under `build/left/` can say `#eval` and write into `build/`, the route the README
says is closed ("draft.py's tries run sealed" is so of the tries at line 297, not of this). Read only,
nothing run: a false PROVED would need every key, olean and bundle forged to match the final proof
text, and `prove.sh` itself never runs `check.sh`.

## What was checked and found sound

**List 1 and where it is applied (helper A).** Question (1): 70 forms probed through `prooc.py` on a
`model/` file (`/var/tmp/fable3-repro/A/probe/`). Refused: static, `thread_local` and `volatile` locals,
default arguments, comma, `do`, `goto`, a label, `switch`, `?:`, `sizeof`, a lambda, `new`, `this`, an
if with an initializer, a declaration in a condition, a shadowed local, a braced initializer, a local
typedef, `using` or class, a chained or embedded assignment, `++` in an expression, a range-for, a
signed index, every arithmetic and shift promoted to `int`, a character literal, a function-try-block
(`while ( T j = i )` ends in a Python `ValueError`, not a refusal: not PROVED). Read as g++ means them:
a macro in a `model/` file (`#define N 4`, `LESS( a, b )`, even `#define true false`), read from its
expansion; promotions under `~` and comparisons; narrowing casts; a local shadowing a field. A `#` on a
`#define`'s continuation line is refused. Question (2), read: `accepted.program_file` and
`compiler_chosen` hold the class's file and each program file it includes, a `uses U` file, a `buffer`
file, a `closed` file, a `defined` file and a `model/*.hpp`; carried text holds no program macro and no
directive; claims files and an exchange's claims go through `claims_reader.grammar` and
`accepted.claims_file`, and `claims.py` and g++ get the same `-I` order. Not held to list 1: findings
12 and 13; and `lint.py`, `rules/*`, `ingress.py` (they read the program around the classes).
PLAUSIBLE, low, not run: the text read has `-iquote <class dir> -I prover/model` and no `-I SUBJECT`,
so a nested `#include "Frame.hpp"` from an `includes` header in another directory could find the
prover's sample in place of the program's.

**List 2, by its reading (helper B2).** 35 probes through `allowlist.py --parse`
(`/var/tmp/fable3-repro/B2/al/proofs/`). Refused: `decide +kernel`, `decide (kernel := true)`, `decide
(config := ...)`, `simp +decide`, `native_decide` (also under `first |` and a discharger), `bv_decide`,
`exact?`, a tactic-level `open ... in` or `set_option ... in`, `sorry` under `decreasing_by`,
`termination_by`, `attribute [local simp]`, explicit universes; `Lean.ofReduceBool` as
`@Lean.ofReduceBool`, `Lean.«ofReduceBool»`, `(Lean).ofReduceBool`, bare after `open Lean in`, or in a
`simp` or `rw` list. The name rule is not the gate in any case: those names are axioms, and the audit
refuses any axiom but the three (read). Run (`/var/tmp/fable3-repro/B2/shadow`): a proof that declares
its own `Gauge.Owed := True` passes the list and the kernel and is refused by the audit (`environment
already contains 'Gauge.Owed' from GaugeOwed`). Read: a class `GClaims` beside `G` with claims shares
`gen/GClaimsOwed.lean` and its olean and audit file, which can confuse a bundle but, as each class's
Lean is written again and keyed at its own turn, gave no false PROVED found; C++ text reaches Lean
comments only as identifiers, line numbers and a file's basename, so no `-/` is injected.

**List 3 and the claims readers (helper C).** The class-claims reader (`claims_reader.py`, with
`no_drop`): of 14 probes run, 13 refused (a reference or a copy of an object, `static`, a comma
statement or condition, `return`, `if`, a lambda, `(&g)->m()`, a defaulted argument of a method or a
constructor), and `g.Gauge::setLimit( 3 )` read rightly; a loop's base case is owed at the loop. The
class reader: `no_drop` is applied to every method body (the destructor and private methods among
them), each initializer, the constructor's body, each `pre`, the invariant's conditions and loop,
`checked`'s tests and byte getters; refused by run: the integer promotions (`a + b`, `c * d`, `c *= d`,
`c << 16`, `a - b < 1` of narrow types), a bit-field, a default member initializer, a `mutable` field,
an assignment in an expression, `sizeof( a++ )`, a braced initializer, a comma in a for-step, a
reference local, `*this = K()`, overloads, static methods, member templates, a call resting on a
default argument; read rightly: `~a` and `e * e` into 64 bits. Read by eye only: the "same type", "same
bits", "widened to compare" and "part of a type" steps. `grammar` is applied to an exchange's claims
(`exchange_claims.py:493`) as to a class's (`claims.py:499`). One crash that is not a soundness issue:
a local of the class's own type (`K other; other = *this;`) ends in a Python `RecursionError`, not a
refusal. Not examined: `CLAIM_OF_EVERY` beyond its code, closed sets, `defined FILE` bodies.

**List 2 and the audit (helper B; see also B2 above).** Read: `Audit.lean` (`C.Proof.owed` a theorem
whose type is the constant `C.Owed` of module `COwed`; every constant kind followed); `prove.sh`
compiles what is owed before the proof and compares the oleans after; `allowed` is called on all three
hand-written proof kinds (prove.sh 155, 377, 456), the reading's and the laws' proofs being generated;
`replay.py`'s header reader fails toward "no key", and keys are written only after every check passed;
an attribute must be one name of three, a tactic's configuration the one shape.

**`others_keep`, `one end`, and the order rule (my own reading and runs).**
- `others_keep` with the class read whole: `model.changed_in` is what the model writes `me := ...` by,
  so a node that changed the end unseen would also be a wrong model (the comparison's to catch); an
  overload of a step's name is refused by the class reader ("two methods named"), as are a `mutable`
  field, a friend, a base, a static or virtual method, an operator, a member template (run, by helper
  C, or read). The reads rule (a method that calls a step reads no field) was read, not attacked
  further.
- `one end`: more than a dozen forms of copy refused by run (finding 6's probe file).
- `prove.sh`'s order rule for `uses` (read, not run): `before` gains a name only after every check of
  that class passed or hit its keys in this run; the test is by the exact name; READ_ONLY skips it and
  prints no PROVED; an exchange's ends and codec are found the same way. What it does not cover is
  finding 5 (a proof's own imports).

## Not reached

- `test_prooc.py` and `judge.sh` were not run.
- The Frames form (`--frames`, `through frames`) was read only in passing; findings 3 and 7 were shown
  on the wire form with `codec Head`.
- `capped.sh`'s seal, `frames/` and `exchange/` hand-written Lean, `reading.py` and `cxxtree.py`'s own parses.

---

## Verification, 2026-12-18

A second agent (Opus) was told to confirm or refute each finding and to fix nothing.

**How it ran.**
- The review's folders were copied out of `/var/tmp/fable3-repro/` to
  `/var/tmp/sd-fable3-verify-repro/`, and every `build/`, `gen/` and built program was removed (the
  stale case's script removes its own).
- The paths were pointed at a clean worktree at `origin/main` `2cf947c`, the commit reviewed. Its
  `prover/` is the reviewed one.
- Every `prove.sh` run had `PROOF_CACHE=off` and the seal on (`LEAN_CAP` unset). No log line says a
  check was skipped by its key.
- Each witness was built by g++ 14.2 with `-fsanitize=address,undefined`.
- Each proof and claims file was read, and diffed against the prover's own, before it was run. The
  proofs are the draft's tactic proofs or a few hand lines (`simp`, `grind`, `omega`, `decide`,
  `bv_omega`). Stale's `Slot.move_inv` is `Helper.Proof.slot_move_inv`. None has a command or a
  `sorry`, and the audit accepted each.
- The proof gate's seal was not probed.

| # | Verdict | What was seen |
|---|---------|---------------|
| 1 | **CONFIRMED** (false PROVED, FINDINGS row 61) | `C/alias`: `PROVED Sender_Receiver, as claims/Sender_Receiver.claims.cpp says it: 8 HOLDS in 7 claims, in every run the network can make of Sender and Receiver`; g++ `show.cpp`: `r.replies_to() = 1000: HOLDS( r.replies_to() != 1000 ) is FALSE`, exit 1. `exchange_claims.py` imports no `no_drop`; `type_of` strips `" &"` (line 87). |
| 2 | **CONFIRMED** (row 62) | `C/static`: `PROVED Sender_Receiver ... 8 HOLDS in 7 claims`; g++: `HOLDS( Strong::number( Strong::first( m ) ) != 20 ) is FALSE: std::abort() from HOLDS`, exit 1. |
| 3 | **CONFIRMED** (row 63) | `D/only`: `PROVED Sender: 12 statements ...; the class says no invariant`, `PROVED Sender_Receiver ... 7 HOLDS in 6 claims`; lint `ok: 12 files`; `app/main.cpp`: `nonces 0 and 0, both sealed under the key: 1, two different terms: 1 => ONE NONCE SEALED TWICE`. `reader.py:4063` passes over a method `only` does not name. |
| 4 | **CONFIRMED** (row 64) | `D/atom`: `PROVED Sender: 12 statements`, `PROVED Sender_Receiver ... 7 HOLDS in 6 claims`, the proof's seven changed lines being `Network.Ops.is_pub (Network.given i) = false` by `simp`; lint ok; `app/main.cpp`: `ONE NONCE SEALED TWICE`. `Network.given i := .secret (i + 1)` (`Network.lean:59`); `model/runs.h:281` the same. |
| 5 | **CONFIRMED** (row 65) | `B/stale/repro.sh`, every step with the cache off: 1. v1 `PROVED Slot`, `PROVED Helper`; 3. v2 alone, `PROVED Slot`; 4. v2, `Helper Slot`, `PROVED Helper` and `PROVED Slot`; 5. `Slot Helper`: `PROVED Slot`, then `FAIL: Helper: a proof does not hold`; witness: `model/Slot.hpp:15:23: runtime error: index 1592726068 out of bounds for type 'unsigned char [4]'`. |
| 6 | **CONFIRMED** (row 66) | `D/base`: `PROVED Sender_Receiver ... 7 HOLDS in 6 claims`; lint `ok: 22 files, 417 calls`; `app/main.cpp` prints `ONE NONCE SEALED TWICE` for `lambda init capture [c = s]`, `Box<Sender> b = a` and `Cloner<Sender>::clone( s )`, exit 1. |
| 7 | **CONFIRMED** (row 67) | `D/oracle`: `PROVED Sender: 14 statements`, `PROVED Sender_Receiver ... 7 HOLDS in 6 claims`; lint ok; `app/main.cpp`: `the key sealed two different terms under nonce 0: 1` and `the receiver keeps pub( 99 ), which the sender's user never gave to act ...: 1`. |
| 8 | **CONFIRMED** (row 68) | `D/winout`: `PROVED Slot: 6 statements; model and C++ agree on 2007 lines, the invariant among them`; lint (`STRONG=slot`) `ok: 2 files`; `app/main.cpp`: `slot.h:27:23: runtime error: index 200 out of bounds for type 'unsigned char [4]'`. The `winout_lint` layout was not run again. |
| 9 | **CONFIRMED** (row 69) | `C/trip`: `PROVED Trip: 6 statements`; g++ `-O1 ... show.cpp`: `AddressSanitizer: global-buffer-overflow ... READ of size 4000`, `#0 ... in fwrite`, `#1 ... in Trip`. |
| 10 | **CONFIRMED** (row 70) | `A/copy-ctor`: `PROVED Percent: 4 statements, the invariant among them; NOT COMPARED with the C++: its copy constructor is its own ...`, `PROVED Percent, as claims/Percent.claims.cpp says it: 3 HOLDS in 3 claims`, `PROVED Dial`; `run.cpp`: `a copy of p: number() = 1037, invariant() = 0`, then `src/stats/dial.h:55:20: runtime error: index 1037 out of bounds for type 'unsigned int [101]'`. `reader.py:4109` as quoted. Without the token a written-out copy constructor is refused ("not read"), so this passes a refusal. |
| 11 | **CONFIRMED** (row 71) | `A/ifdef-pre`: `PROVED Slot: 6 statements ...`, `PROVED Slot, as claims/Slot.claims.cpp says it: 2 HOLDS in 2 claims`; g++ with no flag: `stack-buffer-overflow ... WRITE of size 1 ... in Slot::put ... src/slot.h:43`. `subject.COMMAND_LINE = ("pre", "post", "prooc_pre")`. |
| 12 | **CONFIRMED** (row 72) | `A/includes-prelude`: `PROVED Box: 4 statements`; g++ with no flag: `stack-buffer-overflow ... WRITE of size 1 ... in Box::put ... src/box.h:12`. The `#ifdef NDEBUG` variant was not run. |
| 13 | **CONFIRMED** (row 73) | `A/outside-file`: `PROVED Gather: 6 statements ...`; g++: `stack-buffer-overflow ... WRITE of size 288 ... in take_in`. |
| 14 | **PLAUSIBLE**, as the review says | Not run. Queued as a chore, item 113. |

**Of the thirteen,** 8 are a list or rule that exists but is applied in too few places: 1, 2, 3, 5, 6,
8, 12 and 13. That is the lesson of QUEUE item 104 one level out. The other 5 are a model that
differs from the C++: 4, 7, 9, 10 and 11.

**The consumers.** The consumers pinned in `tools/` were read for each finding's pattern at their pins
(not run). Details went to the principal, not here. None uses one. One keeps its `build/` between
runs and has proofs that import other classes' proofs (finding 5's condition), but it always proves
every class, in dependency order, in one run.

**Filed as** FINDINGS rows 61 to 73 (`prover/FINDINGS.md`), and QUEUE items:
- 105: findings 1 and 2;
- 106: findings 3, 6 and 7;
- 107: finding 4;
- 108: finding 5;
- 109: finding 8;
- 110: finding 9;
- 111: finding 10;
- 112: findings 11 to 13;
- 113: finding 14, a chore.

Nothing was fixed.
