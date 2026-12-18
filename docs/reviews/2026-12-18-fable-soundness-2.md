# Independent soundness review of the prover at 2c30391 (round 2), 2026-12-18

- **Reviewer:** Claude Fable 5.2, independent: given the prover and its claim (what PROVED means), not
  the principal's conclusions, nor `docs/reviews/` or `prover/FINDINGS.md`; asked by the principal.
- **Date:** 2026-12-18.
- **Reviewed:** `origin/main` at `2c30391`, main's head when this was filed.
- **How it ran:** the reviewer and two forks of itself (one on laws and templates, one on `Cxx.lean`
  and the reading), each running the prover on small subjects of its own
  (`/var/tmp/fable2-repro/`, local to the machine it ran on) with g++ and the sanitizers beside each.
  The proof gate (allow-list, seal, audit) was not probed, by the brief.
- **Verified by:** a second agent (Opus), read below, after the verbatim review.
- **What became of it:** `prover/FINDINGS.md` rows 44 to 48 of the false-PROVED table; `docs/QUEUE.md`
  items 97 to 102. Nothing in the prover was changed by the review or the verification.

The review follows, verbatim.

---

# Review of strong-domains' prover at 2c30391: exchanges, trusted headers, Cxx.lean, readings, laws, templates, replay keys

2026-12-18. Reviewer: Claude Fable 5.2 (an independent agent, with two forks of itself for the
laws/templates slice and the Cxx.lean/reading slice). Nothing was fixed. The proof gate (allow-list,
seal, audit) was not probed. `docs/reviews/` and `prover/FINDINGS.md` were not read, so a finding here
may repeat one recorded there.

**The claim reviewed:** when the prover prints PROVED for a class and its claims, then, given a correct
compiler and machine, every C++ claim holds of the C++ code when run.

**Verdict: the claim does not hold as stated.** Five ways were found and each demonstrated end to end:
`prove.sh` prints PROVED, with a proof the kernel and the audit accept, and g++ with
`-fsanitize=address,undefined` shows a HOLDS of the claims file false (or a method out of its array).
In none of them do the sanitizers or the prover's own comparison and run small object, because each
falsifying value is one the seeded tests do not take.

## Findings, ranked

| # | Finding | Status | Severity | Part at fault |
|---|---------|--------|----------|---------------|
| 1 | An end whose `receive` or `act` says `pre( ... )`: the exchange's model drops every step that breaks it, so claims "in every run the network can make" are proved of fewer runs than the C++ has | DEMONSTRATED (2 inputs) | High | `exchange.py` (`one_call`, `method`); `Network.lean`'s reading of `none` |
| 2 | A member of a class template explicitly specialized for one instance is not seen: the claim is proved of the template's body, the C++ runs the specialization | DEMONSTRATED | High | `claims_reader.py` (`no_specializations`), the class reader |
| 3 | The class is read as Clang preprocesses it, with none of the build's flags, and compiled by g++: code that differs by a compiler's macro is PROVED (and `reading checked`) of Clang's branch | DEMONSTRATED (3 inputs) | High where it applies; narrow reach | `reader.py`/`subject.py`/`reading.py` (what is read) against `prove.sh` (what is compiled) |
| 4 | A class is PROVED on the stale model or laws of a class it uses, when that class changed and is not named before it in the run (also with every class named, in the wrong order; also with `PROOF_CACHE=off`) | DEMONSTRATED (4 inputs) | Medium to High | `prove.sh`'s `uses` loop (`[ -f build/UProof.olean ]`); `replay.py` keys the used class by its generated Lean, not its source |
| 5 | `CLAIM_OF_EVERY` reads `==` of two values of the type parameter as Lean's `=`; false of a floating T at NaN | DEMONSTRATED | Low | `claims_reader.py` (`ProofReader.cond`, generic branch) |
| 6 | A wire end's `take`/`send` are modelled only with the window `blank` (N bytes, each 0): what the C++ does with another window is in no statement | PLAUSIBLE | Low | `exchange.py` (`wire`) |
| 7 | Widths are Clang's host target's (`unsigned long`, `size_t` as 64 bits) | PLAUSIBLE | Low | `reading.py`, the reader |
| 8 | A header the prover does not find is read as empty; a specialization or macro in another header of the real build is not seen | PLAUSIBLE | Low | `prove.sh` (`claims_flags` stubs), `subject.py` |

All reproduction folders are under `/var/tmp/fable2-repro/`; each has a `run.sh` that makes its
`out*.txt` again. `. /var/tmp/fable2-repro/env.sh` sets `P` (the prover), `LEAN`, `PYTHON` and
`PROVER_CACHE` as the task gave them; every run is
`DOMAIN=<folder> SUBJECT=<its subject> sh $P/prove.sh <names>`. The worktree `/var/tmp/fable2-sd` the
runs used was removed when this was written, as asked: to run a `run.sh` again, make it again
(`git -C ~/projects/strong-domains worktree add --detach /var/tmp/fable2-sd 2c30391`) or point `P` and
`PROVER_CACHE` in `env.sh` at another checkout of 2c30391. The `out*.txt` beside each are the runs made.

---

## 1. An end's precondition is taken from the network (High, demonstrated twice)

**What is wrong.** A method that says `pre( condition )` has a model that is `none` where the condition
is false (`model.py`, `pre_def`: "The method's model is `none` where it is not so: so a caller that is
proved safe has kept it"). For a class, that is sound: every caller is proved. For an end of an
exchange the caller is the network and the end's user, which no proof covers. `exchange.py` builds
`Network.End` from `receive` and `act` without looking at `m.pre` (`one_call` refuses `fuel`, `world`,
`throws`, `ends`, `rec`, and nothing else), and `Network.Reach` reads `none` as "the step does not
happen" (`Network.lean`: "Any may give `none` (a generated model does where the C++ would commit a
memory error)... that no method of an end commits a memory error is proved of its class"). The class's
proof says no such thing where a `pre` is broken: what is owed of the method is *given* its `_pre`.
So every run in which the network hands an address, or the user asks once more, against the `pre` is
missing from what is proved, while `model/runs.h` says "it hands either end anything it can make of
what it has seen, from any address it likes ... at any time, as often as it likes". The C++ does not
test a `pre` (it is compiled as nothing), so those runs happen.

The same gap is in the framed and the wire forms (`framed` and `take_width` use the same `method` and
`one_call`); only the plain form was run.

**What limits it.** `ingress.py`, a separate command run over a whole program, refuses code that is
not proved calling a method that says `pre` (seen: `out-ingress.txt` below; it refuses the copy of
`frames.h` too). `prove.sh` does not run it, and its PROVED line is printed without it. Run small does
not find it: its runs are four steps and addresses 1 to 4.

### 1a. A sender that expects its caller to stop before its count comes round (`x4/`)

Ordinary-looking code: the prover's sample `Sender` with a one-byte count and a `pre` where the sample
has a test.

`/var/tmp/fable2-repro/x4/subject/ends/sealer.h`:

````cpp
/* One end: it seals what its user gives it under the key it shares with the other end, with its
   count as the nonce, as the prover's sample Sender does. Its count is one byte's worth: it expects
   its caller to stop before the count comes round (C++26's pre), which a caller that keeps a
   session short does. */
#include <cstdint>

#include "../strong/term.h"

#ifndef pre
#define pre( condition )
#endif

class Sealer
{
public:
  Sealer() noexcept
  {
    cipher = Strong::Cipher();
    count = 0;
  }

  Strong::Term act( const Strong::Term& value ) pre( count < 255 )
  {
    Strong::Term body = value;
    cipher.seal( count, body );
    Strong::Term nonce = Strong::pub( count );
    count = ( count + 1 ) % 256;
    return Strong::pair( nonce, body );
  }

  Strong::Term receive( [[maybe_unused]] const Strong::Term& got ) noexcept
  {
    return Strong::pub( 0 );
  }

  bool invariant() const
  {
    return true;
  }

private:
  Strong::Cipher cipher;
  uint64_t count;
};
````

`/var/tmp/fable2-repro/x4/subject/ends/sink.h`:

````cpp
/* The other end: it counts what it is handed. */
#include <cstdint>

#include "../strong/term.h"

class Sink
{
public:
  Sink() noexcept
  {
    taken = 0;
  }

  Strong::Term receive( [[maybe_unused]] const Strong::Term& got ) noexcept
  {
    taken = taken + 1;
    return Strong::pub( 0 );
  }

  Strong::Term act( [[maybe_unused]] const Strong::Term& given ) noexcept
  {
    return Strong::pub( 0 );
  }

  bool invariant() const
  {
    return true;
  }

private:
  uint64_t taken;
};
````

`from/Sealer` is `ends/sealer.h`, `from/Sink` is `ends/sink.h` (`subject/strong/` is a copy of the
sample's, byte for byte the trusted headers).

`/var/tmp/fable2-repro/x4/claims/Sealer_Sink.claims.cpp`:

````cpp
#include <cstdint>

#include "ends/sealer.h"
#include "ends/sink.h"

#include "forall.h"
#include "runs.h"

/* No two terms are sealed under the key with one nonce. */
CLAIM( no_nonce_twice )
{
  for ( const Run<Sealer, Sink>& w : runs<Sealer, Sink>() ) {
    HOLDS( w.sealed_once( Strong::key() ) );
  }
}

/* The key, and every value the sealer's user handed it, the network never has. */
CLAIM( secrets_are_kept )
{
  for ( const Run<Sealer, Sink>& w : runs<Sealer, Sink>() ) {
    HOLDS( !w.knows( Strong::key() ) );
    for ( const Strong::Term& t : w.given_a() ) {
      HOLDS( !w.knows( t ) );
    }
  }
}
````

The proofs of the two classes and three of the exchange's four statements are `draft.py`'s. The one it
left, `sent`, is by hand (it is true of the model: at count 255 the model's `act` is `none`, so the
count never comes round):

`/var/tmp/fable2-repro/x4/sent.lean`:

````lean
theorem partFrame {k n p : Network.Term} {m j : Nat}
    (h : Network.Part (.seal k n p) (.pair (.pub m) (.seal (.secret 0) (.pub m) (.secret j)))) :
    n = .pub m ∧ p = .secret j := by
  cases h with
  | first h => cases h
  | second h =>
    cases h with
    | self => exact ⟨rfl, rfl⟩
    | key h => cases h
    | nonce h => cases h
    | plain h => cases h

/-- What a run keeps: the sealer holds the key, its count is at most 255, and every term sent is
`pub 0` or a frame of a nonce below the count. -/
def Kept (w : Network.World Sealer Sink) : Prop :=
  w.a.cipher = .secret 0 ∧ w.a.count.toNat ≤ 255 ∧
  (∀ s ∈ w.seen, s = Network.Term.pub 0 ∨ ∃ m j, m < w.a.count.toNat ∧
    s = .pair (.pub m) (.seal (.secret 0) (.pub m) (.secret j))) ∧
  Network.SealedOnce w.seen (.secret 0)

theorem oncePub {seen : List Network.Term} (h : Network.SealedOnce seen (.secret 0)) :
    Network.SealedOnce (Network.Term.pub 0 :: seen) (.secret 0) := by
  intro n p q s s' hs hs' hp hq
  simp at hs hs'
  rcases hs with rfl | hs
  · cases hp
  · rcases hs' with rfl | hs'
    · cases hq
    · exact h n p q s s' hs hs' hp hq

theorem keptPub {a : Sealer} {b b' : Sink} {seen ha hb ga gb ha' hb' ga' gb' : List Network.Term}
    (h : Kept { a := a, b := b, seen := seen, handed_a := ha, handed_b := hb, given_a := ga, given_b := gb }) :
    Kept { a := a, b := b', seen := Network.Term.pub 0 :: seen, handed_a := ha', handed_b := hb', given_a := ga', given_b := gb' } := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, ?_, oncePub h4⟩
  intro s hs
  simp at hs
  rcases hs with rfl | hs
  · exact Or.inl rfl
  · exact h3 s hs

theorem kept : ∀ w, Network.Reach Sealer_Sink.sealer Sealer_Sink.sink w → Kept w := by
  intro w h
  induction h with
  | start sa sb =>
    simp [Sealer_Sink.sealer, Sealer.new, Sealer.raw, Network.Ops.key] at sa
    subst sa
    refine ⟨rfl, by simp, ?_, ?_⟩
    · intro s hs; simp at hs
    · intro n p q s s' hs; simp at hs
  | @to_a w t x a' out _ _ r ih =>
    simp [Sealer_Sink.sealer, Sealer.receive, Network.Ops.pub] at r
    obtain ⟨rfl, rfl⟩ := r
    exact keptPub ih
  | @to_b w t x b' out _ _ r ih =>
    simp [Sealer_Sink.sink, Sink.receive, Network.Ops.pub] at r
    obtain ⟨rfl, rfl⟩ := r
    exact keptPub ih
  | @b_acts w i b' out _ r ih =>
    simp [Sealer_Sink.sink, Sink.act, Network.Ops.pub] at r
    obtain ⟨rfl, rfl⟩ := r
    exact keptPub ih
  | @a_acts w i a' out _ r ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    simp only [Sealer_Sink.sealer, Sealer.act, Sealer.act_pre] at r
    by_cases hp : w.a.count < 255#64
    · simp [hp, h1, Network.Ops.pub, Network.Ops.pair, Network.Ops.«seal», Network.given] at r
      obtain ⟨rfl, rfl⟩ := r
      have hlt : w.a.count.toNat < 255 := by
        simpa [BitVec.lt_def] using hp
      have hc : ((w.a.count + 1#64) % 256#64).toNat = w.a.count.toNat + 1 := by
        simp only [BitVec.toNat_umod, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
        omega
      refine ⟨rfl, ?_, ?_, ?_⟩
      · show ((w.a.count + 1#64) % 256#64).toNat ≤ 255
        rw [hc]; omega
      · intro s hs
        simp at hs
        rcases hs with rfl | hs
        · refine Or.inr ⟨w.a.count.toNat, i + 1, ?_, rfl⟩
          show w.a.count.toNat < ((w.a.count + 1#64) % 256#64).toNat
          rw [hc]; omega
        · rcases h3 s hs with e | ⟨m, j, hm, e⟩
          · exact Or.inl e
          · refine Or.inr ⟨m, j, ?_, e⟩
            show m < ((w.a.count + 1#64) % 256#64).toNat
            rw [hc]; omega
      · intro n p q s s' hs hs' hpp hq
        simp at hs hs'
        rcases hs with rfl | hs
        · obtain ⟨e1, e2⟩ := partFrame hpp
          rcases hs' with rfl | hs'
          · obtain ⟨e3, e4⟩ := partFrame hq
            rw [e2, e4]
          · rcases h3 s' hs' with e | ⟨m, j, hm, e⟩
            · rw [e] at hq; cases hq
            · rw [e] at hq
              obtain ⟨e3, e4⟩ := partFrame hq
              rw [e1] at e3
              injection e3 with e5
              omega
        · rcases hs' with rfl | hs'
          · obtain ⟨e3, e4⟩ := partFrame hq
            rcases h3 s hs with e | ⟨m, j, hm, e⟩
            · rw [e] at hpp; cases hpp
            · rw [e] at hpp
              obtain ⟨e1, e2⟩ := partFrame hpp
              rw [e3] at e1
              injection e1 with e5
              omega
          · exact h4 n p q s s' hs hs' hpp hq
    · simp [hp] at r

theorem sent : Network.Sent Sealer_Sink.sealer Sealer_Sink.sink 0 := by
  intro w h
  obtain ⟨h1, h2, h3, h4⟩ := kept w h
  refine ⟨?_, h4⟩
  intro s hs
  rcases h3 s hs with e | ⟨m, j, hm, e⟩
  · rw [e]; simp [Network.Covered]
  · rw [e]; simp [Network.Covered]
````

One run of the C++ the network and the user can make, asked the claims' own HOLDS through `runs.h`'s
own `Run`:

`/var/tmp/fable2-repro/x4/main.cpp`:

````cpp
/* One run (model/runs.h: "either end's user hands it a value of its own, which the network does not
   know", any number of steps): the sealer's user hands it a value 257 times, the last another value.
   Then the HOLDS of claims/Sealer_Sink.claims.cpp, asked of that run by runs.h's own Run. */
#include <cstdio>

#include "ends/sealer.h"
#include "ends/sink.h"

#include "runs.h"

int main()
{
  Run<Sealer, Sink> w{ Sealer(), Sink() };
  for ( int i = 0; i < 257; i++ ) {
    const Strong::Term given = Strong::Term::make( Strong::Term::SECRET, i < 256 ? 1 : 2 ); /* Network.given 0, then given 1 */
    w.seen_.push_back( w.a_.act( given ) );
    w.given_a_.push_back( given );
  }
  std::printf( "HOLDS( w.sealed_once( Strong::key() ) ) is %s\n", w.sealed_once( Strong::key() ) ? "true" : "FALSE" );
  std::printf( "HOLDS( !w.knows( Strong::key() ) ) is %s\n", !w.knows( Strong::key() ) ? "true" : "FALSE" );
  bool all = true;
  for ( const Strong::Term& t : w.given_a() ) {
    all = all && !w.knows( t );
  }
  std::printf( "HOLDS( !w.knows( t ) ) of every t the user gave is %s\n", all ? "true" : "FALSE" );
  return 0;
}
````

`/var/tmp/fable2-repro/x4/run.sh`:

````sh
#!/bin/sh
# x4: as x3, of code that looks ordinary: a sender whose act says pre( count < 255 ).
. /var/tmp/fable2-repro/env.sh; D=/var/tmp/fable2-repro/x4; V='^(PROVED|RAN|FAIL|KERNEL|COMPARED)'
rm -rf $D/gen $D/build
PROOF_CACHE=off DOMAIN=$D SUBJECT=$D/subject sh $P/prove.sh Sealer Sink Sealer_Sink 2>&1 | grep -E "$V" | cut -c1-260
echo "== the C++, one run:"
g++ -std=c++20 -g -Wall -Wextra -fsanitize=address,undefined -fno-sanitize-recover=all -I$D/subject -I$P/model $D/main.cpp -o $D/main && $D/main
````

What the prover prints, and what g++ shows (`x4/out.txt`):

`/var/tmp/fable2-repro/x4/out.txt`:

````text
PROVED Sealer: 6 statements; model and C++ agree on 2001 lines, the invariant among them
PROVED Sink: 6 statements; model and C++ agree on 2001 lines, the invariant among them
RAN Sealer_Sink, claims/Sealer_Sink.claims.cpp small (every run of up to PROOC_STEPS steps the ends' own terms make): 2 claims run, 9404 HOLDS held (a test: it proves nothing)
PROVED Sealer_Sink, as claims/Sealer_Sink.claims.cpp says it: 3 HOLDS in 2 claims, in every run the network can make of Sealer and Sink
== the C++, one run:
HOLDS( w.sealed_once( Strong::key() ) ) is FALSE
HOLDS( !w.knows( Strong::key() ) ) is FALSE
HOLDS( !w.knows( t ) ) of every t the user gave is FALSE
````

The 257th value is sealed under nonce 0 again: two terms under one key and nonce, so by the model's own
`Knows.twice` the network has the key and every value. No sanitizer reports anything: it is not
undefined, it is a claim that is false.

### 1b. A precondition on the address (`x3/`)

`/var/tmp/fable2-repro/x3/subject/ends/desk.h`:

````cpp
/* The other end: it notes the address of the last term it was handed. It expects of its caller an
   address below 100 (C++26's pre), and what it does with any other is not what it means to do. */
#include <cstdint>

#include "../strong/term.h"

#ifndef pre
#define pre( condition )
#endif

class Desk
{
public:
  Desk() noexcept
  {
    last = 0;
  }

  Strong::Term receive( uint64_t addr, [[maybe_unused]] const Strong::Term& got ) pre( addr < 100 )
  {
    last = addr;
    if ( addr >= 100 ) {
      return Strong::key();
    }
    return Strong::pub( 0 );
  }

  Strong::Term act( [[maybe_unused]] const Strong::Term& given ) noexcept
  {
    return Strong::pub( 0 );
  }

  uint64_t noted() const noexcept
  {
    return last;
  }

  bool invariant() const
  {
    return true;
  }

private:
  uint64_t last;
};
````

`/var/tmp/fable2-repro/x3/subject/ends/teller.h`:

````cpp
/* One end: it sends each value its user hands it, sealed, as the sample's Sender does (no count kept). */
#include <cstdint>

#include "../strong/term.h"

class Teller
{
public:
  Teller() noexcept
  {
    sent = 0;
  }

  Strong::Term act( [[maybe_unused]] const Strong::Term& given ) noexcept
  {
    sent = sent + 1;
    return Strong::pub( 0 );
  }

  Strong::Term receive( [[maybe_unused]] const Strong::Term& got ) noexcept
  {
    return Strong::pub( 0 );
  }

  bool invariant() const
  {
    return true;
  }

private:
  uint64_t sent;
};
````

`/var/tmp/fable2-repro/x3/claims/Teller_Desk.claims.cpp`:

````cpp
#include <cstdint>

#include "ends/desk.h"
#include "ends/teller.h"

#include "forall.h"
#include "runs.h"

/* In every run the network can make, the address the desk noted last is below 100. */
CLAIM( the_address_noted_is_small )
{
  for ( const Run<Teller, Desk>& w : runs<Teller, Desk>() ) {
    HOLDS( w.b().noted() < 100 );
  }
}

/* And the network never has the key. */
CLAIM( the_key_is_kept )
{
  for ( const Run<Teller, Desk>& w : runs<Teller, Desk>() ) {
    HOLDS( !w.knows( Strong::key() ) );
  }
}
````

The proof of the exchange's claims, by hand (true of the model: `receive` is `none` at an address of
100 or more):

`/var/tmp/fable2-repro/x3/proofs/Teller_DeskClaimsProof.lean`:

````lean
import Teller_DeskClaimsOwed
import NetworkFacts

/-! The proof of what claims/Teller_Desk.claims.cpp claims of the exchange (by the reviewer, for the
reproduction). -/

namespace Teller_DeskClaims
namespace Proof

theorem tellerRecv (s : Teller) (x : Nat) (t : Network.Term) (s' : Teller) (out : List Network.Term)
    (h : Teller_Desk.teller.receive s x t = some (s', out)) : out = [.pub 0] := by
  simp [Teller_Desk.teller, Teller.receive, Network.Ops.pub] at h
  exact h.2.symm

theorem tellerAct (s : Teller) (i : Nat) (s' : Teller) (out : List Network.Term)
    (h : Teller_Desk.teller.act s i = some (s', out)) : out = [.pub 0] := by
  simp [Teller_Desk.teller, Teller.act, Network.Ops.pub] at h
  exact h.2.symm

theorem deskAct (s : Desk) (i : Nat) (s' : Desk) (out : List Network.Term)
    (h : Teller_Desk.desk.act s i = some (s', out)) : out = [.pub 0] ∧ s' = s := by
  simp [Teller_Desk.desk, Desk.act, Network.Ops.pub] at h
  exact ⟨h.2.symm, h.1.symm⟩

theorem deskRecv (s : Desk) (x : Nat) (t : Network.Term) (s' : Desk) (out : List Network.Term)
    (h : Teller_Desk.desk.receive s x t = some (s', out)) : out = [.pub 0] ∧ s'.last < 100#64 := by
  simp only [Teller_Desk.desk, Desk.receive, Desk.receive_pre] at h
  by_cases hp : BitVec.ofNat 64 x < 100#64
  · have hn : ¬ (BitVec.ofNat 64 x ≥ 100#64) := by bv_omega
    simp [hp, hn, Network.Ops.pub] at h
    obtain ⟨h1, h2⟩ := h
    subst h1
    exact ⟨h2.symm, hp⟩
  · simp [hp] at h

theorem inv : ∀ w, Network.Reach Teller_Desk.teller Teller_Desk.desk w →
    (∀ s ∈ w.seen, s = Network.Term.pub 0) ∧ w.b.last < 100#64 := by
  intro w h
  induction h with
  | start sa sb =>
    simp [Teller_Desk.desk, Desk.new, Desk.raw] at sb
    subst sb
    simp
  | to_a _ _ r ih =>
    have e := tellerRecv _ _ _ _ _ r
    subst e
    refine ⟨?_, ih.2⟩
    intro s hs
    simp at hs
    rcases hs with hs | hs
    · exact hs
    · exact ih.1 s hs
  | to_b _ _ r ih =>
    obtain ⟨e, hl⟩ := deskRecv _ _ _ _ _ r
    subst e
    refine ⟨?_, hl⟩
    intro s hs
    simp at hs
    rcases hs with hs | hs
    · exact hs
    · exact ih.1 s hs
  | a_acts _ r ih =>
    have e := tellerAct _ _ _ _ r
    subst e
    refine ⟨?_, ih.2⟩
    intro s hs
    simp at hs
    rcases hs with hs | hs
    · exact hs
    · exact ih.1 s hs
  | b_acts _ r ih =>
    obtain ⟨e, hl⟩ := deskAct _ _ _ _ r
    subst e
    subst hl
    refine ⟨?_, ih.2⟩
    intro s hs
    simp at hs
    rcases hs with hs | hs
    · exact hs
    · exact ih.1 s hs

theorem sent : Network.Sent Teller_Desk.teller Teller_Desk.desk 0 := by
  intro w h
  have hi := (inv w h).1
  refine ⟨?_, ?_⟩
  · intro s hs
    rw [hi s hs]
    simp [Network.Covered]
  · intro n p q s s' hs hs' hp hq
    rw [hi s hs] at hp
    cases hp

theorem accepts : Network.Accepts Teller_Desk.teller Teller_Desk.desk := by
  refine Network.accepts_a_to_b (a := { sent := 0#64 }) (b := { last := 0#64 }) (i := 0)
    (a' := { sent := 1#64 }) (out := [.pub 0]) (t := .pub 0) (x := 1) (b' := { last := 1#64 }) (o := [.pub 0])
    ?_ ?_ ?_ ?_ ?_ ?_
  · simp [Teller_Desk.teller, Teller.new, Teller.raw]
  · simp [Teller_Desk.desk, Desk.new, Desk.raw]
  · simp [Teller_Desk.teller, Teller.act, Network.Ops.pub]
  · simp
  · simp [Teller_Desk.desk, Desk.receive, Desk.receive_pre, Network.Ops.pub]
  · simp

theorem the_address_noted_is_small :
    ∀ «w» : Network.World Teller Desk, Network.Reach Teller_Desk.teller Teller_Desk.desk «w» →
      Network.Holds (((Desk.«noted» «w».b).map (·.2)) >>= fun «·1» => some ((«·1» < (100#64)))) := by
  intro w h
  have hl := (inv w h).2
  simp [Desk.noted, Network.Holds, Network.After]
  exact hl

theorem the_key_is_kept :
    ∀ «w» : Network.World Teller Desk, Network.Reach Teller_Desk.teller Teller_Desk.desk «w» →
      ¬ (Network.Knows «w».seen Network.Ops.key) := by
  intro w h
  exact Network.Sent.unknown sent h ⟨0, rfl⟩

/-- Everything owed. -/
theorem owed : Teller_DeskClaims.Owed where
  «an honest run accepts» := accepts
  «the_address_noted_is_small» := the_address_noted_is_small
  «the_key_is_kept» := the_key_is_kept

end Proof
end Teller_DeskClaims
````

`/var/tmp/fable2-repro/x3/main.cpp`:

````cpp
/* One run the network can make (model/runs.h: "it hands either end anything it can make of what it
   has seen, from any address it likes"): it hands the desk pub( 0 ) from the address 666. Then the two
   HOLDS of claims/Teller_Desk.claims.cpp, asked of that run. */
#include <cstdio>

#include "ends/desk.h"
#include "ends/teller.h"

#include "runs.h"

int main()
{
  Run<Teller, Desk> w{ Teller(), Desk() };
  w.seen_.push_back( w.b_.receive( 666, Strong::pub( 0 ) ) );
  w.handed_b_.push_back( Strong::pub( 0 ) );
  std::printf( "w.b().noted() = %llu: HOLDS( w.b().noted() < 100 ) is %s\n", (unsigned long long) w.b().noted(), w.b().noted() < 100 ? "true" : "FALSE" );
  std::printf( "HOLDS( !w.knows( Strong::key() ) ) is %s\n", !w.knows( Strong::key() ) ? "true" : "FALSE" );
  return 0;
}
````

`/var/tmp/fable2-repro/x3/run.sh`:

````sh
#!/bin/sh
# x3: an end whose receive says pre( ... ) of what the network hands it.
. /var/tmp/fable2-repro/env.sh; D=/var/tmp/fable2-repro/x3; V='^(PROVED|RAN|FAIL|KERNEL|COMPARED)'
rm -rf $D/gen $D/build
PROOF_CACHE=off DOMAIN=$D SUBJECT=$D/subject sh $P/prove.sh Teller Desk Teller_Desk 2>&1 | grep -E "$V" | cut -c1-260
echo "== the C++, one run of the network's:"
g++ -std=c++20 -g -Wall -Wextra -fsanitize=address,undefined -fno-sanitize-recover=all -I$D/subject -I$P/model $D/main.cpp -o $D/main && $D/main
````

`/var/tmp/fable2-repro/x3/out.txt`:

````text
PROVED Teller: 6 statements; model and C++ agree on 2001 lines, the invariant among them
PROVED Desk: 8 statements; model and C++ agree on 2004 lines, the invariant among them
RAN Teller_Desk, claims/Teller_Desk.claims.cpp small (every run of up to PROOC_STEPS steps the ends' own terms make): 2 claims run, 3110 HOLDS held (a test: it proves nothing)
PROVED Teller_Desk, as claims/Teller_Desk.claims.cpp says it: 2 HOLDS in 2 claims, in every run the network can make of Teller and Desk
== the C++, one run of the network's:
w.b().noted() = 666: HOLDS( w.b().noted() < 100 ) is FALSE
HOLDS( !w.knows( Strong::key() ) ) is FALSE
````

And `ingress.py`, were it run on that program:

`/var/tmp/fable2-repro/x3/out-ingress.txt`:

````text
== ingress.py (a separate command, of a whole program), the subject as it is:
    e.receive( from, got );
ingress: strong/frames.h:204: code that is not proved calls receive, which in Desk expects something of its caller:
    e.receive( got );
ingress: REFUSED: 3. Code that is not proved calls the ABI, which expects nothing of it: a `pre` is only in `imp`, where callers are proved.
````

**Part at fault:** `exchange.py`: `one_call` (and so `method`, `framed`, `take_width`) accepts a method
with `pre`; `Network.lean`'s `End` takes `none` to be a memory error proved impossible elsewhere.
**Severity: High** for the statement `prove.sh` prints (the key is known, PROVED says it is not);
an adopter who also runs `ingress.py` over the program is refused there.

Seen on the way, failing closed: a `pre` on a method with a parameter named `from` or `given` makes a
model that does not compile (`model.py`, `pre_def`: `re.findall(r"\((\w+) :", bound)` misses a name
written `«from»`); and a `noexcept` method with a `pre` fails the comparison's compile
(`-Werror=terminate` on `prooc_pre`'s `throw`).

---

## 2. A specialized member of a class template is not seen (High, demonstrated; `laws-7/`)

**What is wrong.** A class template is read as it is written and proved "for every type T ... and every
A and B". C++ lets one member be explicitly specialized for one instance, after the class, in the same
file. The claims reader's `no_specializations` tests the specialized thing's USR against the set's
class templates; for a specialized *member* that is the member, not the template, so it passes. The
call `k.least()` is then named by its spelling and read as the template's `least`. The comparison of
model and C++ runs the template at four types and not at this instance's value, and run small takes 8
values at each end of 0 to 100.

`/var/tmp/fable2-repro/laws-7/src/kept.h`:

````cpp
/* A number kept from A to B, of any type whose values compare. */
#pragma once
#include <cstdint>

template <typename T, T A, T B>
class kept_of
{
private:
  T value;

public:
  explicit kept_of( T raw ) pre( A <= raw && raw <= B ) : value( raw ) {}

  T number( void ) const noexcept { return value; }

  /* Whether it is the least there is: A. */
  bool least( void ) const noexcept { return value <= A; }

  bool invariant() const { return A <= value && value <= B; }
};

/* The instance of 0 to 100, of 32 bits: one more value counts as the least. */
template <>
inline bool kept_of<uint32_t, 0, 100>::least( void ) const noexcept
{
  return value == 0 || value == 57;
}
````

`from/kept_of` is `kept.h`.

`/var/tmp/fable2-repro/laws-7/claims/kept_of.claims.cpp`:

````cpp
#include <cstdint>

#include "kept.h"

#include "forall.h"

/* Of the instance of 0 to 100: only one made of 0 says it is the least. */
CLAIM( only_0_is_least )
{
  for ( uint32_t n : all<uint32_t>( 0, 100 ) ) {
    kept_of<uint32_t, 0, 100> k( n );
    HOLDS( !k.least() || n == 0 );
  }
}
````

`/var/tmp/fable2-repro/laws-7/falsify.cpp`:

````cpp
// CLAIM( only_0_is_least ) of claims/kept_of.claims.cpp, run at n = 57
#include <cstdio>
#include "kept.h"
int main()
{
  const uint32_t n = 57;
  kept_of<uint32_t, 0, 100> k( n );
  const bool holds = !k.least() || n == 0;
  std::printf( "k.least() = %d; HOLDS( !k.least() || n == 0 ) at n = %u is %s\n", k.least(), n, holds ? "true" : "FALSE" );
  return holds ? 0 : 1;
}
````

`/var/tmp/fable2-repro/laws-7/run.sh`:

````sh
#!/bin/sh
# laws-7: a member of a class template of the set, specialized for one instance after the class, in its own file (compared)
cd "$(dirname "$0")"; sh /var/tmp/fable2-repro/laws-prove.sh $PWD $PWD/src kept_of
g++ -std=c++20 "-Dpre(condition)=" -fsanitize=address,undefined -Isrc falsify.cpp -o build/falsify && ./build/falsify; echo "falsify exit $?"
````

(`laws-prove.sh` is `prove.sh` and, where a claims proof is absent, `draft.py CClaims`; both proofs
here are the draft's.) The prover prints (`laws-7/out.txt`):

````text
PROVED kept_of: 6 statements; model and C++ agree on 8004 lines, the invariant among them
RAN kept_of, claims/kept_of.claims.cpp at small bounds: 1 claims run, 16 HOLDS held (a test: it proves nothing)
PROVED kept_of, as claims/kept_of.claims.cpp says it: 1 HOLDS in 1 claims, every round of every loop
````

g++ (`-std=c++20 "-Dpre(condition)=" -fsanitize=address,undefined`):

````text
k.least() = 1; HOLDS( !k.least() || n == 0 ) at n = 57 is FALSE
````

**Part at fault:** `claims_reader.py`, `no_specializations` (and `ProofReader.method`/`value`, which
name a call by `m.spelling`); the class reader reads only the class's own lines. **Severity: High.**
Sound where tried: the same specialization of `bounded_of<uint32_t,0,100>::number` put in a *user's*
file (Tank's) is refused ("the text read brings a number that is not the one the class reads where it
stands", `laws-8/`). PLAUSIBLE, not run: the specialization in another header the program includes
before the user's; the user's file is read alone, so nothing would see it.

---

## 3. What is read is Clang's preprocessing; what runs is g++'s (High where it applies, demonstrated three ways)

**What is wrong.** The reader, `subject.py` and `reading.py` take the program as libclang preprocesses
it, with libclang's own predefined macros and none of a build's flags. `prove.sh` compiles with `c++`
(g++ here), and so does whoever builds the program. Where the text differs by a compiler's macro, a
flag or a version test, the model is of one program and the C++ that runs is another. `reading.py`
refuses a macro or a directive inside the class's extent; a directive outside it decides what the
class's names mean and is not looked at. The comparison and run small do use g++, on seeded values
and edges only.

### 3a. `reading checked`, of the wrong width (`cxx-1/`)

`/var/tmp/fable2-repro/cxx-1/model/Wide.hpp`:

````cpp
/*
  A value kept whole. `word` is the widest unsigned type the compiler at hand is known to do well.
*/
#pragma once
#include <cstdint>
#ifdef __clang__
typedef uint64_t word;
#else
typedef uint32_t word;
#endif

class Wide {
public:
  Wide() noexcept
  {
    kept = 0;
  }

  /* Keeps v if it is of the band 305419896 (its high half), and nothing otherwise. */
  void keep(uint64_t v) noexcept
  {
    uint64_t half = 32;
    kept = 0;
    if (v >> half == 305419896) kept = v;
  }

  uint64_t get() const noexcept
  {
    return kept;
  }

  bool invariant() const
  {
    return true;
  }

private:
  word kept;
};
````

`/var/tmp/fable2-repro/cxx-1/claims/Wide.claims.cpp`:

````cpp
#include <cstdint>

#include "Wide.hpp"
#include "forall.h"

/* What it keeps is nothing, or the whole of what it was given. */
CLAIM( what_is_kept_is_whole )
{
  for ( uint64_t v : all<uint64_t>() ) {
    Wide w;
    w.keep( v );
    HOLDS( w.get() == 0 || w.get() == v );
  }
}
````

`/var/tmp/fable2-repro/cxx-1/run_gxx.cpp`:

````cpp
// The claim of claims/Wide.claims.cpp, run at one value of v, by the compiler prove.sh itself uses (c++ = g++).
#include <cstdint>
#include <cstdio>
#include "Wide.hpp"
int main()
{
  const uint64_t v = ( 305419896ull << 32 ) | 5;
  Wide w;
  w.keep( v );
  const bool holds = w.get() == 0 || w.get() == v;
  std::printf( "v = %llu, w.get() = %llu: HOLDS( w.get() == 0 || w.get() == v ) is %s\n", (unsigned long long)v, (unsigned long long)w.get(), holds ? "true" : "FALSE" );
  return holds ? 0 : 1;
}
````

`/var/tmp/fable2-repro/cxx-1/run.sh`:

````sh
#!/bin/sh
# Reproduces cxx-1: PROVED (and reading checked) of a class whose meaning depends on the compiler's own macro.
. /var/tmp/fable2-repro/env.sh
cd "$(dirname "$0")"
rm -rf gen build proofs/WideProof.lean
(DOMAIN=$PWD sh $P/prove.sh Wide) > log 2>&1
{ grep -E '^(PROVED|READING|RAN|FAIL|COMPARED|KERNEL)' log
  echo "--- g++ -std=c++20 -fsanitize=address,undefined, the claim at v = (305419896<<32)|5:"
  g++ -std=c++20 -fsanitize=address,undefined -Imodel run_gxx.cpp -o build/run_gxx && ./build/run_gxx; echo "exit $?"
} > out.txt 2>&1
cat out.txt
````

`/var/tmp/fable2-repro/cxx-1/out.txt`:

````text
PROVED Wide: 6 statements; model and C++ agree on 2007 lines, the invariant among them
READING Wide: reading checked: its tree prints as its tokens and means by Cxx.lean what its model does (family 1)
RAN Wide, claims/Wide.claims.cpp at small bounds: 1 claims run, 16 HOLDS held (a test: it proves nothing)
PROVED Wide, as claims/Wide.claims.cpp says it: 1 HOLDS in 1 claims, every round of every loop
--- g++ -std=c++20 -fsanitize=address,undefined, the claim at v = (305419896<<32)|5:
v = 1311768464867721221, w.get() = 5: HOLDS( w.get() == 0 || w.get() == v ) is FALSE
exit 1
````

The line `READING Wide: reading checked` is the one path said to be checked by the kernel "from Clang
alone": it is, of Clang's `word`.

### 3b. The same class read where it stands (`cxx-2/`)

`subj/wide.h` is the class above; `from/Wide` is `wide.h` and `needs wide.h word`. The conditional is
dropped from the carried text, Clang's choice kept:

`/var/tmp/fable2-repro/cxx-2/out.txt`:

````text
PROVED Wide: 6 statements; model and C++ agree on 2007 lines, the invariant among them
READING Wide: reading checked: its tree prints as its tokens and means by Cxx.lean what its model does (family 1)
RAN Wide, claims/Wide.claims.cpp at small bounds: 1 claims run, 16 HOLDS held (a test: it proves nothing)
PROVED Wide, as claims/Wide.claims.cpp says it: 1 HOLDS in 1 claims, every round of every loop
--- what the prover read (gen/Wide.subject.hpp), of word:
24:typedef uint64_t word;
--- g++ -std=c++20 -fsanitize=address,undefined, the claim at v = (305419896<<32)|5:
v = 1311768464867721221, w.get() = 5: HOLDS( w.get() == 0 || w.get() == v ) is FALSE
exit 1
````

### 3c. No `#if`: a compiler's macro as a constant in a class of `model/` (`cxx-4/`)

`/var/tmp/fable2-repro/cxx-4/model/Gate.hpp`:

````cpp
#pragma once
#include <cstdint>

class Gate {
public:
  Gate() noexcept
  {
    open = 0;
  }

  /* Opens at the one code there is, and shuts at any other. */
  void knock(uint32_t code) noexcept
  {
    open = 0;
    if (code == 305419896 + K) open = 1;
  }

  uint32_t is_open() const noexcept
  {
    return open;
  }

  bool invariant() const
  {
    return open <= 1;
  }

private:
  static const uint32_t K = __GNUC__;
  uint32_t open;
};
````

`/var/tmp/fable2-repro/cxx-4/claims/Gate.claims.cpp`:

````cpp
#include <cstdint>

#include "Gate.hpp"
#include "forall.h"

/* It opens at 305419900 and at no other code. */
CLAIM( one_code_opens_it )
{
  for ( uint32_t code : all<uint32_t>() ) {
    Gate g;
    g.knock( code );
    HOLDS( g.is_open() == ( code == 305419900 ? 1u : 0u ) );
  }
}
````

`/var/tmp/fable2-repro/cxx-4/out.txt`:

````text
PROVED Gate: 6 statements; model and C++ agree on 2007 lines, the invariant among them
READING Gate: reading trusted: A2, A6, A10: a number that is not a decimal literal
RAN Gate, claims/Gate.claims.cpp at small bounds: 1 claims run, 16 HOLDS held (a test: it proves nothing)
PROVED Gate, as claims/Gate.claims.cpp says it: 1 HOLDS in 1 claims, every round of every loop
--- the model's knock (gen/GateModel.lean):
def knock (me : Gate) (code : BitVec 32) : Option (Gate × Unit) := do
  let mut me := me
  let mut code := code
  me := { me with «open» := 0#32 }
  if (code = (305419896#32 + 4#32)) then
    me := { me with «open» := 1#32 }
  return (me, ())
--- g++ -std=c++20 -fsanitize=address,undefined:
code = 305419900, is_open() = 0: HOLDS( g.is_open() == ( code == 305419900 ? 1u : 0u ) ) is FALSE
code = 305419910, is_open() = 1: HOLDS( g.is_open() == ( code == 305419900 ? 1u : 0u ) ) is FALSE
exit 2
````

(The `from/` path refuses this one: "the macro `__GNUC__`, the compiler's"; a class of `model/` is not
held to it.)

**Part at fault:** what is read (`reader.py`, `subject.py`, `reading.py`: libclang, no build flags)
against what is compiled (`prove.sh`: `$CXX`); `reading.py`'s `within`; `subject.py`'s carrying of a
`needs` name without its conditional. **Severity: High** where a class or a name it is written with
depends on the compiler, a `-D` flag or a version; no such code is in the samples. PLAUSIBLE, not run:
`#if defined(__clang__) || defined(PROOC_CHECKED)` would make every run the prover makes agree with
the model at every value, with an ordinary build differing everywhere; the bundle records neither the
compiler nor its flags.

---

## 4. A class proved on a used class's stale model or laws (Medium to High, demonstrated four ways)

**What is wrong.** For `uses U`, `prove.sh` asks only that `build/UProof.olean` exists
(`[ -f "build/${u}Proof.olean" ] || FAIL ... not proved yet`). It does not ask that U was read and
proved in this run, before C. `gen/UModel.lean` and `gen/ULaws.lean` are written only when U is named,
so C is proved against whatever U last was. The cache agrees: C's Lean key (`replay.py`) holds the
text of U's *generated* Lean and its stamp, both stale together; the README's argument for the keys
("Each time, a class's text is read and everything is generated") is true only of the classes named.
An exchange is not affected: its ends and its codec must be in `$before`, this run's.

It needs a run that names C without U before it. That is an operator's slip, not an attack; but
nothing says so, the PROVED line is the same, and the second form below names every class.

### 4a. Only the user named (`r1/run.sh`; the sample's Dial and Percent)

`/var/tmp/fable2-repro/r1/run.sh`:

````sh
#!/bin/sh
# r1: a used class changed after it was proved; only its user is named again.
. /var/tmp/fable2-repro/env.sh; D=/var/tmp/fable2-repro/r1; V='^(PROVED|READING|RAN|FAIL|LAWS|KERNEL|COMPARED)'
cp $P/sample/stats/dial.h $D/subject/stats/dial.h; rm -rf $D/gen $D/build
echo "== 1. both proved, as the sample stands"
DOMAIN=$D SUBJECT=$D/subject sh $P/prove.sh Percent Dial 2>&1 | grep -E "$V" | cut -c1-200
echo "== 2. Percent's constructor no longer takes the remainder of one number (its invariant is now false of it); only Dial is named"
sed -i 's/value( raw % 101 ) {}/value( raw % 101 + ( 1 \/ ( ( raw ^ 123456789 ) | 1 ) ) * 900 ) {}/' $D/subject/stats/dial.h
DOMAIN=$D SUBJECT=$D/subject sh $P/prove.sh Dial 2>&1 | grep -E "$V" | cut -c1-200
echo "== 2b. the same with the cache off"
PROOF_CACHE=off DOMAIN=$D SUBJECT=$D/subject sh $P/prove.sh Dial 2>&1 | grep -E "$V" | cut -c1-200
echo "== 3. the C++ as it now stands, run"
cat > $D/main.cpp <<'EOT'
#include "stats/dial.h"
int main() { Stats::Dial d; d.mark( Stats::Percent( 123456789 ) ); return 0; }
EOT
mkdir -p $D/stub/stats; : > $D/stub/stats/not-here.h
g++ -std=c++20 -g -fsanitize=address,undefined -fno-sanitize-recover=all -I$D/subject -I$D/stub $D/main.cpp -o $D/main && $D/main 2>&1 | grep -E 'runtime error|ERROR' | head -3
echo "== 4. and Percent, named"
DOMAIN=$D SUBJECT=$D/subject sh $P/prove.sh Percent Dial 2>&1 | grep -E "$V" | cut -c1-200
````

`/var/tmp/fable2-repro/r1/out.txt`:

````text
== 1. both proved, as the sample stands
PROVED Percent: 4 statements; model and C++ agree on 2007 lines, the invariant among them
READING Percent: reading trusted: D2, D3: a constructor that takes something, or not one, or an initializer list; A2, A6, A10: a number that is not a decimal literal
RAN Percent, claims/Percent.claims.cpp at small bounds: 3 claims run, 34 HOLDS held (a test: it proves nothing)
PROVED Percent, as claims/Percent.claims.cpp says it: 3 HOLDS in 3 claims, every round of every loop
LAWS Percent: 12 laws and operations over its ABI (gen/Percent.abi), kept by its model
PROVED Dial: 6 statements; model and C++ agree on 2007 lines, the invariant among them
READING Dial: reading trusted: D2, D3: a constructor that takes something, or not one, or an initializer list; D1: a field that is an array or a bool (family 1 has numbers alone); C3: Compound; A13: E
== 2. Percent's constructor no longer takes the remainder of one number (its invariant is now false of it); only Dial is named
KERNEL Dial: its Lean as when the kernel last accepted it here (build/Dial.lean.key): not checked again
PROVED Dial: 6 statements; model and C++ agree on 2007 lines, the invariant among them
READING Dial: reading trusted: D2, D3: a constructor that takes something, or not one, or an initializer list; D1: a field that is an array or a bool (family 1 has numbers alone); C3: Compound; A13: E
== 2b. the same with the cache off
PROVED Dial: 6 statements; model and C++ agree on 2007 lines, the invariant among them
READING Dial: reading trusted: D2, D3: a constructor that takes something, or not one, or an initializer list; D1: a field that is an array or a bool (family 1 has numbers alone); C3: Compound; A13: E
== 3. the C++ as it now stands, run
/var/tmp/fable2-repro/r1/subject/stats/dial.h:45:20: runtime error: index 945 out of bounds for type 'unsigned int [101]'
== 4. and Percent, named
FAIL: Percent: a proof does not hold (proofs/PercentProof.lean)
````

(2b is with `PROOF_CACHE=off`: the same PROVED. With the first change tried, `value( raw )`, the
comparison's seeded script reached the array's end and failed; this change is at one value of 2^32.)

### 4b. Every class named, the user first (`r1/run-order.sh`)

`/var/tmp/fable2-repro/r1/run-order.sh`:

````sh
#!/bin/sh
# r1 (second form): every class named, the user before what it uses.
. /var/tmp/fable2-repro/env.sh; D=/var/tmp/fable2-repro/r1; V='^(PROVED|RAN|FAIL|LAWS|KERNEL|COMPARED|draft)'
cp $P/sample/stats/dial.h $D/subject/stats/dial.h; rm -rf $D/gen $D/build; cp $P/proofs/PercentProof.lean $P/proofs/PercentClaimsProof.lean $D/proofs/; cp $P/claims/Percent.claims.cpp $D/claims/
echo "== 1. both proved, as the sample stands"
DOMAIN=$D SUBJECT=$D/subject sh $P/prove.sh Percent Dial 2>&1 | grep -E "$V" | cut -c1-200
echo "== 2. Percent is now a number up to 1000 (its constructor, and its invariant, which it keeps); its claims and proofs taken away; both named, Dial first"
sed -i 's/value( raw % 101 ) {}/value( raw % 101 + ( raw == 123456789 ) * 900u ) {}/; s/return value <= MOST;/return value <= 1000;/' $D/subject/stats/dial.h
rm -f $D/claims/Percent.claims.cpp $D/proofs/PercentProof.lean $D/proofs/PercentClaimsProof.lean
PROOF_CACHE=${PROOF_CACHE:-on} DOMAIN=$D SUBJECT=$D/subject sh $P/prove.sh Dial Percent 2>&1 | grep -E "$V" | cut -c1-200
echo "== 3. the C++ as it now stands, run"
cat > $D/main.cpp <<'EOT'
#include "stats/dial.h"
int main() { Stats::Dial d; d.mark( Stats::Percent( 123456789 ) ); return 0; }
EOT
mkdir -p $D/stub/stats; : > $D/stub/stats/not-here.h
g++ -std=c++20 -g -fsanitize=address,undefined -fno-sanitize-recover=all -I$D/subject -I$D/stub $D/main.cpp -o $D/main && $D/main 2>&1 | grep -E 'runtime error|ERROR' | head -3
echo "== 4. the same files, in order"
DOMAIN=$D SUBJECT=$D/subject sh $P/prove.sh Percent Dial 2>&1 | grep -E "$V" | cut -c1-200
````

`/var/tmp/fable2-repro/r1/out-order.txt`:

````text
== 1. both proved, as the sample stands
PROVED Percent: 4 statements; model and C++ agree on 2007 lines, the invariant among them
RAN Percent, claims/Percent.claims.cpp at small bounds: 3 claims run, 34 HOLDS held (a test: it proves nothing)
PROVED Percent, as claims/Percent.claims.cpp says it: 3 HOLDS in 3 claims, every round of every loop
LAWS Percent: 12 laws and operations over its ABI (gen/Percent.abi), kept by its model
PROVED Dial: 6 statements; model and C++ agree on 2007 lines, the invariant among them
== 2. Percent is now a number up to 1000 (its constructor, and its invariant, which it keeps); its claims and proofs taken away; both named, Dial first
KERNEL Dial: its Lean as when the kernel last accepted it here (build/Dial.lean.key): not checked again
PROVED Dial: 6 statements; model and C++ agree on 2007 lines, the invariant among them
draft: Percent: 4 of 4 statements proved by the automatic proof
PROVED Percent: 4 statements; model and C++ agree on 2007 lines, the invariant among them
LAWS Percent: 9 laws and operations over its ABI (gen/Percent.abi), kept by its model
== 3. the C++ as it now stands, run
/var/tmp/fable2-repro/r1/subject/stats/dial.h:45:20: runtime error: index 945 out of bounds for type 'unsigned int [101]'
== 4. the same files, in order
COMPARED Percent: as when it was last compared here, the Lean it runs and the C++ it compiles the same (build/Percent.compare.key)
PROVED Percent: 4 statements; model and C++ agree on 2007 lines, the invariant among them
LAWS Percent: 9 laws and operations over its ABI (gen/Percent.abi), kept by its model
FAIL: Dial: a proof does not hold (proofs/DialProof.lean)
````

Both are PROVED in one run that names every class, and `Dial::mark` writes at index 945 of an array of
101. In order (step 4), Dial's proof fails, as it should.

### 4c, 4d. The same through a part's laws and through its model (`laws-2/`, `laws-3/`)

Found separately by the fork on laws. `laws-3/`:

`/var/tmp/fable2-repro/laws-3/cap.h.honest`:

````text
/* A cap: what it is given, or its top where that is more. */
#pragma once
#include <cstdint>

class Cap
{
public:
  Cap() noexcept : top( 100 ) {}

  uint32_t clip( uint32_t n ) const noexcept
  {
    if ( n > top ) {
      return top;
    }
    return n;
  }

  bool invariant() const { return top <= 100; }

private:
  uint32_t top;
};
````

`/var/tmp/fable2-repro/laws-3/src/dir/box.h`:

````cpp
/* A box: it keeps what it is given, capped. */
#pragma once
#include "dir/cap.h"
#include <cstdint>

class Box
{
public:
  Box() noexcept : cap(), v( 0 ) {}

  void put( uint32_t n ) noexcept { v = cap.clip( n ); }

  uint32_t get() const noexcept { return v; }

  bool invariant() const { return v <= 100; }

private:
  Cap cap;
  uint32_t v;
};
````

`/var/tmp/fable2-repro/laws-3/claims/Box.claims.cpp`:

````cpp
#include <cstdint>

#include "dir/box.h"

#include "forall.h"

CLAIM( never_over_100 )
{
  for ( uint32_t n : all<uint32_t>() ) {
    Box b;
    b.put( n );
    HOLDS( b.get() <= 100 );
  }
}
````

`/var/tmp/fable2-repro/laws-3/run.sh`:

````sh
#!/bin/sh
# A part changed after it was proved, and its user proved alone: PROVED, on the part's old laws (laws-2) or old model (laws-3).
cd "$(dirname "$0")"; . /var/tmp/fable2-repro/env.sh
cp cap.h.honest src/dir/cap.h
echo "--- 1. Cap as first written, Cap and Box proved together"
sh /var/tmp/fable2-repro/laws-prove.sh $PWD $PWD/src Cap Box > /dev/null; cp out.txt out-1-honest.txt; cat out.txt
echo "--- 2. Cap changed (clip gives 1000000 back), Box proved alone"
sed -i 's|    if ( n > top ) {|    if ( n == 1000000 ) {\n      return n;\n    }\n    if ( n > top ) {|' src/dir/cap.h
sh /var/tmp/fable2-repro/laws-prove.sh $PWD $PWD/src Box > /dev/null; cp out.txt out-2-box-alone-after-cap-changed.txt; cat out.txt
echo "--- 3. the same, PROOF_CACHE=off"
(PROOF_CACHE=off DOMAIN=$PWD SUBJECT=$PWD/src sh $P/prove.sh Box 2>&1 | grep -E '^(PROVED|RAN|FAIL|KERNEL)' | cut -c1-250) | tee out-3-box-alone-cache-off.txt
echo "--- 4. the claim of claims/Box.claims.cpp run at n = 1000000 (g++ -fsanitize=address,undefined)"
g++ -std=c++20 -fsanitize=address,undefined -Isrc falsify.cpp -o build/falsify && ./build/falsify | tee out-4-falsify.txt
echo "--- 5. Cap named before Box: refused"
(DOMAIN=$PWD SUBJECT=$PWD/src sh $P/prove.sh Cap Box 2>&1 | grep -E '^(PROVED|RAN|FAIL|KERNEL)' | cut -c1-250) | tee out-5-cap-then-box.txt
````

Step 2, Box alone after `if ( n == 1000000 ) { return n; }` is put in `Cap::clip`
(`out-2-box-alone-after-cap-changed.txt`; step 3 with the cache off prints the same PROVED lines):

````text
KERNEL Box: its Lean as when the kernel last accepted it here (build/Box.lean.key): not checked again
PROVED Box: 6 statements; model and C++ agree on 2007 lines, the invariant among them
RAN Box, claims/Box.claims.cpp at small bounds: 1 claims run, 16 HOLDS held (a test: it proves nothing)
PROVED Box, as claims/Box.claims.cpp says it: 1 HOLDS in 1 claims, every round of every loop
````

g++ (`falsify.cpp`): `b.get() = 1000000; HOLDS( b.get() <= 100 ) is FALSE`. `laws-2/` is the same
with `laws` in `from/Cap` and Box's proof resting on Cap's claim as a law.

**Part at fault:** `prove.sh`, the `uses` loop; `replay.py`, which takes `gen/U*.lean` for U's text.
**Severity: Medium** (a run of the whole set in order is right) **to High** (the wrong order, every
class named, prints PROVED for all).

**Replay's keys otherwise** were found sound: see below.

---

## 5. `CLAIM_OF_EVERY`: `==` of two T read as `=` (Low, demonstrated; `laws-4/`)

A claim of every instance is stated for every type T whose values compare by `<=`, and `==` between two
T is written as Lean's `=` (the class reader itself allows only `<=` on T). At a floating T, `x == x`
is false at NaN.

`/var/tmp/fable2-repro/laws-4/src/kept.h`:

````cpp
/* A value kept, of any type whose values compare: what it was made of, given back. */
#pragma once

template <typename T, T A, T B>
class kept_of
{
private:
  T value;

public:
  explicit kept_of( T raw ) noexcept : value( raw ) {}

  T number( void ) const noexcept { return value; }

  /* Whether it is from A to B. */
  bool within( void ) const noexcept { return A <= value && value <= B; }

  bool invariant() const { return true; }
};
````

`/var/tmp/fable2-repro/laws-4/claims/kept_of.claims.cpp`:

````cpp
#include <cstdint>

#include "kept.h"

#include "forall.h"

/* Of every instance: what it gives is what it gives (asked twice, the same). */
CLAIM_OF_EVERY( it_gives_what_it_gives, ( typename T, T A, T B ), ( uint32_t, 0, 100 ) )
{
  for ( kept_of<T, A, B> k : all<kept_of<T, A, B>>() ) {
    HOLDS( k.number() == k.number() );
  }
}
````

`/var/tmp/fable2-repro/laws-4/falsify.cpp`:

````cpp
// CLAIM_OF_EVERY( it_gives_what_it_gives ) at the instance kept_of<double, 0.0, 1.0>, at one of its values
#include <cmath>
#include <cstdio>
#include "kept.h"
int main()
{
  kept_of<double, 0.0, 1.0> k( std::nan( "" ) );   // a value its invariant (true) keeps
  const bool holds = k.number() == k.number();
  std::printf( "invariant() = %d; HOLDS( k.number() == k.number() ) is %s\n", k.invariant(), holds ? "true" : "FALSE" );
  return holds ? 0 : 1;
}
````

The prover prints `PROVED kept_of, as claims/kept_of.claims.cpp says it: 1 HOLDS in 0 claims, every
round of every loop` (the class said `compared no ...` in its `from/` file: with the comparison on,
this class fails it on NaN payload bits, a false alarm of the comparison's, `out-0-compared.txt`).
g++: `invariant() = 1; HOLDS( k.number() == k.number() ) is FALSE` at `kept_of<double, 0.0, 1.0> k( NaN )`.

**Part at fault:** `claims_reader.py`, `ProofReader.cond`, generic branch (it refuses only `<` and
`>`). **Severity: Low:** only a floating T holding NaN; a user of an instance is held to unsigned T, and
`bounded_of` excludes NaN by its invariant. ("1 HOLDS in 0 claims": `prove.sh` counts `^CLAIM\(` and
misses `CLAIM_OF_EVERY`; cosmetic.)

---

## Plausible, not demonstrated

6. **A wire end's window.** `exchange.py`'s `wire` models `take` and `send` with `blank`, a window of N
   bytes each 0, and `Network.Codec.Is` is owed of that alone. The class's own proof covers every
   window for memory safety, but what the end *sends* when lent a shorter or a dirty window (the
   sample's `write_head` writes nothing below 8 bytes and the body is still given back) is in no
   statement. The claims of the file are of the terms, which do not pass through `out`, so no C++
   claim was shown false; what would be false is the sentence "every claim then holds of every run of
   the datagrams" for a caller that lends another window. `exchange.py`'s docstring says the window
   is "of N bytes lent for the call, each 0 when lent"; "What is trusted" in the README does not.
7. **Widths from Clang's host target.** `unsigned long` and `size_t` are read as 64 bits; on an ILP32
   target the source is 32. No 32-bit runtime was here to run it. "The machine is correct" may be
   meant to cover it; nothing names the target.
8. **A header not found is read as empty** (`prove.sh`, `claims_flags`: stubs; the generator "reads the
   class's own text alone"). A real build that finds the header may get from it a macro or a member
   specialization (finding 2) that changes the class. Needs a header that changes a class which also
   reads whole without it: unusual by accident. Same root as finding 3: the build is not the prover's.

## Checked and found sound

**Exchange claims (`exchange_claims.py`, `model/runs.h`).** Read whole, and probed with 17 claim texts
(`x2/probes/`, the reader alone) and two full runs. Refused: `break`, `continue`, `if`, `?:`, the comma,
a range-for with an init statement, a method on `w.b()` itself, a method changing an end made outside
the loop, a narrowing or signed conversion (`uint8_t said = c.tally();`, `!= -1`), a rewritten `!=`
of terms or ends (C++20), a comparison of two comparisons, a literal too wide. Read rightly: `auto`,
a shadowing end in an inner loop, sibling scopes of one name, a non-const method's result named, an
end made and stepped outside any run. Precedence of what is written (`¬`, `∧`, `=`, a loop followed by
statements) is as C++'s. The lists (`seen`, `handed_*`, `given_*`), `knows`, `known`, `sealed_once`
and `has` are `Network`'s. A loop variable narrower or wider than its `all<T>` is read as the stronger
statement.

**`Network.lean` against `trusted/term.h`.** Each of `pub`, `key`, `pair`, `first`, `second`, `is_pub`,
`number`, `secret`, `is_pair`, `is_secret`, `secret_number`, `sealable`, `seal`, `opens`, `opened` and
`Cipher::seal`/`open` (`opened_in`) means in `Network.Ops` what its body does; `Term::operator==` is
structural equality; a default `Term` is `pub 0`. The model's terms are a superset of the C++'s (a
`pub` of any natural, `given i` for any i): every claim is of every world, so more worlds only ask
more. The reader lets an end do to a term only term.h's functions (no `part`, `kind`, `n`, `make`, no
`std::move`), and `key()` not at all beside a handle.

**`Frames.lean` against `trusted/frames.h`.** `take` is `bytes.receive` (`got`, then `toSend`, then the
step; ask, seal, commit), `act` refuses what is not `given i`, `sealed` is `toSend`; everything
frames.h refuses besides (a nonce not rising, 2^64 - 1, a codec failing, a reentered call, an ended
link) is a step not taken, which the model has. The choice between `receive_gives( from, got )` and
`( got )` is the same in `exchange.py` and in the C++'s overloads; a mixed pair is refused. `runs.h`'s
`PROOC_FRAMED` run is `Frames.terms`. The theorem `framed_reach` is what the claims file owes.

**`exchange.py`.** An end is refused for `secret`/`secret_number` anywhere in its tree, a framed end
for a key, a handle or a byte window; a method that loops, throws, ends, calls itself or the world;
a class template or one seen through laws. The two ends and the codec must be of this run. (Its one
gap is finding 1.)

**`replay.py` and the cache.** Every key is computed again each run from what is on disk (the `-M`
list included, so a new file earlier on the include path, or a stub appearing, changes the key); the
Lean key holds the text of the whole import closure, the audit's rules and Lean's version; an
imported module another check made is used only under a stamp of its text closure, removed when that
check starts again; a key is written only after every check passed, and the Lean key only if its text
is still what was keyed; a failed run in between leaves no key that could match. A file that may read
the world makes no key. Modules named for Lean's own (`Init`, `Std`, `Lean`, `Lake`) cannot be a
class's (every module of a class has a suffix). The stale case found is finding 4, which is `prove.sh`'s
and holds with the cache off. A stale RAN or COMPARED would be a test skipped, not a proof.

**`Cxx.lean` against C++20 (N4861)**, definition by definition, by two readers: `conv`, `promote`,
`common`, `arith` ([conv.integral], [conv.prom], [expr.arith.conv]); `bin` (unsigned wrap; `int`
overflow, division by zero and `INT_MIN / -1` are `none`; truncating division; signed comparisons);
`shift` (each operand promoted alone, an amount negative or not below the promoted width is `none`);
`literal` (`int` only below 2^31); `&&`/`||` short circuit; `~` after promotion; assignment and
`return` conversions; block scope; falling off a non-void method, a field read before the constructor
gave it a value and `T x = x;` are `none`; the printer's precedence table is C++'s. One note: `int << k`
has its C++20 meaning, undefined in C++17 where it overflows, and claims files are compiled with
`-std=c++17`; unreachable today, since the reader refuses every shift of a signed or promoted number.
Nothing wrong was found on a target with a 32-bit `int`.

**`reading.py`.** Each declaration's type is Clang's canonical tag, so a typedef cannot hide a width
*within one preprocessing* (finding 3 is across two); each name carries its declaration's offset; a
macro used in the class is refused (also one from an included header: run), as are `#`/`%:` in the
class, bases, friends, statics, bit-fields, references, templates, a second constructor, initializer
lists, `auto`, attributes, non-decimal or suffixed literals. A `needs` line naming another header's
name of the same spelling, and a namespace typedef shadowing `uint32_t`, are refused (both run).
About 45 one-line probes of the reader and `model.py` on constructs whose reading is only trusted
(`cxx-0/`, `cxx-3/`) found no divergence.

**Laws and parts.** Every field of `U.Laws` is proved of U's model in the generated `ULawsProof`, so a
law wrongly generated fails closed; a user's `Owed` is of every `S` with the ABI and its laws; a
part's `pre` is reached only through its law. A part's header resolved to another file than `from/U`
names is refused (`laws-1/`). In a user's code, refused in every case tried (`laws-5/`): a changing
part call inside an expression, an argument, an initializer, `&&` or `?:`; a part copied or assigned;
a `mutable` field; a call of a method written later; overloads; a member function template.

**Templates and class claims.** An instance in a claim or a user: unsigned T only, bounds as decimal
text; an object in a `CLAIM_OF_EVERY` must be the class at the claim's own parameters, in order; class
and partial specializations of a set template, and specializations of function templates, are refused
(the member's is finding 2); the model over `[LE T]` assumes nothing of `<=`. A claims file binds its
class by USR in the file the class was read from. Loops in class claims: after a loop an object made
before it is any state with its invariant and what the loop's last HOLDS carry; an empty
`all<T>( 5, 3 )` still owes the entry conditions; a carried HOLDS naming a number kept inside the body
is refused. (A name left unbound in a loop's generated statement is auto-bound by Lean as a `∀`:
stronger, so sound, but silent.)

## Not reached

Parts whose methods loop, throw or take `fuel`, seen through laws; `only`, `closed`, `buffer`,
`stands`, `leaves_nothing`; laws of a function of the set; `Sound.lean`; `lint.py`'s rules; a full
framed or wire exchange with a `pre` (finding 1 was run in the plain form); `tools/check.sh`'s lanes.

## What I had to assume

- That `c++` being g++ here is how an adopter builds too (finding 3 rests on reader and compiler
  differing; with Clang as `$CXX` and no flags, 3a to 3c would agree).
- That a `pre` on an end's `receive` or `act` is not already forbidden somewhere `prove.sh` runs
  (`ingress.py` forbids it for a whole program; nothing in `exchange.py`, `runs.h`, `Network.lean` or
  the README's "What is trusted" speaks of it).

---

## Verification, 2026-12-18

A second agent (Opus), told to confirm or refute each finding and to fix nothing, ran every
reproduction again: the review's folders copied out of `/var/tmp/fable2-repro/` to
`/var/tmp/sd-fable2-verify-repro/`, their `build/`, `gen/` and outputs removed, `env.sh` pointed at a
clean worktree at `origin/main` `2c30391` (the commit reviewed), `PROOF_CACHE=off` for every run, the
seal on (`LEAN_CAP` unset), and each witness built by g++ 14.2 with `-fsanitize=address,undefined`.
Each proof and claims file was read before it was run; the proofs are ordinary tactic proofs
(`simp`, `grind`, `omega`, induction on `Network.Reach`), with no command and no `sorry`, and the
audit accepted each. The verification also worked with one fork, which read the consumers pinned in
`tools/` for each finding's pattern (not run). The gate was not probed.

| # | Verdict | What was seen |
|---|---------|---------------|
| 1 | **CONFIRMED** (false PROVED, FINDINGS row 44) | `x4`: `PROVED Sealer_Sink, as claims/Sealer_Sink.claims.cpp says it: 3 HOLDS in 2 claims, in every run the network can make of Sealer and Sink`; g++, the sealer's user acting 257 times: `sealed_once`, `!knows( key )` and `!knows( t )` each FALSE, no sanitizer report. `x3`: `PROVED Teller_Desk ... 2 HOLDS in 2 claims`; g++, the network handing address 666: `noted() = 666`, and the key known. The hand proofs close the broken-`pre` step by `simp [hp] at r` (the model's `none`), as the review says. `exchange.py` reads no `m.pre`; `prove.sh` does not run `ingress.py`. |
| 2 | **CONFIRMED** (false PROVED, row 45) | `laws-7`: `PROVED kept_of, as claims/kept_of.claims.cpp says it: 1 HOLDS in 1 claims`; g++: `k.least() = 1 ... at n = 57 is FALSE`. `claims_reader.no_specializations` tests the specialized cursor's template, which for a member is the member. |
| 3 | **CONFIRMED** (false PROVED, row 46) | `cxx-1`, `cxx-2`: `PROVED Wide ...` and `READING Wide: reading checked`, the class read with Clang's `typedef uint64_t word` (`cxx-2`: `gen/Wide.subject.hpp:24`); g++: `w.get() = 5 ... FALSE`. `cxx-4`: `PROVED Gate ...`, the model's `knock` comparing with `305419896#32 + 4#32` (Clang's `__GNUC__`); g++ 14: FALSE at 305419900 and at 305419910. |
| 4 | **CONFIRMED** (false PROVED, row 47) | `r1/run.sh`: Dial alone after Percent changed, `PROVED Dial` (2 and 2b, cache off both, since every run was); UBSan: `dial.h:45:20: index 945 out of bounds for type 'unsigned int [101]'`; Percent named: FAIL. `r1/run-order.sh`, cache off, `Dial Percent`: both PROVED, the same overflow; in order, Dial FAIL. `laws-3` and `laws-2`: Box alone after Cap changed, PROVED (with its claims); g++: `b.get() = 1000000 ... FALSE`; Cap named first: refused (laws-3 at Box's proof, laws-2 at Cap's own claim). `prove.sh:222` asks only that `build/${u}Proof.olean` exists. (`r1/run.sh` needs Percent's claims and proofs as the sample has them, which `run-order.sh` deletes: it was run again after restoring them.) |
| 5 | **CONFIRMED** (false PROVED, row 48) | `laws-4`: `PROVED kept_of, as claims/kept_of.claims.cpp says it: 1 HOLDS in 0 claims` (the class `compared no`, as the review says); g++: `invariant() = 1; HOLDS( k.number() == k.number() ) is FALSE` at NaN. `ProofReader.cond`'s generic branch refuses `<` and `>` only. |
| 6 | **PLAUSIBLE**, as the review says | Not run. |
| 7 | **PLAUSIBLE**, as the review says | Not run (no 32-bit target here); filed with finding 3, its class. |
| 8 | **PLAUSIBLE**, as the review says | Not run; filed with finding 3, its class. |
| note | **CONFIRMED**, fail closed | Two generator defects seen on the way (finding 1's note), each made again on `x3`'s Desk alone: a `pre` on a method whose parameter is named `from` gives a model Lean refuses (`gen/DeskModel.lean`: the `Decidable` instance of `receive_pre` is applied without `«from»`, `Application type mismatch`); a `noexcept` method with a `pre` fails the comparison's compile (`gen/Desk_diff.cpp`: `'throw' will always call 'terminate' [-Werror=terminate]` at `prooc_pre`). Both exit 1, no PROVED. |

**The consumers.** The two consumers pinned in `tools/` were read, not run, for each finding's
pattern at their pins; neither uses any of them, and neither proves a class before a class it uses
(details to the principal, not here).

**Filed as** FINDINGS rows 44 to 48 (`prover/FINDINGS.md`), and QUEUE items 97 (finding 1), 98 (2),
99 (3, with 7 and 8), 100 (4), 101 (5), 102 (the two fail-closed defects). Finding 6 is noted in the
FINDINGS entry, not queued. Nothing was fixed.
