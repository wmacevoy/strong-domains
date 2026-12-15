# Fresh review of Strong::Frames, branch `frames-hold` at a792705 (2026-12-15)

A review by Claude Opus 5.5, standing in for Codex, which now refuses this material. I did not write
the change. My own findings were written (below, "Findings") before I opened
`docs/reviews/2026-12-15-codex-frames.md`; the section after them says which Codex raised and whether
its eighteen findings are closed. Read: `git diff origin/main origin/frames-hold`, `Network.lean`,
`Frames.lean`, `trusted/frames.h`, `trusted/term.h`, `reader.py`, `exchange.py`, `model/runs.h`,
`frames/check.sh`, the README's Frames sections, the sample ends and claims. Not read: the 1416 lines
of `frames/FieldsCodeProof.lean` (the kernel checks them; I checked only their axioms, via check.sh).

**Verdict: hold.** Finding 1 is a hole in the trusted part made by this branch: the new term
operations let an end turn a user's value into a public number the network model cannot follow, so a
secrecy claim is proved and false. Finding 2: what the adopter section promises of the codec is owed
by no tool for an adopter.

## Runs

- `frames/check.sh` (local; no burst server up): green, 52 s. "Frames.lean whole (12 theorems, Lean's
  axioms only), the sample codec's C++ proved to be its pe and pd, a codec swapping two fields refused,
  a misframing wrapper refused, a misframing end refused, a forgetful sender over the wrapper false
  run small, frames.h run, and the rule's red cases (16 cases)".
- Narrow check, `prove.sh Head Fields Sender Receiver Sender_Receiver FramedSender FramedReceiver
  FramedSender_FramedReceiver` (SUBJECT=prover/sample, Lean `-M 2048` as prove.sh sets): every one
  PROVED, 93 s; `git status` clean after (gen/ written byte for byte as committed).
- The red cases below, each run; their sources are in the appendix.

## Findings

Marks: **confirmed** (shown by a run, a red case, or a reading that cannot be argued), **plausible**,
**by design**.

### 1. `secret_number` and `secret` give every end a way round the network model (confirmed; new in this branch; high)

`Network.lean:286-295` and `trusted/term.h:62-69` add `secret`, `is_pair`, `is_secret`,
`secret_number` to `Network.Ops`, and `reader.py:88-89` adds them to `TERM_OPS`, which the generator
accepts in **every** class, not only a payload codec (term.h's and trusted/README's "for a payload
codec" is not enforced anywhere: `grep secret_number *.py` finds reader.py alone).

`Knows` treats `pub n` and `secret n` as unrelated atoms. Before this branch no op related them
(`number` of a secret is 0). Now `pub( secret_number( given ) )` is a public term carrying the user's
value's number, and the model still says the network does not know the value. Over the wrapper the
nonce is written in the clear as the frame's head (`frames.h:237-238`), so an end that uses
`secret_number( given )` as its nonce publishes its user's value while every secrecy claim of it is
provable. This gives the network **less** power than it has, exactly what the model must never do.

Red, three ways:
- **Lean** (appendix, `Leak.lean`, over this branch's Network.lean and Frames.lean): an end of
  `Network.Ops` alone, `act` giving back `pair (pub (secret_number (given i))) (pub 0)`, over
  `Frames.terms`; `theorem never_knows : Reach (terms inner) (terms inner) w → ¬ Knows w.seen (given i)`
  is proved, depends on axioms `[propext, Quot.sound]`; and `act () 0` sends `sealed 1 (pub 0)`, a
  frame whose head is 1, the number of `given 0`.
- **The generator** reads it: `sample/frames/sender.h` with `act_gives` returning
  `pair( pub( secret_number( given ) ), pair( pub( 0 ), pair( pub( 1 ), given ) ) )` (class
  `FramedLeak`), `prooc.py` and `exchange.py --frames` exit 0; the model has
  `Network.Ops.pub (Network.Ops.secret_number «given»)`.
- **Run small**: the sample's claims with FramedSender replaced by FramedLeak, including
  `secrets_are_kept` (`!w.knows( t )` for every value given), all hold: "3 claims run, 11495 HOLDS held".
- **frames.h run**: `act( leak, Term::make( SECRET, 0x5EC12E7 ), out, len )` gives true, len 30, and
  the head in the clear is `0x5ec12e7`, the user's value.

Not proved through prove.sh (I stopped at run small and the Lean theorem, which is the model fact the
proof would rest on). The smallest fix I see, for the owner to choose: refuse the four new ops in
every class but one read as a codec (a `--codec` reading), or relate `pub` and `secret` numbers in
`Knows` (a network rule: knowing `pub n` knows `secret n`), which is the model at its strongest.
`secret( k )` of a network-chosen number has the same root (the model thinks a "secret" minted from
the network's own number is unknown to it).

### 2. Nothing owes an adopter's codec its `Codes` or its `Laws` (confirmed by reading; medium)

The README's adopter step 1 (`README.md:736-750`) and frames.h's THE CODEC say the codec's C++ is
proved to be `pe` and `pd` (`Frames.Codes`) and `pe`/`pd` proved lawful. For the sample that is
`frames/check.sh`, which writes `Fields.CodeOwed` by hand in a heredoc (check.sh:21-28) and compiles
`frames/Fields.lean`. `grep -rn "Codes\|CodeOwed"` over *.py, *.sh, *.lean finds Frames.lean,
FieldsCodeProof.lean and check.sh only: `prove.sh`, `exchange.py` and `exchange_claims.py` owe
neither for a pair `from/A_B` saying `frames`, and nothing names which `C` the program instantiates
`Strong::Frames<A, C>` with. `framed_reach` is for every lawful `F`, so the exchange's proof is right;
but its carry to the bytes needs the C++ codec to be some lawful `pe`/`pd`, and an adopter following
step 4 gets "PROVED" with an unlawful codec. "Of the codec a person reads `pe` and `pd` alone" is true
of the sample, not of the adopter's path as tooled.

### 3. A failed seal is a run the model does not have (plausible; low)

`frames.h:96-99` and `Frames.lean:200-205`: when the binding fails to seal, the end's step stands and
nothing is sent. Then the C++ byte end gives `some (s', [])` where `Frames.bytes` gives
`some (s', [frame])`, so it is not `Is F e E` on that step and `Frames.reach` does not formally cover
the run; the prose argument (the network knows less) carries only claims that stay true when `seen`
shrinks. A proved claim asserting the network HAS something (`has( w.seen(), ... )` positively, e.g.
"every count the sender reached has a frame seen") would be false of such a run. None of the sample's
claims is of that kind. README `:776` "its frame is lost (as the network may lose any)" misleads: a
frame the model's network drops is still in `seen`. README `:798` "every run is still a run the model
has" is said of refusals and is right there; it is not so of this one.

### 4. The binding's "each nonce once at most" is not what frames.h keeps (confirmed; low)

`frames.h:70` says the binding "is handed each nonce once at most". The end owes `sealed_once`, which
(`Network.SealedOnce`) allows one term sealed under one nonce any number of times, and frames.h keeps
no nonce memory. Red (appendix, `twice.cpp`): an end giving back the same `pair( pub( 0 ), p )` on each
act; two `act`s succeed and the binding is handed nonce 0 twice. Harmless for a deterministic AEAD
(same bytes); wrong for a binding or library that counts nonce use. Either say "never two different
plaintexts under one nonce" in the contract, or keep the stronger promise in frames.h.

### 5. The Laws do not fix the ciphertext's length (plausible; by design as recorded)

`frames.h:196` hands `pub( 0 )` for bytes shorter than HEAD + TAG without asking the binding, which is
`Spec.got` only if no `enc n x` is shorter than TAG; `Laws` do not say `(enc n x).length = x.length +
TAG`. The person's reading "frames.h is `got`" is of the real F, where that holds. Recorded already
(Codex's first review, 4; its follow-up); still not a law.

### What I checked and found sound

- `Network.Knows`, `Reach`, `given` unchanged; no op yields the key: `secret( 0 )` is `pub( 0 )` in
  both texts, `secret_number` and `is_secret` of the key are 0 and false; C++ and Lean agree on all
  four new ops (read, and the Fields comparison of 2001 lines passes).
- `Frames.reach`/`is` as proved: the kernel accepts them on Lean's three axioms (check.sh).
- `Codes` as worded says what the README says of a codec for every `Small` term and every byte string;
  `has`, `size`, `write`, `reads`, `read` each "give a result", so no memory error; frames.h calls them
  in the order the docstring says (`ready`, `got`). The write window is exactly `size` bytes
  (`frames.h:236`), so nothing is left past it.
- Plaintext: opened into `out`'s prefix and wiped on every path (`got`), written into `out` only after
  every check (`ready`), sealed in place or the whole of `out` wiped (`seal`). Terms are unwiped by
  design (said).
- Ask, then commit: no step is committed before every refusal point; the end is never copied; a
  reentered call is refused.
- Bytes past Frames: an end's methods give terms only; the lint's 16 red cases pass. What a program
  does with an end's const getters is outside the claims (said).
- The one K4 is worded so it can be shown wrong (a forgery, a payload or key learned from frames, a
  second use of the key). Finding 1 shows its confidentiality half failing for a reason that is not
  the cipher's: it should not be absorbed into the K4 but fixed in the ops or in `Knows`.

## Against Codex's two reviews

Which of mine Codex raised: **5** is its first review's 4 (recorded, not fixed). **4** is a residue of
its first review's 3 (the "no nonce comes twice" wording, corrected in the README, still in frames.h's
binding contract). **1** is near its first review's 3 ("accounting for ... the representation of
secrets") and second review's 4 ("well-formed representable Terms"), but the ops that open it are new
in this branch: not raised. **2** and **3** are new (3 follows from the fix of second review 3).

First review:

| # | Closed? | How checked |
|---|---|---|
| 1 any term as the user's value | closed (now refused, not process end) | frames.h:162; check.sh `run public` refused |
| 2 one state, one binding | closed as far as a lint sees; key exclusivity said | lint red cases (16 ok); K4 text |
| 3 K4 delivery only | closed in wording | Frames.lean head; but see my 1 and 4 |
| 4 Laws vs concrete decoder | open, recorded as a refinement; codec part closed by Codes for the sample | my 5 |
| 5 TAG wrap | closed | check.sh huge.cpp refused by static_assert |
| 6 lint reach | closed for the cases named | test_prooc --frames, 16 ok |
| 7 other methods | closed (non-const refused) | lint cases |
| 8 run small invents sends | closed | check.sh `nothing_unsent_is_seen` holds |
| 9 acceptance of terms only | by design | n/a |

Second review:

| # | Closed? | How checked |
|---|---|---|
| 1 plaintext past the codec's bytes | closed, more strongly: the codec is handed a window of exactly its size | frames.h:236; run.cpp Scribble held |
| 2 open errors | closed: `Opened::FAILED` refuses | frames.h:205-211; run.cpp |
| 3 nonce reuse after rollback | closed: the step commits before the seal | frames.h:148-149, 167-168; opens my 3 |
| 4 codec proof stops before C++ | closed for the sample (swapped codec refused, run); **not for an adopter** | check.sh; my 2 |
| 5 `len`/`in`/`out` aliasing | partly: `len` written only on success; aliasing is a precondition, said, not checked | frames.h:39-40 |
| 6 copy isolation, reentry | closed: no copy, reentry refused | frames.h:139-141, 174-179; run.cpp Reenter |
| 7 exact in-place | said (contract) | frames.h:70-72 |
| 8 dead-store wipe | volatile pointer; not red-testable | frames.h:182-187 |
| 9 sample pair through Fields | closed | run.cpp end to end, held |

## Not checked

A real binding (OpenSSL); the lint on a real program; FieldsCodeProof.lean read line by line; Finding
1 carried through prove.sh to "PROVED" (the Lean theorem and run small show the model property it
would rest on); the full judge.sh and test_prooc.py.

**Verdict: hold** until finding 1 is closed (the four ops confined to a codec, or `Knows` relating
`pub n` and `secret n`) and finding 2 is owed by prove.sh for an adopter's `frames` pair; 3 and 4 are
wording, and can go with them.

## Appendix: the red cases

`Leak.lean` (compiled beside this branch's Network, ProocCore, Prooc and Frames, `lean -M 2048`):

```lean
import Frames
open Network

/-- No user's value (`secret (m+1)`) anywhere in t. -/
def NoUser : Term → Prop
  | .pub _ => True
  | .secret m => m = 0
  | .pair a b => NoUser a ∧ NoUser b
  | .seal k n p => NoUser k ∧ NoUser n ∧ NoUser p

theorem knows_nouser {seen : List Term} (hs : ∀ s ∈ seen, NoUser s) {t : Term} (h : Knows seen t) : NoUser t := by
  induction h with
  | sent m => exact hs _ m
  | pub n => trivial
  | pair _ _ ia ib => exact ⟨ia, ib⟩
  | fst _ ih => exact ih.1
  | snd _ ih => exact ih.2
  | make _ _ _ a b c => exact ⟨a, b, c⟩
  | opened _ _ ih _ => exact ih.2.2
  | nonce _ ih => exact ih.2.1
  | twice _ _ _ ih _ => exact ih.1

/-- An end over the wrapper whose act gives back its user's value as the NONCE, sent in the clear
    (frames.h writes it as the frame's head), built from Network.Ops alone, as the generator reads
    `Strong::pair( Strong::pub( Strong::secret_number( given ) ), Strong::pub( 0 ) )`. -/
def inner : Network.End Unit where
  start := some ()
  receive s _ _ := some (s, [Ops.pub 0])
  act s i := some (s, [Ops.pair (Ops.pub (Ops.secret_number (given i))) (Ops.pub 0)])

theorem seen_nouser {w : World Unit Unit} (h : Reach (Frames.terms inner) (Frames.terms inner) w) :
    ∀ s ∈ w.seen, NoUser s := by
  induction h with
  | start => simp
  | to_a _ _ r ih | to_b _ _ r ih =>
    simp [Frames.terms, inner, Frames.sends, Frames.toSend, Ops.pub] at r
    obtain ⟨-, rfl⟩ := r
    simpa using ih
  | a_acts _ r ih | b_acts _ r ih =>
    simp only [Frames.terms, inner, Option.bind, Ops.pair, Ops.pub, Frames.sends, Frames.toSend] at r
    intro s hs
    split at r <;> simp at r
    obtain ⟨-, rfl⟩ := r
    simp at hs
    rcases hs with ⟨a, b, hab, rfl⟩ | hs
    · rename_i heq _
      split at heq <;> simp at heq
      subst heq
      simp at hab
      obtain ⟨rfl, rfl⟩ := hab
      simp [Frames.sealed, Frames.K, NoUser]
    · rcases hs with ⟨a, b, hab, rfl⟩ | hs
      · rename_i heq
        simp at heq
        subst heq
        simp at hab
      · exact ih s hs

/-- The model: the network never knows what either user gave, though its number is every frame's head. -/
theorem never_knows {w : World Unit Unit} (h : Reach (Frames.terms inner) (Frames.terms inner) w) (i : Nat) :
    ¬ Knows w.seen (given i) := by
  intro k
  have := knows_nouser (seen_nouser h) k
  simp [given, NoUser] at this

/-- And what is sent when the user gives `given 0` is a frame whose nonce, in the clear, is 1: that value's number. -/
example : (Frames.terms inner).act () 0 = some ((), [Frames.sealed 1 (.pub 0)]) := by
  simp [Frames.terms, inner, Frames.sends, Frames.toSend, Ops.pair, Ops.pub, Ops.secret_number, given]
#print axioms never_knows
```

`FramedLeak` is `sample/frames/sender.h` with its `act_gives` line made

```cpp
return Strong::pair( Strong::pub( Strong::secret_number( given ) ), Strong::pair( Strong::pub( 0 ), Strong::pair( Strong::pub( 1 ), given ) ) );
```

read by `prooc.py ... --class FramedLeak --invariant-may-be-absent` and `exchange.py FramedLeak FramedReceiver --frames`, and run small with the sample claims as check.sh runs `forgetful`. The head run (`head.cpp`, compiled from `prover/frames/` with `-Isample`; `twice.cpp` likewise):

```cpp
#include <cstdio>
#include "../trusted/frames.h"
#include "../sample/frames/fields.h"
#include "../sample/frames/red/.leak.h"
using Strong::subarray;
struct Stand { static constexpr uint64_t TAG = 2;
  bool seal( uint64_t, subarray<const unsigned char*>, subarray<unsigned char*> out ) const noexcept { out.set( out.size() - 2, 0 ); out.set( out.size() - 1, 0 ); return true; }
  Strong::Opened open( uint64_t, subarray<const unsigned char*>, subarray<unsigned char*> ) const noexcept { return Strong::Opened::NO; } };
int main() {
  Strong::Frames<Stand, Fields> f{ Stand() }; FramedLeak e; unsigned char out[64] = {}; uint64_t len = 0;
  uint64_t users_value = 0x5EC12E7; /* what the user gave: Term::make( SECRET, k ) */
  bool ok = f.act( e, Strong::Term::make( Strong::Term::SECRET, users_value ), subarray<unsigned char*>( out, sizeof out ), len );
  uint64_t head = 0; for ( int i = 0; i < 8; i++ ) head = ( head << 8 ) | out[i];
  std::printf( "act=%d len=%llu head(in the clear)=0x%llx user's value=0x%llx\n", ok, (unsigned long long)len, (unsigned long long)head, (unsigned long long)users_value );
  return ok && head == users_value ? 0 : 1; }
```

`twice.cpp`:

```cpp
#include <cstdio>
#include "../trusted/frames.h"
#include "../sample/frames/fields.h"
using Strong::subarray;
static int handed[4] = {};
struct Rec { static constexpr uint64_t TAG = 2;
  bool seal( uint64_t n, subarray<const unsigned char*>, subarray<unsigned char*> out ) const noexcept { if ( n < 4 ) handed[n]++; out.set( out.size() - 2, 0 ); out.set( out.size() - 1, 0 ); return true; }
  Strong::Opened open( uint64_t, subarray<const unsigned char*>, subarray<unsigned char*> ) const noexcept { return Strong::Opened::NO; } };
/* An end that sends one fixed term under nonce 0 every time it acts (a retransmission): one term, one
   nonce, so SealedOnce holds of every run; built from term.h's own functions. */
struct Again {
  Strong::Term act_gives( const Strong::Term& ) const noexcept { return Strong::pair( Strong::pub( 0 ), Strong::pair( Strong::pub( 0 ), Strong::pair( Strong::pub( 1 ), Strong::secret( 7 ) ) ) ); }
  void act( const Strong::Term& ) noexcept {}
  Strong::Term receive_gives( const Strong::Term& ) const noexcept { return Strong::pub( 0 ); }
  void receive( const Strong::Term& ) noexcept {}
};
int main() {
  Strong::Frames<Rec, Fields> f{ Rec() }; Again e; unsigned char out[64]; uint64_t len = 0;
  bool a = f.act( e, Strong::Term::make( Strong::Term::SECRET, 1 ), subarray<unsigned char*>( out, sizeof out ), len );
  bool b = f.act( e, Strong::Term::make( Strong::Term::SECRET, 2 ), subarray<unsigned char*>( out, sizeof out ), len );
  std::printf( "acts %d %d; the binding was handed nonce 0 %d times\n", a, b, handed[0] );
  return handed[0] == 2 ? 0 : 1; }
```
