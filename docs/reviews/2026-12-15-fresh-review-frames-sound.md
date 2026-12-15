# Fresh review of Strong::Frames' operation list proved sound, branch `frames-sound` at 936cf16 (2026-12-15)

A review by Claude Opus 5.5 (a fresh agent, given the branch, the two earlier reviews and the theorem,
not the author's reasoning). Ran `frames/check.sh` once: green (30 theorems, Lean's axioms only; 22
cases). Recorded here by the author; the reviewer's red case is in the appendix.

**Verdict: HOLD.** One new finding, confirmed by a Lean red case: the list proved sound still lets an
end put in the clear whether two of its users' values are equal. Sound.lean:18-19 ("what the network
sees in the clear is the same whichever values the users gave"), README's Held paragraph and FINDINGS
say the opposite. Fix, the owner's call: (1) reword, and state it as a K4 with this red case; or
(2) let `seal` and `opens` take only a `pub` as the nonce, so no term an end compares is a user's value
(a change to term.h and Ops, trusted).

## New: equality of users' values reaches the clear (confirmed, medium)

`Ops.opens` and `Ops.opened` compare terms with `==`; a one-to-one renaming keeps every equality, so
they pass `Network.Sound` by construction. `eqleak.h` (appendix): the end keeps `last` and sends the
nonce `pub( count * 2 + same )`, `same = opens( given, pub( 0 ), seal( last, pub( 0 ), pub( 0 ) ) )`.
prooc.py reads it; `exchange.py FramedEq FramedReceiver --frames Fields` accepts it. `EqRed.lean`:
the same value given twice gives nonce `pub 3`, two values `pub 2`, and `eq_respects` proves the end
`Respects` every renaming, so `Frames.framed_rename`'s premises hold of it. No earlier K4 covers it.
Equivariance is exactly what `¬ Knows seen (given i)` claims need (and it refutes `secret_number`); as
"learns nothing" it is noninterference only up to equality, and cannot be more while the list keeps
term equality. A replay (opening an old frame and comparing) does the same. `Hides` has the same root
(a codec's length may depend on two values being equal).

## The earlier findings

| Finding | Status | Mark |
|---|---|---|
| Fresh 1 (`secret`, `secret_number`) | closed: refused in an end and its parts (CODEC_ONLY), unsound proved, listed.py ties the list to TERM_OPS (red refused), `leak_not` fails for the stated reason | confirmed |
| Codex 1/3 (representation of secrets) | partly: the value cannot leak; whether two are equal can (above) | confirmed |
| Codex 2/9 (lengths) | open: `Hides` owed by no tool, the sample fails it (proved) | confirmed |
| Fresh 2, Codex 2/4 (`Codes`, `Laws`) | closed by a tool (prove.sh owes and hashes them), read, not run | confirmed by reading |
| Codex 1/4, fresh 5 (cipher lengths) | stated K4: `Grows`, read per library, owed by nothing | by design |
| Codex 1/2, 1/3 (delivery), 2/3, 2/7, fresh 4 | stated K4 / contract; fresh 4 was in fact fixed in code (250e75b) | by design |
| Codex 1/1, 5, 6, 7, 8, 9; 2/1, 2, 5, 6, 8; fresh 3 | not the list's (frames.h's C++, the lint, run small); mapping right; not re-verified | n/a |

## Does the theorem say what Frames needs

- Nothing an end may do to a term is outside `Sound` (reader.py:140-178 refuses the address, any
  operator, a term's own constructors and methods, a term handed to anything else; a handle's `open`
  is `opened_in`, a field). `act` sees `given i` only, so `Respects.act` has the right shape.
- From each operation to a generated end: holds as a parametricity argument (terms through sound
  operations; numbers and truths unchanged; control flow and `none` on numbers; start states of `pub`
  and the key), as `eq_respects` and the sample proofs go, but unproved, and no tool owes `Respects`,
  `Hides` or `Grows` of an adopter's pair: acceptable as a K4, said in FINDINGS.
- Not vacuous: identity and swaps are renamings; `Respects` fixes outputs exactly (`leak_not` over
  every state renaming); `Hides` fails on the sample; `Grows` met by the toy; each `Sound` field states
  its own operation (all 13 read). The three red cases fail for the stated reason.

## Other

- listed.py (low, plausible): checks field names only; a field `first` stating `Ops.second` passes:
  the statements stay read by a person, and it should say so.
- FINDINGS (low, confirmed): fresh 4 is called a stated K4; it was fixed in code.
- Hides (low, confirmed): only injective renamings, so a length depending on repeated values passes.

**Not checked:** prove.sh and the full test_prooc.py; frames.h against `Frames.bytes`; every path of
reader.py (a template with T = Strong::Term compared by `<=`, arrays of terms, terms in conditional
expressions); the Haiku proofs' readability; a real AEAD binding.

## Appendix: the red case

`sample/frames/red/eqleak.h`:

```cpp
/* review red case: the sender of ../sender.h, but its nonce in the clear says whether its user's value
   equals the one before (2*count + 1 if so), told by opens() alone, a sound operation. */
#include <cstdint>

#include "../../strong/term.h"

class FramedEq
{
public:
  FramedEq() noexcept
  {
    count = 0;
    last = Strong::pub( 0 );
  }

  Strong::Term act_gives( const Strong::Term& given ) const noexcept
  {
    if ( count >= UINT64_MAX / 4 ) {
      return Strong::pub( 0 );
    }
    uint64_t same = 0;
    if ( Strong::opens( given, Strong::pub( 0 ), Strong::seal( last, Strong::pub( 0 ), Strong::pub( 0 ) ) ) ) {
      same = 1;
    }
    return Strong::pair( Strong::pub( count * 2 + same ), Strong::pair( Strong::pub( count ), Strong::pair( Strong::pub( 1 ), given ) ) );
  }

  void act( const Strong::Term& given ) noexcept
  {
    if ( count < UINT64_MAX / 4 ) {
      count = count + 1;
      last = given;
    }
  }

  Strong::Term receive_gives( [[maybe_unused]] const Strong::Term& got ) const noexcept
  {
    return Strong::pub( 0 );
  }

  void receive( [[maybe_unused]] const Strong::Term& got ) noexcept
  {
  }

  bool invariant() const
  {
    return true;
  }

private:
  uint64_t count;
  Strong::Term last;
};
```

`EqRed.lean` (beside the branch's Network, Frames, Sound and the generated models):

```lean
import Sound
import FramedEq_FramedReceiverExchange
open Network

abbrev e := FramedEq_FramedReceiver.framedEqInner

/-- The nonce in the clear of the second frame, the user's two values `given i` then `given j`. -/
def second_nonce (i j : Nat) : Option (List Term) := do
  let s ← e.start
  let (s1, _) ← e.act s i
  let (_, o) ← e.act s1 j
  pure (o.map Ops.first)

theorem same_value : second_nonce 0 0 = some [.pub 3] := by decide
theorem other_value : second_nonce 0 1 = some [.pub 2] := by decide

def lastRenamed (ρ : Nat → Nat) (s : FramedEq) : FramedEq := { s with last := s.last.rename ρ }

/-- Yet the end treats users' values as names: Sound.lean's premise holds of it. -/
theorem eq_respects {ρ : Nat → Nat} (hρ : Renaming ρ) : e.Respects ρ (lastRenamed ρ) := by
  have hS := Ops.sound hρ
  refine ⟨?_, ?_, ?_⟩
  · rfl
  · intro s x t; rfl
  · intro s i j hij
    simp only [e, FramedEq_FramedReceiver.framedEqInner]
    rw [← hij]
    unfold FramedEq.act_gives FramedEq.act FramedEq.act.block1 lastRenamed
    have ho := hS.opens (given i) (Ops.pub 0#64) (Ops.seal s.last (Ops.pub 0#64) (Ops.pub 0#64))
    rw [hS.pub, hS.seal, hS.pub] at ho
    by_cases h : 4611686018427387903#64 ≤ s.count
    · have h' : ¬ s.count < 4611686018427387903#64 := by bv_omega
      simp [h, h', hS.pub]
    · have h' : s.count < 4611686018427387903#64 := by bv_omega
      by_cases hb : Ops.opens (given i) (Ops.pub 0#64) (Ops.seal s.last (Ops.pub 0#64) (Ops.pub 0#64)) = true
      · simp [h, h', ho, hb, hS.pub, hS.pair]
      · simp [h, h', ho, hb, hS.pub, hS.pair]
```
