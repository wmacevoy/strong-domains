import Sound
import FramedEq_FramedReceiverExchange
open Network

/- Red (docs/reviews/2026-12-15-fresh-review-frames-sound.md, the appendix, as the reviewer wrote it):
   an end whose nonce in the clear said whether its user's two values were equal. Since round 7 (only a
   pub a nonce, only the key or a pub a key: Network.Ops.sealable) it no longer compiles: `same_value`
   is false (frames/check.sh sees it refused there). -/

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
