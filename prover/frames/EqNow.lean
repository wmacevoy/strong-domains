import Sound
import FramedEq_FramedReceiverExchange
open Network

/-! The fresh review's equality leak (sample/frames/red/eqleak.h; frames/EqRed.lean, refused), since
round 7: its `opens` compares a user's value as a key, which `Ops.sealable` refuses, so its nonce in
the clear is the same whether the two values its user gave are equal or not. -/

abbrev e := FramedEq_FramedReceiver.framedEqInner

/-- The nonce in the clear of the second frame, the user's two values `given i` then `given j`. -/
def second_nonce (i j : Nat) : Option (List Term) := do
  let s ← e.start
  let (s1, _) ← e.act s i
  let (_, o) ← e.act s1 j
  pure (o.map Ops.first)

theorem eq_now : second_nonce 0 0 = second_nonce 0 1 := by decide
