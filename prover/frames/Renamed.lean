import Sound
import Fields
import FramedSender_FramedReceiverExchange
import FramedLeakModel
open Network

/-! Sound.lean's theorems met and refused by the samples. The sample pair treats users' values as
names (`sender_respects`, `receiver_respects`), so `Frames.framed_rename` holds of it. Red: the
fresh review's leaking sender (sample/frames/red/leak.h, its user's value's number as the nonce, as
the generator reads it) does not (`leak_not`); and the sample codec's lengths tell a user's value
(`fields_not_hides`: a fragment without its leading zeros is one byte for 1 and two for 256). The
stand-in cipher grows by length alone (`toy_grows`), so `Frames.Grows` is no contradiction. -/

/-- Two users' values swapped. -/
def swap (a b n : Nat) : Nat := if n = a then b else if n = b then a else n

theorem swap_renaming {a b : Nat} (ha : a ≠ 0) (hb : b ≠ 0) : Renaming (swap a b) := by
  refine ⟨?_, ?_⟩
  · simp [swap, Ne.symm ha, Ne.symm hb]
  · intro x y h
    unfold swap at h
    repeat' split at h
    all_goals omega

theorem toy_grows : Frames.Grows Frames.Toy.spec := by
  intro n x y h; simp [Frames.Toy.spec, Frames.Toy.enc, h]

/-- Red: the sample codec's lengths tell a user's value. -/
theorem fields_not_hides : ¬ Frames.Hides Frames.Fields.pe := by
  intro h
  unfold Frames.Hides at h
  have hρ := swap_renaming (a := 1) (b := 256) (by decide) (by decide)
  have hb : ∀ n, n < 2 ^ 64 → swap 1 256 n < 2 ^ 64 := by
    intro n hn
    by_cases h1 : n = 1 <;> by_cases h2 : n = 256 <;> simp [swap, h1, h2] <;> omega
  have hs : Frames.Small (.pair (.pub 0) (.pair (.pub 0) (.secret 1))) := by
    simp only [Frames.Small]
    decide
  have key := h (swap 1 256) hρ hb _ hs
  have e1 : (Frames.Fields.pe (.pair (.pub 0) (.pair (.pub 0) (.secret 1)))).map List.length = some 17 := by
    decide
  have e2 : (Frames.Fields.pe (Term.rename (swap 1 256) (.pair (.pub 0) (.pair (.pub 0) (.secret 1))))).map List.length = some 18 := by
    decide
  rw [e1, e2] at key
  simp at key

theorem sender_respects_act_gives {ρ : Nat → Nat} (hρ : Renaming ρ) (s : FramedSender) (t : Term) :
    FramedSender.act_gives s (t.rename ρ) = (FramedSender.act_gives s t).map fun o => (o.1, o.2.rename ρ) := by
  have hS := Ops.sound hρ
  unfold FramedSender.act_gives
  by_cases h : s.count = (-1#64)
  · rw [if_pos h, if_pos h]
    simp [hS.pub]
  · rw [if_neg h, if_neg h]
    simp [hS.pub, hS.pair]

theorem sender_respects_act {ρ : Nat → Nat} (s : FramedSender) (t : Term) :
    FramedSender.act s (t.rename ρ) = FramedSender.act s t := rfl

theorem sender_respects {ρ : Nat → Nat} (hρ : Renaming ρ) :
    FramedSender_FramedReceiver.framedSenderInner.Respects ρ id := by
  have hS := Ops.sound hρ
  refine ⟨?_, ?_, ?_⟩
  · first
    | rfl
    | simp [FramedSender_FramedReceiver.framedSenderInner, FramedSender.new]
  · intro s x t
    simp [FramedSender_FramedReceiver.framedSenderInner, FramedSender.receive_gives, FramedSender.receive, hS.pub]
  · intro s i j hij
    simp only [FramedSender_FramedReceiver.framedSenderInner, id]
    rw [← hij]
    rw [sender_respects_act_gives hρ, sender_respects_act]
    cases FramedSender.act_gives s (Network.given i) <;> cases FramedSender.act s (Network.given i) <;> simp

/-- The receiver's state, its kept term renamed. -/
def keptRenamed (ρ : Nat → Nat) (s : FramedReceiver) : FramedReceiver := { s with kept := s.kept.rename ρ }

theorem receiver_respects_receive_gives (s : FramedReceiver) (f : BitVec 64) (t : Network.Term) :
    FramedReceiver.receive_gives s f t = some (s, Network.Ops.pub 0#64) := by
  rfl

theorem receiver_respects_act_gives (s : FramedReceiver) (i : Network.Term) :
    FramedReceiver.act_gives s i = some (s, Network.Ops.pub 0#64) := by
  rfl

theorem receiver_respects_act (s : FramedReceiver) (i : Network.Term) :
    FramedReceiver.act s i = some (s, ()) := by
  rfl

theorem receiver_respects_receive {ρ : Nat → Nat} (hs : Network.Sound ρ) (s : FramedReceiver)
    (f : BitVec 64) (t : Network.Term) :
    FramedReceiver.receive (keptRenamed ρ s) f (t.rename ρ) =
      (FramedReceiver.receive s f t).map fun q => (keptRenamed ρ q.1, q.2) := by
  unfold FramedReceiver.receive FramedReceiver.receive.block1 FramedReceiver.receive.block2 keptRenamed
  simp only [hs.is_pub, ← hs.first, hs.number, ← hs.second]
  by_cases h1 : Network.Ops.is_pub t = true
  · simp [h1]
  · by_cases h2 : Network.Ops.number (Network.Ops.first t) ≥ s.next ∧
        Network.Ops.number (Network.Ops.first t) < -1#64
    · simp only [if_pos h1, if_pos h2]
      rfl
    · simp only [if_pos h1, if_neg h2]
      rfl

theorem receiver_respects {ρ : Nat → Nat} (hρ : Renaming ρ) :
    FramedSender_FramedReceiver.framedReceiverInner.Respects ρ (keptRenamed ρ) := by
  have hs := Network.Ops.sound hρ
  refine { start := ?_, receive := ?_, act := ?_ }
  · rfl
  · intro s x t
    simp only [FramedSender_FramedReceiver.framedReceiverInner, receiver_respects_receive_gives]
    rw [receiver_respects_receive hs]
    cases FramedReceiver.receive s (BitVec.ofNat 64 x) t <;> rfl
  · intro s i j _
    simp only [FramedSender_FramedReceiver.framedReceiverInner, receiver_respects_act_gives,
      receiver_respects_act]
    rfl

/-- The leaking sender, as exchange.py would make it an end (it refuses to). -/
def leakInner : Network.End FramedLeak where
  start := FramedLeak.new
  receive s _ t := (FramedLeak.receive_gives s t).bind fun r => (FramedLeak.receive s t).map fun q => (q.1, [r.2])
  act s i := (FramedLeak.act_gives s (Network.given i)).bind fun r => (FramedLeak.act s (Network.given i)).map fun q => (q.1, [r.2])

/-- Red: it tells its user's value 1 from 2, whatever its state is renamed to. -/
theorem leak_not : ¬ ∃ r, leakInner.Respects (swap 1 2) r := by
  rintro ⟨r, h⟩
  have key := h.act { count := 0#64 } 0 1 (by simp [given, Term.rename, swap])
  generalize r { count := 0#64 } = t at key
  obtain ⟨c⟩ := t
  unfold leakInner at key
  by_cases hc : c = -1#64
  · subst hc
    simp [FramedLeak.act_gives, FramedLeak.act, given, Network.Ops.secret_number, Network.Ops.pub, Network.Ops.pair, Term.rename, swap, Network.given] at key
  · have hc' : ¬ c = 18446744073709551615#64 := by simpa using hc
    simp [FramedLeak.act_gives, FramedLeak.act, given, Network.Ops.secret_number, Network.Ops.pub, Network.Ops.pair, Term.rename, swap, Network.given, hc'] at key
