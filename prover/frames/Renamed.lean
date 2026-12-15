import Sound
import Fields
import FramedSender_FramedReceiverExchange
import FramedLeakModel
open Network

/-! Sound.lean's theorems met and refused by the samples. The sample pair treats users' values as
names (`sender_respects`, `receiver_respects`), so `Frames.framed_rename` holds of it. Red: the
fresh review's leaking sender (sample/frames/red/leak.h, its user's value's number as the nonce, as
the generator reads it) does not (`leak_not`); the comparison `opens` made before round 7, of any key
and nonce, tells two users' values apart (`opens_unrestricted_unmerged`: what the sealable rule
closes); and the sample frame codec fails the named K4 `Frames.Hides` (`fields_not_hides`: a fragment
without its leading zeros is one byte for 1 and two for 256), so a protocol over it tells something of
its users' values by length. -/

/-- Two users' values swapped. -/
def swap (a b n : Nat) : Nat := if n = a then b else if n = b then a else n

theorem swap_renaming {a b : Nat} (ha : a ≠ 0) (hb : b ≠ 0) : Renaming (swap a b) := by
  refine ⟨?_, ?_⟩
  · simp [swap, Ne.symm ha, Ne.symm hb]
  · intro x y h
    unfold swap at h
    repeat' split at h
    all_goals omega

/-- Red: the sample frame codec's lengths tell a user's value (the frame of a payload holding 1 is
one byte shorter than of the same payload holding 256): it does not keep the named K4. -/
theorem fields_not_hides : ¬ Frames.Hides Frames.Fields.spec := by
  intro h
  have hm : Merge (swap 1 256) := ⟨by grind [swap], fun a ha => by grind [swap]⟩
  have hb : ∀ n, n < 2 ^ 64 → swap 1 256 n < 2 ^ 64 := fun n _ => by grind [swap]
  have hn : (0 : Nat) < 2 ^ 64 := by decide
  have hs : Frames.Small (Term.pair (Term.pub 0) (Term.pair (Term.pub 0) (Term.secret 1))) := by simp [Frames.Small]
  have key := h (swap 1 256) hm hb 0 _ hn hs
  revert key
  decide

/-- The comparison of `Network.Ops.opens` before round 7: of any key and nonce. -/
def opensAsWas (k n : Term) : Term → Bool
  | .seal k' n' _ => k' == k && n' == n
  | _ => false


/-- Red: it does not keep a merge (it tells whether two users' values are equal): a user's value 2
sealed as a key, compared with 1, is not 1; merged, it is. -/
theorem opens_unrestricted_unmerged :
    ¬ ∀ ρ, Merge ρ → ∀ k n t, opensAsWas (k.rename ρ) (n.rename ρ) (t.rename ρ) = opensAsWas k n t := by
  intro h
  have hM : Merge (fun n => if n = 2 then 1 else n) := by
    refine ⟨by decide, ?_⟩
    intro a ha
    split at ha <;> omega
  have key := h _ hM (.secret 2) (.pub 0) (.seal (.secret 1) (.pub 0) (.pub 0))
  revert key
  decide

theorem sender_respects_act_gives {ρ : Nat → Nat} (hρ : Renaming ρ) (s : FramedSender) (t : Term) :
    FramedSender.act_gives s (t.rename ρ) = (FramedSender.act_gives s t).map fun o => (o.1, o.2.rename ρ) := by
  have hS := Ops.sound hρ.merge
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
  have hS := Ops.sound hρ.merge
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
  have hs := Network.Ops.sound hρ.merge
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
