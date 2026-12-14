import OpenerOwed

/-! The proofs about Opener: a DRAFT by draft.py. Nothing here is trusted, and nothing here says
what is owed: that is `Opener.Owed`, generated from the class. Each statement was tried by the
automatic proofs; a statement they did not close is `sorry`, marked LEFT, which the audit refuses. -/

set_option maxHeartbeats 400000

namespace Opener
namespace Proof

section
variable {Mark_S : Type} [Mark.ABI Mark_S] [laws_Mark : Mark.Laws Mark_S]
include laws_Mark

theorem new_safe : (Opener.new (Mark_S := Mark_S)).isSome := by
  intros; simp_all [Opener.Inv, Opener.raw, Opener.new, Opener.«open», Opener.again, Opener.count, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem new_inv : ∀ (me : Opener), Opener.new (Mark_S := Mark_S) = some me → Opener.Inv (Mark_S := Mark_S) me := by
  intros; simp_all [Opener.Inv, Opener.raw, Opener.new, Opener.«open», Opener.again, Opener.count, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem open_safe : ∀ (me : Opener) (p : Prooc.Bytes), Opener.Inv (Mark_S := Mark_S) me → (Opener.«open» (Mark_S := Mark_S) me p).isSome := by
  intro me p _
  unfold Opener.«open»
  dsimp only
  by_cases h : Prooc.Bytes.size p < 8#64
  · simp [h]
  · have hs := Prooc.Bytes.size_toNat p
    have h8 : 8 ≤ p.bytes.size := by
      rw [BitVec.lt_def, hs, show (8#64).toNat = 8 from rfl] at h
      omega
    have hq : (Prooc.Bytes.sub p 0 (8#64).toNat).isSome := by
      unfold Prooc.Bytes.sub
      rw [dif_pos (by rw [show (8#64).toNat = 8 from rfl]; omega)]
      rfl
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hq
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp (laws_Mark.new_s_safe q)
    have hk : ((Prooc.Bytes.size p) - 8#64).toNat = p.bytes.size - 8 := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hs, show (8#64).toNat = 8 from rfl]; exact h8), hs, show (8#64).toNat = 8 from rfl]
    have hr : (Prooc.Bytes.sub p (8#32).toNat (p.bytes.size - 8)).isSome := by
      unfold Prooc.Bytes.sub
      rw [dif_pos (by rw [show (8#32).toNat = 8 from rfl]; omega)]
      rfl
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hr
    rw [if_neg h, hq]
    simp only [Bind.bind, Option.bind, Option.bind_some]
    rw [ho, hk, hr]
    rcases o with m | _ | _ <;> simp

theorem open_inv : ∀ (me : Opener) (p : Prooc.Bytes) (me' : Opener) (r : Prooc.Outcome (Unit)), Opener.Inv (Mark_S := Mark_S) me → Opener.«open» (Mark_S := Mark_S) me p = some (me', r) → Opener.Inv (Mark_S := Mark_S) me' := by
  intros; simp_all [Opener.Inv, Opener.raw, Opener.new, Opener.«open», Opener.again, Opener.count, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem again_safe : ∀ (me : Opener) (n : BitVec 64), Opener.Inv (Mark_S := Mark_S) me → (Opener.again (Mark_S := Mark_S) me n).isSome := by
  intros
  have hs := fun (s : Prooc.Bytes) => Mark.Laws.new_s_safe (S := Mark_S) s
  simp_all [Opener.again, Prooc.Bytes.ofArray, Prooc.span, BitVec.lt_def, BitVec.le_def, Option.bind] <;> (try split) <;> (try split at *) <;> grind

theorem again_inv : ∀ (me : Opener) (n : BitVec 64) (me' : Opener) (r : Prooc.Outcome (Unit)), Opener.Inv (Mark_S := Mark_S) me → Opener.again (Mark_S := Mark_S) me n = some (me', r) → Opener.Inv (Mark_S := Mark_S) me' := by
  intros; simp_all [Opener.Inv, Opener.raw, Opener.new, Opener.«open», Opener.again, Opener.count, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem count_safe : ∀ (me : Opener), Opener.Inv (Mark_S := Mark_S) me → (Opener.count (Mark_S := Mark_S) me).isSome := by
  intros; simp_all [Opener.Inv, Opener.raw, Opener.new, Opener.«open», Opener.again, Opener.count, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem count_same : ∀ (me : Opener) (me' : Opener) (r : BitVec 64), Opener.count (Mark_S := Mark_S) me = some (me', r) → me' = me := by
  intros; simp_all [Opener.Inv, Opener.raw, Opener.new, Opener.«open», Opener.again, Opener.count, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

end

/-- Everything owed, of every implementation of what it uses that keeps its laws. -/
theorem owed : Opener.Owed :=
  fun Mark_S _ _ => { new_safe := new_safe (Mark_S := Mark_S), new_inv := new_inv (Mark_S := Mark_S), open_safe := open_safe (Mark_S := Mark_S), open_inv := open_inv (Mark_S := Mark_S), again_safe := again_safe (Mark_S := Mark_S), again_inv := again_inv (Mark_S := Mark_S), count_safe := count_safe (Mark_S := Mark_S), count_same := count_same (Mark_S := Mark_S) }

end Proof
end Opener
