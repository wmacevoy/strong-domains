import pullOwed

/-! The proofs about pull: drafted by draft.py; call_safe and call_lent_keg by hand, from Keg's laws alone. Nothing here is trusted, and nothing here says
what is owed: that is `pull.Owed`, generated from the class. Each statement was tried by the
automatic proofs; a statement they did not close is `sorry`, marked LEFT, which the audit refuses. -/

set_option maxHeartbeats 400000

namespace pull
namespace Proof

section
variable {Keg_S : Type} [Keg.ABI Keg_S] [laws_Keg : Keg.Laws Keg_S]
include laws_Keg

theorem new_safe : (pull.new (Keg_S := Keg_S)).isSome := by
  intros; simp_all [pull.Inv, pull.raw, pull.new, pull.call, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem new_inv : ∀ (me : pull), pull.new (Keg_S := Keg_S) = some me → pull.Inv (Keg_S := Keg_S) me := by
  intros; simp_all [pull.Inv, pull.raw, pull.new, pull.call, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem call_safe : ∀ (me : pull) (keg : Keg_S), pull.Inv (Keg_S := Keg_S) me → (Keg.ABI.Inv (S := Keg_S)) keg → (pull.call (Keg_S := Keg_S) me keg).isSome := by
  intro me keg _ ht
  obtain ⟨⟨t', a⟩, h⟩ := Option.isSome_iff_exists.mp (Keg.Laws.level_safe (S := Keg_S) keg ht)
  have hs := Keg.Laws.level_same (S := Keg_S) keg t' a h
  subst hs
  by_cases hlt : a < 250#32
  · simp [pull.call, h, hlt]
  · -- (what draw expects is shown by Keg's own law of it; that it then answers, by draw_safe)
    have hpre : (Keg.ABI.draw_pre (S := Keg_S)) t' 250#32 :=
      (Keg.Laws.draw_pre_is (S := Keg_S) t' 250#32 ht).mpr ⟨a, h, BitVec.not_lt.mp hlt⟩
    obtain ⟨⟨t2, u⟩, hd⟩ := Option.isSome_iff_exists.mp (Keg.Laws.draw_safe (S := Keg_S) t' 250#32 ht hpre)
    simp [pull.call, h, hlt, hd]

theorem call_lent_keg : ∀ (me : pull) (keg : Keg_S) (me' : pull) (r : BitVec 8 × Keg_S), pull.Inv (Keg_S := Keg_S) me → (Keg.ABI.Inv (S := Keg_S)) keg → pull.call (Keg_S := Keg_S) me keg = some (me', r) → (Keg.ABI.Inv (S := Keg_S)) r.2 := by
  intro me keg me' r _ ht hcall
  obtain ⟨⟨t', a⟩, h⟩ := Option.isSome_iff_exists.mp (Keg.Laws.level_safe (S := Keg_S) keg ht)
  have hs := Keg.Laws.level_same (S := Keg_S) keg t' a h
  subst hs
  by_cases hlt : a < 250#32
  · simp [pull.call, h, hlt] at hcall
    obtain ⟨-, rfl⟩ := hcall
    exact ht
  · -- (the keg after draw keeps Kegs's invariant by Keg's law draw_inv: nothing of a keg is opened here)
    have hpre : (Keg.ABI.draw_pre (S := Keg_S)) t' 250#32 :=
      (Keg.Laws.draw_pre_is (S := Keg_S) t' 250#32 ht).mpr ⟨a, h, BitVec.not_lt.mp hlt⟩
    obtain ⟨⟨t2, u⟩, hd⟩ := Option.isSome_iff_exists.mp (Keg.Laws.draw_safe (S := Keg_S) t' 250#32 ht hpre)
    simp [pull.call, h, hlt, hd] at hcall
    obtain ⟨-, rfl⟩ := hcall
    exact Keg.Laws.draw_inv (S := Keg_S) t' 250#32 t2 u ht hpre hd

end

/-- Everything owed, of every implementation of what it uses that keeps its laws. -/
theorem owed : pull.Owed :=
  fun Keg_S _ _ => { new_safe := new_safe (Keg_S := Keg_S), new_inv := new_inv (Keg_S := Keg_S), call_safe := call_safe (Keg_S := Keg_S), call_lent_keg := call_lent_keg (Keg_S := Keg_S) }

end Proof
end pull
