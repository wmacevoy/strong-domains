import imp_spareOwed

/-! The proofs about imp_spare: a DRAFT by draft.py. Nothing here is trusted, and nothing here says
what is owed: that is `imp_spare.Owed`, generated from the class. Each statement was tried by the
automatic proofs; a statement they did not close is `sorry`, marked LEFT, which the audit refuses. -/

set_option maxHeartbeats 400000

namespace imp_spare
namespace Proof

section
variable {Keg_S : Type} [Keg.ABI Keg_S] [laws_Keg : Keg.Laws Keg_S]
include laws_Keg

theorem new_safe : (imp_spare.new (Keg_S := Keg_S)).isSome := by
  intros; simp_all [imp_spare.Inv, imp_spare.raw, imp_spare.new, imp_spare.call, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem new_inv : ∀ (me : imp_spare), imp_spare.new (Keg_S := Keg_S) = some me → imp_spare.Inv (Keg_S := Keg_S) me := by
  intros; simp_all [imp_spare.Inv, imp_spare.raw, imp_spare.new, imp_spare.call, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem call_safe : ∀ (me : imp_spare), imp_spare.Inv (Keg_S := Keg_S) me → (imp_spare.call (Keg_S := Keg_S) me).isSome := by
  intro me _
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp (Keg.Laws.new_safe (S := Keg_S))
  have hki := laws_Keg.new_inv k hk
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (laws_Keg.fill_safe k hki)
  have hvi := laws_Keg.fill_inv k v.1 v.2 hki hv
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp (laws_Keg.level_safe v.1 hvi)
  simp [imp_spare.call, hk, hv, hl]

end

/-- Everything owed, of every implementation of what it uses that keeps its laws. -/
theorem owed : imp_spare.Owed :=
  fun Keg_S _ _ => { new_safe := new_safe (Keg_S := Keg_S), new_inv := new_inv (Keg_S := Keg_S), call_safe := call_safe (Keg_S := Keg_S) }

end Proof
end imp_spare
