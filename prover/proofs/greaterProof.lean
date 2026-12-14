import greaterOwed

/-! The proofs about greater: a DRAFT by draft.py. Nothing here is trusted, and nothing here says
what is owed: that is `greater.Owed`, generated from the class. Each statement was tried by the
automatic proofs; a statement they did not close is `sorry`, marked LEFT, which the audit refuses. -/

set_option maxHeartbeats 400000

namespace greater
namespace Proof

section
variable {imp_greater_S : Type} [imp_greater.ABI imp_greater_S] [laws_imp_greater : imp_greater.Laws imp_greater_S]
variable {Bounds_S : Type} [Bounds.ABI Bounds_S] [laws_Bounds : Bounds.Laws Bounds_S]
include laws_imp_greater laws_Bounds

theorem new_safe : (greater.new (Bounds_S := Bounds_S) (imp_greater_S := imp_greater_S)).isSome := by
  intros; simp_all [greater.Inv, greater.raw, greater.new, greater.call, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem new_inv : ∀ (me : greater), greater.new (Bounds_S := Bounds_S) (imp_greater_S := imp_greater_S) = some me → greater.Inv (Bounds_S := Bounds_S) (imp_greater_S := imp_greater_S) me := by
  intros; simp_all [greater.Inv, greater.raw, greater.new, greater.call, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem call_safe : ∀ (me : greater) (a : BitVec 32) (b : BitVec 32), greater.Inv (Bounds_S := Bounds_S) (imp_greater_S := imp_greater_S) me → (greater.call (Bounds_S := Bounds_S) (imp_greater_S := imp_greater_S) me a b).isSome := by
  intro me a b _
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp
    (laws_imp_greater.call_safe (imp_greater.ABI.raw (S := imp_greater_S)) a b
      (laws_imp_greater.new_inv (imp_greater.ABI.raw (S := imp_greater_S)) laws_imp_greater.new_raw))
  simp [greater.call, hr]

end

/-- Everything owed, of every implementation of what it uses that keeps its laws. -/
theorem owed : greater.Owed :=
  fun imp_greater_S _ _ Bounds_S _ _ => { new_safe := new_safe (imp_greater_S := imp_greater_S) (Bounds_S := Bounds_S), new_inv := new_inv (imp_greater_S := imp_greater_S) (Bounds_S := Bounds_S), call_safe := call_safe (imp_greater_S := imp_greater_S) (Bounds_S := Bounds_S) }

end Proof
end greater
