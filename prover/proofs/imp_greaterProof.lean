import imp_greaterOwed

/-! The proofs about imp_greater: a DRAFT by draft.py. Nothing here is trusted, and nothing here says
what is owed: that is `imp_greater.Owed`, generated from the class. Each statement was tried by the
automatic proofs; a statement they did not close is `sorry`, marked LEFT, which the audit refuses. -/

set_option maxHeartbeats 400000

namespace imp_greater
namespace Proof

section
variable {Bounds_S : Type} [Bounds.ABI Bounds_S] [laws_Bounds : Bounds.Laws Bounds_S]
include laws_Bounds

theorem new_safe : (imp_greater.new (Bounds_S := Bounds_S)).isSome := by
  intros; simp_all [imp_greater.Inv, imp_greater.raw, imp_greater.new, imp_greater.call, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem new_inv : ∀ (me : imp_greater), imp_greater.new (Bounds_S := Bounds_S) = some me → imp_greater.Inv (Bounds_S := Bounds_S) me := by
  intros; simp_all [imp_greater.Inv, imp_greater.raw, imp_greater.new, imp_greater.call, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem call_safe : ∀ (me : imp_greater) (a : BitVec 32) (b : BitVec 32), imp_greater.Inv (Bounds_S := Bounds_S) me → (imp_greater.call (Bounds_S := Bounds_S) me a b).isSome := by
  intro me a b _
  obtain ⟨s1, h1, s2, h2, s3, h3, _, ⟨r8, r9, r10, r11, hg, _⟩, _⟩ :=
    laws_Bounds.two_numbers_are_ordered_loop2 a b
  simp [imp_greater.call, h1, h2, h3, hg]

end

/-- Everything owed, of every implementation of what it uses that keeps its laws. -/
theorem owed : imp_greater.Owed :=
  fun Bounds_S _ _ => { new_safe := new_safe (Bounds_S := Bounds_S), new_inv := new_inv (Bounds_S := Bounds_S), call_safe := call_safe (Bounds_S := Bounds_S) }

end Proof
end imp_greater
