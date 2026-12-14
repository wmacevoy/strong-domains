import largerOwed

/-! The proofs about larger: a DRAFT by draft.py. Nothing here is trusted, and nothing here says
what is owed: that is `larger.Owed`, generated from the class. Each statement was tried by the
automatic proofs; a statement they did not close is `sorry`, marked LEFT, which the audit refuses. -/

set_option maxHeartbeats 400000

namespace larger
namespace Proof

section
variable {Bounds_S : Type} [Bounds.ABI Bounds_S] [laws_Bounds : Bounds.Laws Bounds_S]
include laws_Bounds

theorem new_safe : (larger.new (Bounds_S := Bounds_S)).isSome := by
  intros; simp_all [larger.Inv, larger.raw, larger.new, larger.call, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem new_inv : ∀ (me : larger), larger.new (Bounds_S := Bounds_S) = some me → larger.Inv (Bounds_S := Bounds_S) me := by
  intros; simp_all [larger.Inv, larger.raw, larger.new, larger.call, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem call_safe : ∀ (me : larger) (a : BitVec 32) (b : BitVec 32), larger.Inv (Bounds_S := Bounds_S) me → (larger.call (Bounds_S := Bounds_S) me a b).isSome := by
  intro me a b _
  obtain ⟨t1, ht1, t2, ht2, t3, ht3, -, ⟨r8, r9, r10, r11, hg8, -⟩, -⟩ :=
    Bounds.Laws.two_numbers_are_ordered_loop2 (S := Bounds_S) a b
  simp [larger.call, ht1, ht2, ht3, hg8]

end

/-- Everything owed, of every implementation of what it uses that keeps its laws. -/
theorem owed : larger.Owed :=
  fun Bounds_S _ _ => { new_safe := new_safe (Bounds_S := Bounds_S), new_inv := new_inv (Bounds_S := Bounds_S), call_safe := call_safe (Bounds_S := Bounds_S) }

end Proof
end larger
