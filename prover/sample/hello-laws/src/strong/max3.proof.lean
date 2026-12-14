import max3Owed

/-! The proofs about max3: a DRAFT by draft.py. Nothing here is trusted, and nothing here says
what is owed: that is `max3.Owed`, generated from the class. Each statement was tried by the
automatic proofs; a statement they did not close is `sorry`, marked LEFT, which the audit refuses. -/

set_option maxHeartbeats 400000

namespace max3
namespace Proof

section
variable {max_S : Type} [max.ABI max_S] [laws_max : max.Laws max_S]
include laws_max

theorem new_safe : (max3.new (max_S := max_S)).isSome := by
  intros; simp_all [max3.Inv, max3.raw, max3.new, max3.call, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem new_inv : ∀ (me : max3), max3.new (max_S := max_S) = some me → max3.Inv (max_S := max_S) me := by
  intros; simp_all [max3.Inv, max3.raw, max3.new, max3.call, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem call_safe : ∀ (me : max3) (a : BitVec 32) (b : BitVec 32) (c : BitVec 32), max3.Inv (max_S := max_S) me → (max3.call (max_S := max_S) me a b c).isSome := by
  intro me a b c h
  have hraw : max.ABI.Inv (S := max_S) (max.ABI.raw (S := max_S)) :=
    max.Laws.new_inv (S := max_S) _ max.Laws.new_raw
  have h1 := max.Laws.call_safe (S := max_S) (max.ABI.raw (S := max_S)) a b hraw
  obtain ⟨⟨s1, r1⟩, e1⟩ := Option.isSome_iff_exists.mp h1
  have h2 := max.Laws.call_safe (S := max_S) (max.ABI.raw (S := max_S)) r1 c hraw
  obtain ⟨⟨s2, r2⟩, e2⟩ := Option.isSome_iff_exists.mp h2
  simp [max3.call, e1, e2]

end

/-- Everything owed, of every implementation of what it uses that keeps its laws. -/
theorem owed : max3.Owed :=
  fun max_S _ _ => { new_safe := new_safe (max_S := max_S), new_inv := new_inv (max_S := max_S), call_safe := call_safe (max_S := max_S) }

end Proof
end max3
