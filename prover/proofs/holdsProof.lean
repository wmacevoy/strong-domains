import holdsOwed

/-! The proofs about holds: drafted by draft.py, call_safe by hand from Keg's laws. Nothing here is trusted, and nothing here says
what is owed: that is `holds.Owed`, generated from the class. Each statement was tried by the
automatic proofs; a statement they did not close is `sorry`, marked LEFT, which the audit refuses. -/

set_option maxHeartbeats 400000

namespace holds
namespace Proof

section
variable {Keg_S : Type} [Keg.ABI Keg_S] [laws_Keg : Keg.Laws Keg_S]
include laws_Keg

theorem new_safe : (holds.new (Keg_S := Keg_S)).isSome := by
  intros; simp_all [holds.Inv, holds.raw, holds.new, holds.call, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem new_inv : ∀ (me : holds), holds.new (Keg_S := Keg_S) = some me → holds.Inv (Keg_S := Keg_S) me := by
  intros; simp_all [holds.Inv, holds.raw, holds.new, holds.call, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem call_safe : ∀ (me : holds) (keg : Keg_S) (ml : BitVec 32), holds.Inv (Keg_S := Keg_S) me → (Keg.ABI.Inv (S := Keg_S)) keg → (holds.call (Keg_S := Keg_S) me keg ml).isSome := by
  intro me keg ml _ ht
  obtain ⟨⟨t', a⟩, h⟩ := Option.isSome_iff_exists.mp (Keg.Laws.level_safe (S := Keg_S) keg ht)
  simp [holds.call, h]

end

/-- Everything owed, of every implementation of what it uses that keeps its laws. -/
theorem owed : holds.Owed :=
  fun Keg_S _ _ => { new_safe := new_safe (Keg_S := Keg_S), new_inv := new_inv (Keg_S := Keg_S), call_safe := call_safe (Keg_S := Keg_S) }

end Proof
end holds
