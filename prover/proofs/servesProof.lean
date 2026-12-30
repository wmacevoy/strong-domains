import servesOwed

/-! The proofs about serves: drafted by draft.py, call_safe by hand from Sight's laws. Nothing here is trusted, and nothing here says
what is owed: that is `serves.Owed`, generated from the class. Each statement was tried by the
automatic proofs; a statement they did not close is `sorry`, marked LEFT, which the audit refuses. -/

set_option maxHeartbeats 400000

namespace serves
namespace Proof

section
variable {Keg_S : Type} [Keg.ABI Keg_S] [laws_Keg : Keg.Laws Keg_S]
variable {holds_S : Type} [holds.ABI holds_S Keg_S] [laws_holds : holds.Laws holds_S Keg_S]
include laws_Keg laws_holds

theorem new_safe : (serves.new (Keg_S := Keg_S) (holds_S := holds_S)).isSome := by
  intros; simp_all [serves.Inv, serves.raw, serves.new, serves.call, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem new_inv : ∀ (me : serves), serves.new (Keg_S := Keg_S) (holds_S := holds_S) = some me → serves.Inv (Keg_S := Keg_S) (holds_S := holds_S) me := by
  intros; simp_all [serves.Inv, serves.raw, serves.new, serves.call, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem call_safe : ∀ (me : serves) (keg : Keg_S), serves.Inv (Keg_S := Keg_S) (holds_S := holds_S) me → (Keg.ABI.Inv (S := Keg_S)) keg → (serves.call (Keg_S := Keg_S) (holds_S := holds_S) me keg).isSome := by
  intro me keg _ ht
  have hraw : (holds.ABI.Inv (S := holds_S)) (holds.ABI.raw (S := holds_S)) :=
    holds.Laws.new_inv (S := holds_S) (Keg_S := Keg_S) _ (holds.Laws.new_raw (S := holds_S) (Keg_S := Keg_S))
  obtain ⟨⟨e1, a⟩, h1⟩ := Option.isSome_iff_exists.mp
    (holds.Laws.call_safe (S := holds_S) (holds.ABI.raw (S := holds_S)) keg 500#32 hraw ht)
  obtain ⟨⟨e2, b⟩, h2⟩ := Option.isSome_iff_exists.mp
    (holds.Laws.call_safe (S := holds_S) (holds.ABI.raw (S := holds_S)) keg 250#32 hraw ht)
  simp only [serves.call, h1, h2]
  by_cases ha : a = 0#8 <;> by_cases hb : b = 0#8 <;> simp [ha, hb]

end

/-- Everything owed, of every implementation of what it uses that keeps its laws. -/
theorem owed : serves.Owed :=
  fun Keg_S _ _ holds_S _ _ => { new_safe := new_safe (Keg_S := Keg_S) (holds_S := holds_S), new_inv := new_inv (Keg_S := Keg_S) (holds_S := holds_S), call_safe := call_safe (Keg_S := Keg_S) (holds_S := holds_S) }

end Proof
end serves
