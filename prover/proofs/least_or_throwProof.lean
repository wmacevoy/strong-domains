import least_or_throwOwed

/-! The proofs about least_or_throw: a DRAFT by draft.py. Nothing here is trusted, and nothing here says
what is owed: that is `least_or_throw.Owed`, generated from the class. Each statement was tried by the
automatic proofs; a statement they did not close is `sorry`, marked LEFT, which the audit refuses. -/

set_option maxHeartbeats 400000

namespace least_or_throw
namespace Proof

section
variable {Pile_S : Type} [Pile.ABI Pile_S] [laws_Pile : Pile.Laws Pile_S]
include laws_Pile

theorem new_safe : (least_or_throw.new (Pile_S := Pile_S)).isSome := by
  intros; simp_all [least_or_throw.Inv, least_or_throw.raw, least_or_throw.new, least_or_throw.call, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem new_inv : ∀ (me : least_or_throw), least_or_throw.new (Pile_S := Pile_S) = some me → least_or_throw.Inv (Pile_S := Pile_S) me := by
  intros; simp_all [least_or_throw.Inv, least_or_throw.raw, least_or_throw.new, least_or_throw.call, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem call_safe : ∀ (me : least_or_throw) (a : BitVec 32), least_or_throw.Inv (Pile_S := Pile_S) me → (least_or_throw.call (Pile_S := Pile_S) me a).isSome := by
  intro me a h
  obtain ⟨p1, hp1⟩ := Option.isSome_iff_exists.mp laws_Pile.new_safe
  have hi1 := laws_Pile.new_inv p1 hp1
  by_cases ha : a > 0#32
  · obtain ⟨⟨p2, u⟩, hp2⟩ := Option.isSome_iff_exists.mp (laws_Pile.add_safe p1 a hi1)
    have hi2 := laws_Pile.add_inv p1 a p2 u hi1 hp2
    obtain ⟨⟨p3, o⟩, hp3⟩ := Option.isSome_iff_exists.mp (laws_Pile.least_safe p2 hi2)
    simp [least_or_throw.call, hp1, ha, hp2, hp3]
    cases o <;> simp
  · obtain ⟨⟨p3, o⟩, hp3⟩ := Option.isSome_iff_exists.mp (laws_Pile.least_safe p1 hi1)
    simp [least_or_throw.call, hp1, ha, hp3]
    cases o <;> simp

end

/-- Everything owed, of every implementation of what it uses that keeps its laws. -/
theorem owed : least_or_throw.Owed :=
  fun Pile_S _ _ => { new_safe := new_safe (Pile_S := Pile_S), new_inv := new_inv (Pile_S := Pile_S), call_safe := call_safe (Pile_S := Pile_S) }

end Proof
end least_or_throw
