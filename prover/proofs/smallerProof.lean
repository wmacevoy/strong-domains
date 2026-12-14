import smallerOwed

/-! The proofs about smaller: a DRAFT by draft.py. Nothing here is trusted, and nothing here says
what is owed: that is `smaller.Owed`, generated from the class. Each statement was tried by the
automatic proofs; a statement they did not close is `sorry`, marked LEFT, which the audit refuses. -/

set_option maxHeartbeats 400000

namespace smaller
namespace Proof

section
variable {Pile_S : Type} [Pile.ABI Pile_S] [laws_Pile : Pile.Laws Pile_S]
include laws_Pile

theorem new_safe : (smaller.new (Pile_S := Pile_S)).isSome := by
  intros; simp_all [smaller.Inv, smaller.raw, smaller.new, smaller.call, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem new_inv : ∀ (me : smaller), smaller.new (Pile_S := Pile_S) = some me → smaller.Inv (Pile_S := Pile_S) me := by
  intros; simp_all [smaller.Inv, smaller.raw, smaller.new, smaller.call, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem call_safe : ∀ (me : smaller) (a : BitVec 32) (b : BitVec 32), smaller.Inv (Pile_S := Pile_S) me → (smaller.call (Pile_S := Pile_S) me a b).isSome := by
  intro me a b _
  obtain ⟨p0, hp0⟩ := Option.isSome_iff_exists.mp (Pile.Laws.new_safe (S := Pile_S))
  have i0 := Pile.Laws.new_inv (S := Pile_S) p0 hp0
  obtain ⟨⟨p1, u1⟩, hp1⟩ := Option.isSome_iff_exists.mp (Pile.Laws.add_safe (S := Pile_S) p0 a i0)
  have i1 := Pile.Laws.add_inv (S := Pile_S) p0 a p1 u1 i0 hp1
  obtain ⟨⟨p2, u2⟩, hp2⟩ := Option.isSome_iff_exists.mp (Pile.Laws.add_safe (S := Pile_S) p1 b i1)
  have i2 := Pile.Laws.add_inv (S := Pile_S) p1 b p2 u2 i1 hp2
  obtain ⟨⟨p3, r3⟩, hp3⟩ := Option.isSome_iff_exists.mp (Pile.Laws.least_safe (S := Pile_S) p2 i2)
  simp [smaller.call, hp0, hp1, hp2, hp3]
  cases r3 <;> simp

theorem call_never_throws : ∀ (me : smaller) (a : BitVec 32) (b : BitVec 32) (me' : smaller) (r : Prooc.Outcome (BitVec 32)), smaller.Inv (Pile_S := Pile_S) me → smaller.call (Pile_S := Pile_S) me a b = some (me', r) → r ≠ Prooc.Outcome.thrown := by
  intro me a b me' r _ h
  obtain ⟨p1, hp1, p2, hp2, p3, hp3, ⟨r4, hl, -⟩, -⟩ := Pile.Laws.two_numbers_the_least_is_the_smaller_loop2 (S := Pile_S) a b
  simp [smaller.call, hp1, hp2, hp3, hl] at h
  obtain ⟨-, rfl⟩ := h
  simp

end

/-- Everything owed, of every implementation of what it uses that keeps its laws. -/
theorem owed : smaller.Owed :=
  fun Pile_S _ _ => { new_safe := new_safe (Pile_S := Pile_S), new_inv := new_inv (Pile_S := Pile_S), call_safe := call_safe (Pile_S := Pile_S), call_never_throws := call_never_throws (Pile_S := Pile_S) }

end Proof
end smaller
