import BoxOwed

/-! The proofs about Box: a DRAFT by draft.py. Nothing here is trusted, and nothing here says
what is owed: that is `Box.Owed`, generated from the class. Each statement was tried by the
automatic proofs; a statement they did not close is `sorry`, marked LEFT, which the audit refuses. -/

set_option maxHeartbeats 400000

namespace Box
namespace Proof

section
variable {Cap_S : Type} [Cap.ABI Cap_S] [laws_Cap : Cap.Laws Cap_S]
include laws_Cap

theorem new_safe : (Box.new (Cap_S := Cap_S)).isSome := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (Cap.Laws.new_safe (S := Cap_S))
  simp [Box.new, hc]

theorem new_inv : ∀ (me : (Box Cap_S)), Box.new (Cap_S := Cap_S) = some me → Box.Inv (Cap_S := Cap_S) me := by
  intro me h
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (Cap.Laws.new_safe (S := Cap_S))
  have hi := laws_Cap.new_inv _ hc
  simp [Box.new, Box.raw, hc] at h
  subst h
  simp [Box.Inv, hi]

theorem put_safe : ∀ (me : (Box Cap_S)) (n : BitVec 32), Box.Inv (Cap_S := Cap_S) me → (Box.put (Cap_S := Cap_S) me n).isSome := by
  intro me n h
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (Cap.Laws.clip_safe (S := Cap_S) me.cap n h.1)
  simp [Box.put, hc]

theorem put_inv : ∀ (me : (Box Cap_S)) (n : BitVec 32) (me' : (Box Cap_S)) (r : Unit), Box.Inv (Cap_S := Cap_S) me → Box.put (Cap_S := Cap_S) me n = some (me', r) → Box.Inv (Cap_S := Cap_S) me' := by
  intro me n me' r h hp
  obtain ⟨⟨r2, hr2, hle⟩, -⟩ := (laws_Cap.never_over_100_loop1 n).1 me.cap h.1
  simp [Box.put, hr2] at hp
  obtain ⟨rfl, -⟩ := hp
  exact ⟨h.1, hle⟩

theorem get_safe : ∀ (me : (Box Cap_S)), Box.Inv (Cap_S := Cap_S) me → (Box.get (Cap_S := Cap_S) me).isSome := by
  intros; simp_all [Box.Inv, Box.raw, Box.new, Box.put, Box.get, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem get_same : ∀ (me : (Box Cap_S)) (me' : (Box Cap_S)) (r : BitVec 32), Box.get (Cap_S := Cap_S) me = some (me', r) → me' = me := by
  intros; simp_all [Box.Inv, Box.raw, Box.new, Box.put, Box.get, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

end

/-- Everything owed, of every implementation of what it uses that keeps its laws. -/
theorem owed : Box.Owed :=
  fun Cap_S _ _ => { new_safe := new_safe (Cap_S := Cap_S), new_inv := new_inv (Cap_S := Cap_S), put_safe := put_safe (Cap_S := Cap_S), put_inv := put_inv (Cap_S := Cap_S), get_safe := get_safe (Cap_S := Cap_S), get_same := get_same (Cap_S := Cap_S) }

end Proof
end Box
