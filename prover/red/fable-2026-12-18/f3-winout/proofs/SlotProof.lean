import SlotOwed

/-! The proofs about Slot: a DRAFT by draft.py. Nothing here is trusted, and nothing here says
what is owed: that is `Slot.Owed`, generated from the class. Each statement was tried by the
automatic proofs; a statement they did not close is `sorry`, marked LEFT, which the audit refuses. -/

set_option maxHeartbeats 400000

namespace Slot
namespace Proof

theorem new_safe : Slot.new.isSome := by
  intros; simp_all [Slot.Inv, Slot.raw, Slot.new, Slot.place, Slot.get, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem new_inv : ∀ (me : Slot), Slot.new = some me → Slot.Inv me := by
  intro me h
  simp [Slot.new, Slot.raw] at h
  subst h
  decide

theorem place_safe : ∀ (me : Slot), Slot.Inv me → (Slot.place me).isSome := by
  intros; simp_all [Slot.Inv, Slot.raw, Slot.new, Slot.place, Slot.get, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem place_inv : ∀ (me : Slot) (me' : Slot) (r : Unit), Slot.Inv me → Slot.place me = some (me', r) → Slot.Inv me' := by
  intros; simp_all [Slot.Inv, Slot.raw, Slot.new, Slot.place, Slot.get, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem get_safe : ∀ (me : Slot), Slot.Inv me → (Slot.get me).isSome := by
  intro me h
  have h4 : (me.«at»[0]).toNat < 4 := by
    simp [Slot.Inv, BitVec.slt, BitVec.toInt] at h
    omega
  simp [Slot.get, Prooc.get, h4]

theorem get_same : ∀ (me : Slot) (me' : Slot) (r : BitVec 8), Slot.get me = some (me', r) → me' = me := by
  intros; simp_all [Slot.Inv, Slot.raw, Slot.new, Slot.place, Slot.get, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

/-- Everything owed. -/
theorem owed : Slot.Owed :=
  { new_safe, new_inv, place_safe, place_inv, get_safe, get_same }

end Proof
end Slot
