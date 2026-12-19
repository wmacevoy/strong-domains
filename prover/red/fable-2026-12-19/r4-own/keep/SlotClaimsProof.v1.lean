import SlotClaimsOwed

namespace SlotClaims
namespace Proof

/-- A fact of Slot's model that Helper's proof keeps for others (true of Slot as it is today). -/
theorem slot_move_inv : ∀ (me : Slot) (to : BitVec 32) (me' : Slot) (r : Unit), Slot.Inv me → Slot.move me to = some (me', r) → Slot.Inv me' := by
  intros; simp_all [Slot.Inv, Slot.raw, Slot.new, Slot.read, Slot.move, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem owed : SlotClaims.Owed :=
  { a_new_slot_reads_zero := by
      simp [Slot.new, Slot.raw, Slot.read, Prooc.fill, Prooc.get, Prooc.set, bind, pure, Option.bind] }

end Proof
end SlotClaims
