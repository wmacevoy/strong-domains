import SlotClaimsOwed

namespace SlotClaims
namespace Proof

theorem owed : SlotClaims.Owed :=
  { a_new_slot_reads_zero := by
      simp [Slot.new, Slot.raw, Slot.read, Prooc.fill, Prooc.get, Prooc.set, bind, pure, Option.bind] }

end Proof
end SlotClaims
