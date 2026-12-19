import SlotClaimsOwed

namespace SlotClaims
namespace Proof

theorem owed : SlotClaims.Owed := by
  constructor
  · intro i
    simp [Slot.new, Slot.raw, Slot.get, Prooc.set, Prooc.get]
    intro hi
    have h : i.toNat < 4 := by bv_omega
    simp [h]
  · intro i v
    simp [Slot.new, Slot.raw, Slot.get, Slot.put, Prooc.set, Prooc.get]
    all_goals (repeat' split)
    all_goals (try simp_all)
    all_goals (try bv_omega)

end Proof
end SlotClaims
