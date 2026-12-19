import LotClaimsOwed

namespace LotClaims
namespace Proof

theorem owed : LotClaims.Owed := by
  constructor
  intro n
  by_cases h : n = 70000#32
  · refine ⟨.thrown, ?_, ?_, trivial⟩
    · simp [Lot.new, h]
    · simp
  · refine ⟨.gave { Lot.raw with size := n }, ?_, ?_, trivial⟩
    · simp [Lot.new, h]
    · simp

end Proof
end LotClaims
