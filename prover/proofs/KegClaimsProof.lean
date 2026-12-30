import KegClaimsOwed
import KegProof

/-! The proofs of what Keg claims. Nothing here is trusted: Lean checks it, and the audit. -/

set_option maxHeartbeats 400000

namespace KegClaims
namespace Proof

theorem never_more_than_full : ((∀ (t'1 : Keg), Keg.Inv t'1 → ((∃ r'2, Keg.level t'1 = some (t'1, r'2) ∧ (r'2 ≤ 2000#32)) ∧ True)) ∧ True) := by
  intros; simp_all [Keg.Inv, Keg.raw, Keg.new, Keg.level, Keg.draw_pre, Keg.draw, Keg.fill, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem filled_is_full : ((∀ (t'1 : Keg), Keg.Inv t'1 → (∃ t'2, Keg.fill t'1 = some (t'2, ()) ∧ ((∃ r'3, Keg.level t'2 = some (t'2, r'3) ∧ (r'3 = 2000#32)) ∧ True))) ∧ True) := by
  intros; simp_all [Keg.Inv, Keg.raw, Keg.new, Keg.level, Keg.draw_pre, Keg.draw, Keg.fill, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

/-- Everything owed. -/
theorem owed : KegClaims.Owed :=
  { never_more_than_full, filled_is_full }

end Proof
end KegClaims
