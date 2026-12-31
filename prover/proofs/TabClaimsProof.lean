import TabClaimsOwed
import TabProof

/-! The proofs of what Tab claims: in pints, a constant of Jugs's header that Tab is written with, read
as its value (568). Nothing of Jugs is here but that number. Nothing here is trusted: Lean checks it,
and the audit. -/

namespace TabClaims
namespace Proof

theorem never_more_than_a_pint_over : ((∀ (t'1 : Tab), Tab.Inv t'1 → ((∃ r'2, Tab.owed t'1 = some (t'1, r'2) ∧ (r'2 ≤ (5000#32 + 568#32))) ∧ True)) ∧ True) := by
  refine ⟨fun t ht => ⟨⟨t.ml, by simp [Tab.owed], ?_⟩, trivial⟩, trivial⟩
  simpa [Tab.Inv] using ht

/-- Everything owed. -/
theorem owed : TabClaims.Owed :=
  { never_more_than_a_pint_over }

end Proof
end TabClaims
