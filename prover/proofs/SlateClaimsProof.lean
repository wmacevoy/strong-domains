import SlateClaimsOwed
import SlateProof

/-! The proofs of what Slate claims: in pints, a public constant of Jugs, which Slate uses; it is of
Jug's ABI with its value (568), and nothing else of Jugs is here but its laws, of which none is needed.
Nothing here is trusted: Lean checks it, and the audit. -/

namespace SlateClaims
namespace Proof

section
variable {Jug_S : Type} [Jug.ABI Jug_S] [laws_Jug : Jug.Laws Jug_S]
include laws_Jug

theorem never_more_than_a_pint_over : ((∀ (s'1 : Slate), (Slate.Inv (Jug_S := Jug_S)) s'1 → ((∃ r'2, (Slate.owed (Jug_S := Jug_S)) s'1 = some (s'1, r'2) ∧ (r'2 ≤ (3000#32 + 568#32))) ∧ True)) ∧ True) := by
  refine ⟨fun s hs => ⟨⟨s.ml, by simp [Slate.owed], ?_⟩, trivial⟩, trivial⟩
  simpa [Slate.Inv] using hs

end

/-- Everything owed, of every implementation of what it uses that keeps its laws. -/
theorem owed : SlateClaims.Owed :=
  fun Jug_S _ _ => { never_more_than_a_pint_over := never_more_than_a_pint_over (Jug_S := Jug_S) }

end Proof
end SlateClaims
