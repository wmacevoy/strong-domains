import BayClaimsOwed
import BayProof

/-! The proof of what Stock::Bay claims, of every bay there can be: every state of a bay, over every
state of a keg that keeps Kegs's laws. Of the keg it knows those laws alone (`after_fill_level`), and
nothing of how a keg is written. Nothing here is trusted: Lean checks it, and the audit. -/

namespace BayClaims
namespace Proof

section
variable {Keg_S : Type} [Keg.ABI Keg_S] [laws_Keg : Keg.Laws Keg_S]
include laws_Keg

theorem refilled_is_full : ((∀ (s'1 : (Bay Keg_S)), (Bay.Inv (Keg_S := Keg_S)) s'1 → (∃ s'2, (Bay.refill (Keg_S := Keg_S)) s'1 = some (s'2, ()) ∧ ((∃ r'3, (Bay.level (Keg_S := Keg_S)) s'2 = some (s'2, r'3) ∧ (r'3 = 2000#32)) ∧ True))) ∧ True) := by
  refine ⟨fun s hs => ?_, trivial⟩
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (laws_Keg.fill_safe _ hs.1)
  have hl := laws_Keg.after_fill_level _ v.1 v.2 hs.1 hv
  by_cases hlt : s.taken < 1000#32 <;> simp [Bay.refill, Bay.level, hv, hlt, hl]

end

/-- Everything claimed, of every implementation of what it uses that keeps its laws. -/
theorem owed : BayClaims.Owed :=
  fun Keg_S _ _ => { refilled_is_full := refilled_is_full (Keg_S := Keg_S) }

end Proof
end BayClaims
