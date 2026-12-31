import AisleClaimsOwed
import AisleProof
import BayClaimsProof

/-! The proof of what Stock::Aisle claims, of every aisle there can be and of one made: every state of
an aisle, over every state of a keg that keeps Kegs's laws. Of its bay it uses what is claimed and
proved of a bay, a member of its own domain; of the keg nothing but through that. Nothing here is
trusted: Lean checks it, and the audit. -/

namespace AisleClaims
namespace Proof

section
variable {Keg_S : Type} [Keg.ABI Keg_S] [laws_Keg : Keg.Laws Keg_S]
include laws_Keg

theorem refilled_is_full : ((∀ (a'1 : (Aisle Keg_S)), (Aisle.Inv (Keg_S := Keg_S)) a'1 → (∃ a'2, (Aisle.refill (Keg_S := Keg_S)) a'1 = some (a'2, ()) ∧ ((∃ r'3, (Aisle.level (Keg_S := Keg_S)) a'2 = some (a'2, r'3) ∧ (r'3 = 2000#32)) ∧ True))) ∧ True) := by
  refine ⟨fun a ha => ?_, trivial⟩
  obtain ⟨s2, hs2, ⟨r, hr, hr2⟩, -⟩ := (BayClaims.Proof.refilled_is_full (Keg_S := Keg_S)).1 a.bay ha.1
  subst hr2
  exact ⟨{ a with bay := s2 }, by simp [Aisle.refill, hs2], ⟨2000#32, by simp [Aisle.level, hr], rfl⟩, trivial⟩

theorem new_refilled_is_full : (∃ a'1, (Aisle.new (Keg_S := Keg_S)) = some a'1 ∧ (∃ a'2, (Aisle.refill (Keg_S := Keg_S)) a'1 = some (a'2, ()) ∧ ((∃ r'3, (Aisle.level (Keg_S := Keg_S)) a'2 = some (a'2, r'3) ∧ (r'3 = 2000#32)) ∧ True))) := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (Aisle.Proof.new_safe (Keg_S := Keg_S))
  exact ⟨a, ha, (refilled_is_full (Keg_S := Keg_S)).1 a (Aisle.Proof.new_inv a ha)⟩

end

/-- Everything claimed, of every implementation of what it uses that keeps its laws. -/
theorem owed : AisleClaims.Owed :=
  fun Keg_S _ _ => { refilled_is_full := refilled_is_full (Keg_S := Keg_S), new_refilled_is_full := new_refilled_is_full (Keg_S := Keg_S) }

end Proof
end AisleClaims
