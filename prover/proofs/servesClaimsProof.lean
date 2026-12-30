import servesClaimsOwed
import servesProof

/-! The proof of what Bar::serves claims, of every keg that keeps Kegs's laws and every gauge that
keeps Sight's: it knows of the gauge's answer what Sight's law says of it in Kegs's words (the
level), and nothing of how either is written. Nothing here is trusted: Lean checks it, and the audit. -/

set_option maxHeartbeats 400000

namespace servesClaims
namespace Proof

section
variable {Keg_S : Type} [Keg.ABI Keg_S] [laws_Keg : Keg.Laws Keg_S]
variable {holds_S : Type} [holds.ABI holds_S Keg_S] [laws_holds : holds.Laws holds_S Keg_S]
include laws_Keg laws_holds

theorem a_pull_offered_is_there : ((∀ (t'1 : Keg_S), (Keg.ABI.Inv (S := Keg_S)) t'1 → ((∃ r'2 r'3, (serves.call (Keg_S := Keg_S) (holds_S := holds_S)) (serves.raw (Keg_S := Keg_S) (holds_S := holds_S)) (t'1) = some ((serves.raw (Keg_S := Keg_S) (holds_S := holds_S)), r'2) ∧ (Keg.ABI.level (S := Keg_S)) t'1 = some (t'1, r'3) ∧ ((r'2 = 0#32) ∨ (r'3 ≥ 250#32))) ∧ ((∃ r'4, (serves.call (Keg_S := Keg_S) (holds_S := holds_S)) (serves.raw (Keg_S := Keg_S) (holds_S := holds_S)) (t'1) = some ((serves.raw (Keg_S := Keg_S) (holds_S := holds_S)), r'4) ∧ (r'4 ≤ 2#32)) ∧ True))) ∧ True) := by
  refine ⟨fun t ht => ?_, trivial⟩
  obtain ⟨⟨a, la, ha, hla, hA⟩, -⟩ :=
    (holds.Laws.holds_is_level_at_least_loop1 (S := holds_S) (Keg_S := Keg_S) 500#32).1 t ht
  obtain ⟨⟨b, lb, hb, hlb, hB⟩, -⟩ :=
    (holds.Laws.holds_is_level_at_least_loop1 (S := holds_S) (Keg_S := Keg_S) 250#32).1 t ht
  have e : lb = la := by rw [hla] at hlb; exact ((Prod.mk.inj (Option.some.inj hlb)).2).symm
  subst e
  obtain ⟨r, hc, hr⟩ : ∃ r, (serves.call (Keg_S := Keg_S) (holds_S := holds_S)) (serves.raw (Keg_S := Keg_S) (holds_S := holds_S)) t
      = some ((serves.raw (Keg_S := Keg_S) (holds_S := holds_S)), r)
      ∧ ((r = 2#32 ∧ a ≠ 0#8) ∨ (r = 1#32 ∧ b ≠ 0#8) ∨ r = 0#32) := by
    simp only [serves.call, serves.raw, ha, hb]
    by_cases h1 : a = 0#8 <;> by_cases h2 : b = 0#8 <;> simp [h1, h2]
  refine ⟨⟨r, lb, hc, hlb, ?_⟩, ⟨r, hc, ?_⟩, trivial⟩
  · rcases hr with ⟨-, h1⟩ | ⟨-, h2⟩ | h0
    · right
      rcases hA with hA | hA
      · exact absurd h1 hA
      · bv_omega
    · right
      rcases hB with hB | hB
      · exact absurd h2 hB
      · exact hB
    · left; exact h0
  · rcases hr with ⟨h, -⟩ | ⟨h, -⟩ | h <;> subst h <;> decide

end

/-- Everything owed, of every implementation of what it uses that keeps its laws. -/
theorem owed : servesClaims.Owed :=
  fun Keg_S _ _ holds_S _ _ => { a_pull_offered_is_there := a_pull_offered_is_there (Keg_S := Keg_S) (holds_S := holds_S) }

end Proof
end servesClaims
