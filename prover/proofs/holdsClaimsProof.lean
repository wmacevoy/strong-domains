import holdsClaimsOwed
import holdsProof

/-! The proof of what Sight::holds claims, of every keg that keeps Kegs's laws: it knows of the
keg that `level` answers and leaves it as it was (Keg's laws), and nothing of how. Nothing here
is trusted: Lean checks it, and the audit. -/

set_option maxHeartbeats 400000

namespace holdsClaims
namespace Proof

section
variable {Keg_S : Type} [Keg.ABI Keg_S] [laws_Keg : Keg.Laws Keg_S]
include laws_Keg

theorem holds_is_level_at_least_loop1 : ∀ (ml : BitVec 32), ((∀ (t'1 : Keg_S), (Keg.ABI.Inv (S := Keg_S)) t'1 → ((∃ r'2 r'3, (holds.call (Keg_S := Keg_S)) (holds.raw (Keg_S := Keg_S)) (t'1) (ml) = some ((holds.raw (Keg_S := Keg_S)), r'2) ∧ (Keg.ABI.level (S := Keg_S)) t'1 = some (t'1, r'3) ∧ ((¬ (r'2 ≠ 0#8)) ∨ (ml ≤ r'3))) ∧ ((∃ r'4 r'5, (holds.call (Keg_S := Keg_S)) (holds.raw (Keg_S := Keg_S)) (t'1) (ml) = some ((holds.raw (Keg_S := Keg_S)), r'4) ∧ (Keg.ABI.level (S := Keg_S)) t'1 = some (t'1, r'5) ∧ ((r'4 ≠ 0#8) ∨ (ml > r'5))) ∧ True))) ∧ True) := by
  intro ml
  refine ⟨fun t ht => ?_, trivial⟩
  obtain ⟨⟨t', a⟩, h⟩ := Option.isSome_iff_exists.mp (Keg.Laws.level_safe (S := Keg_S) t ht)
  have hs := Keg.Laws.level_same (S := Keg_S) t t' a h
  subst hs
  have hc : holds.call (Keg_S := Keg_S) (holds.raw (Keg_S := Keg_S)) t' ml
      = some (holds.raw (Keg_S := Keg_S), if ml ≤ a then 1#8 else 0#8) := by
    simp [holds.call, holds.raw, h]
  refine ⟨⟨_, a, hc, h, ?_⟩, ⟨_, a, hc, h, ?_⟩, trivial⟩
  · by_cases hle : ml ≤ a
    · right; exact hle
    · left; simp [hle]
  · by_cases hle : ml ≤ a
    · left; simp [hle]
    · right; exact BitVec.not_le.mp hle

end

/-- Everything owed, of every implementation of what it uses that keeps its laws. -/
theorem owed : holdsClaims.Owed :=
  fun Keg_S _ _ => { holds_is_level_at_least_loop1 := holds_is_level_at_least_loop1 (Keg_S := Keg_S) }

end Proof
end holdsClaims
