import pairClaimsOwed
import pairProof

/-! The proof of what Shift::pair claims, of every keg that keeps Kegs's laws and every pull that keeps
Tap's: what the keg answers after pair pulls is known by Tap's laws (pair.Proof.steps), and nothing of
how pull or a keg is written. Nothing here is trusted: Lean checks it, and the audit. -/

set_option maxHeartbeats 400000

namespace pairClaims
namespace Proof

section
variable {Keg_S : Type} [Keg.ABI Keg_S] [laws_Keg : Keg.Laws Keg_S]
variable {pull_S : Type} [pull.ABI pull_S Keg_S] [laws_pull : pull.Laws pull_S Keg_S]
include laws_Keg laws_pull

theorem after_two_pulls_at_most_1750 : ((∀ (t'1 : Keg_S), (Keg.ABI.Inv (S := Keg_S)) t'1 → (∃ t'2, (pair.call (Keg_S := Keg_S) (pull_S := pull_S)) (pair.raw (Keg_S := Keg_S) (pull_S := pull_S)) (t'1) = some ((pair.raw (Keg_S := Keg_S) (pull_S := pull_S)), ((), t'2)) ∧ ((∃ r'3, (Keg.ABI.level (S := Keg_S)) t'2 = some (t'2, r'3) ∧ (r'3 ≤ 1750#32)) ∧ True))) ∧ True) := by
  refine ⟨fun t ht => ?_, trivial⟩
  obtain ⟨r1, t1, r2, t2, h1, h2, -, l, hl, hle⟩ := pair.Proof.steps (pull_S := pull_S) t ht
  exact ⟨t2, by simp [pair.call, pair.raw, h1, h2], ⟨l, hl, hle⟩, trivial⟩

end

/-- Everything owed, of every implementation of what it uses that keeps its laws. -/
theorem owed : pairClaims.Owed :=
  fun Keg_S _ _ pull_S _ _ => { after_two_pulls_at_most_1750 := after_two_pulls_at_most_1750 (Keg_S := Keg_S) (pull_S := pull_S) }

end Proof
end pairClaims
