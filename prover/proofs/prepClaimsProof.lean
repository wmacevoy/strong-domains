import prepClaimsOwed
import prepProof

/-! The proof of what Cook::prep claims, of every vat that keeps Vats's laws: after prep it holds a pull's
water. It is ready's claim, proved once of every source, had of a vat by the vat's fit (prep.Proof.step);
nothing of how ready or a vat is written. Nothing here is trusted: Lean checks it, and the audit. -/

set_option maxHeartbeats 400000

namespace prepClaims
namespace Proof

section
variable {Vat_S : Type} [Vat.ABI Vat_S] [laws_Vat : Vat.Laws Vat_S]
variable {ready_S : Type} [ready.ABI ready_S Vat_S] [laws_ready : ready.Laws ready_S Vat_S]
include laws_Vat laws_ready

theorem after_prep_a_pull_is_there : ((∀ (v'1 : Vat_S), (Vat.ABI.Inv (S := Vat_S)) v'1 → (∃ v'2, (prep.call (Vat_S := Vat_S) (ready_S := ready_S)) (prep.raw (Vat_S := Vat_S) (ready_S := ready_S)) (v'1) = some ((prep.raw (Vat_S := Vat_S) (ready_S := ready_S)), ((), v'2)) ∧ ((∃ r'3, (Vat.ABI.level (S := Vat_S)) v'2 = some (v'2, r'3) ∧ (r'3 ≥ 250#32)) ∧ True))) ∧ True) := by
  refine ⟨fun t ht => ?_, trivial⟩
  obtain ⟨t1, h1, -, l, hl, hge⟩ := prep.Proof.step (ready_S := ready_S) t ht
  exact ⟨t1, by simp [prep.call, prep.raw, h1], ⟨l, hl, hge⟩, trivial⟩

end

/-- Everything owed, of every implementation of what it uses that keeps its laws. -/
theorem owed : prepClaims.Owed :=
  fun Vat_S _ _ ready_S _ _ => { after_prep_a_pull_is_there := after_prep_a_pull_is_there (Vat_S := Vat_S) (ready_S := ready_S) }

end Proof
end prepClaims
