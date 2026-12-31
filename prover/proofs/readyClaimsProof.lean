import readyClaimsOwed
import readyProof

/-! The proof of what Prime::ready claims, of every source: of every state of anything that keeps the
vocabulary Flow::Source's laws. No class is named here: what a filled source holds is the vocabulary's
law. Nothing here is trusted: Lean checks it, and the audit. -/

set_option maxHeartbeats 400000

namespace readyClaims
namespace Proof

section
variable {Source_S : Type} [Source.ABI Source_S] [laws_Source : Source.Laws Source_S]
include laws_Source

theorem after_ready_a_pull_is_there : ((∀ (s'1 : Source_S), (Source.ABI.Inv (S := Source_S)) s'1 → (∃ s'2, (ready.call (Source_S := Source_S)) (ready.raw (Source_S := Source_S)) (s'1) = some ((ready.raw (Source_S := Source_S)), ((), s'2)) ∧ ((∃ r'3, (Source.ABI.level (S := Source_S)) s'2 = some (s'2, r'3) ∧ (r'3 ≥ 250#32)) ∧ True))) ∧ True) := by
  refine ⟨fun s hs => ?_, trivial⟩
  obtain ⟨⟨s', a⟩, h⟩ := Option.isSome_iff_exists.mp (Source.Laws.level_safe (S := Source_S) s hs)
  have hsame := Source.Laws.level_same (S := Source_S) s s' a h
  subst hsame
  by_cases hlt : a < 250#32
  · obtain ⟨s2, hf, ⟨l, hl, hge⟩, -⟩ := (Source.Laws.a_filled_source_holds_a_pull (S := Source_S)).1 s' hs
    exact ⟨s2, by simp [ready.call, ready.raw, h, hlt, hf], ⟨l, hl, hge⟩, trivial⟩
  · exact ⟨s', by simp [ready.call, ready.raw, h, hlt], ⟨a, h, BitVec.not_lt.mp hlt⟩, trivial⟩

end

/-- Everything owed, of every implementation of what it uses that keeps its laws. -/
theorem owed : readyClaims.Owed :=
  fun Source_S _ _ => { after_ready_a_pull_is_there := after_ready_a_pull_is_there (Source_S := Source_S) }

end Proof
end readyClaims
