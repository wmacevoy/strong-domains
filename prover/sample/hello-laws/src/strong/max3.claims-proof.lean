import max3ClaimsOwed
import max3Proof

/-! The proofs about max3Claims: a DRAFT by draft.py. Nothing here is trusted, and nothing here says
what is owed: that is `max3Claims.Owed`, generated from the class. Each statement was tried by the
automatic proofs; a statement they did not close is `sorry`, marked LEFT, which the audit refuses. -/

set_option maxHeartbeats 400000

namespace max3Claims
namespace Proof

section
variable {max_S : Type} [max.ABI max_S] [laws_max : max.Laws max_S]
include laws_max

theorem max3_is_at_least_each_loop3 : ∀ (a : BitVec 32) (b : BitVec 32) (c : BitVec 32), ((∃ r1 r2 r3, (max3.call (max_S := max_S)) (max3.raw (max_S := max_S)) (a) (b) (c) = some ((max3.raw (max_S := max_S)), r1) ∧ (max3.call (max_S := max_S)) (max3.raw (max_S := max_S)) (a) (b) (c) = some ((max3.raw (max_S := max_S)), r2) ∧ (max3.call (max_S := max_S)) (max3.raw (max_S := max_S)) (a) (b) (c) = some ((max3.raw (max_S := max_S)), r3) ∧ (((r1 ≥ a) ∧ (r2 ≥ b)) ∧ (r3 ≥ c))) ∧ True) := by
  intro a b c
  -- The first call of max3 is max(a, b) and the second is max(that, c); each is a call of max
  -- on the same state, so the laws' loop claim gives its result, and both results agree.
  obtain ⟨⟨p1, p2, hp1, hp2, hpa, hpb⟩, -⟩ := max.Laws.max_is_the_larger_loop2 (S := max_S) a b
  have hpe : p1 = p2 := by simpa using hp1.symm.trans hp2
  obtain ⟨⟨q1, q2, hq1, hq2, hqa, hqc⟩, -⟩ := max.Laws.max_is_the_larger_loop2 (S := max_S) p1 c
  have hqe : q1 = q2 := by simpa using hq1.symm.trans hq2
  refine ⟨⟨q1, q1, q1, ?_, ?_, ?_, ⟨⟨?_, ?_⟩, ?_⟩⟩, trivial⟩
  · simp [max3.call, hp1, hq1]
  · simp [max3.call, hp1, hq1]
  · simp [max3.call, hp1, hq1]
  · bv_omega
  · bv_omega
  · bv_omega

end

/-- Everything owed, of every implementation of what it uses that keeps its laws. -/
theorem owed : max3Claims.Owed :=
  fun max_S _ _ => { max3_is_at_least_each_loop3 := max3_is_at_least_each_loop3 (max_S := max_S) }

end Proof
end max3Claims
