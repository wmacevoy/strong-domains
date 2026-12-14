import ScoreClaimsOwed
import ScoreProof

/-! The proofs about ScoreClaims: a DRAFT by draft.py. Nothing here is trusted, and nothing here says
what is owed: that is `ScoreClaims.Owed`, generated from the class. Each statement was tried by the
automatic proofs; a statement they did not close is `sorry`, marked LEFT, which the audit refuses. -/

set_option maxHeartbeats 400000

namespace ScoreClaims
namespace Proof

theorem a_score_is_at_most_100 : ((∀ (s1 : Score), Score.Inv s1 → ((∃ r2, Score.number s1 = some (s1, r2) ∧ (r2 ≤ 100#32)) ∧ True)) ∧ True) := by
  intros; simp_all [Score.Inv, Score.raw, Score.new_pre, Score.new, Score.number, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem a_score_is_what_it_was_made_of_loop1 : ∀ (n : BitVec 32), 0#32 ≤ n → n ≤ 100#32 → (∃ s1, Score.new (n) = some s1 ∧ ((∃ r2, Score.number s1 = some (s1, r2) ∧ (r2 = n)) ∧ True)) := by
  intros; simp_all [Score.Inv, Score.raw, Score.new_pre, Score.new, Score.number, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

/-- Everything owed. -/
theorem owed : ScoreClaims.Owed :=
  { a_score_is_at_most_100, a_score_is_what_it_was_made_of_loop1 }

end Proof
end ScoreClaims
