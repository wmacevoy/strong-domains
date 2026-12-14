import PercentClaimsOwed
import PercentProof

/-! The proofs about PercentClaims: a DRAFT by draft.py. Nothing here is trusted, and nothing here says
what is owed: that is `PercentClaims.Owed`, generated from the class. Each statement was tried by the
automatic proofs; a statement they did not close is `sorry`, marked LEFT, which the audit refuses. -/

set_option maxHeartbeats 400000

namespace PercentClaims
namespace Proof

theorem a_percent_is_at_most_100 : ((∀ (p1 : Percent), Percent.Inv p1 → ((∃ r2, Percent.number p1 = some (p1, r2) ∧ (r2 ≤ 100#32)) ∧ True)) ∧ True) := by
  intros; simp_all [Percent.Inv, Percent.raw, Percent.new, Percent.number, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem a_percent_of_at_most_100_is_itself_loop1 : ∀ (n : BitVec 32), 0#32 ≤ n → n ≤ 100#32 → (∃ p1, Percent.new (n) = some p1 ∧ ((∃ r2, Percent.number p1 = some (p1, r2) ∧ (r2 = n)) ∧ True)) := by
  intros; simp_all [Percent.Inv, Percent.raw, Percent.new, Percent.number, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem a_percent_is_the_remainder_loop1 : ∀ (n : BitVec 32), (∃ p1, Percent.new (n) = some p1 ∧ ((∃ r2, Percent.number p1 = some (p1, r2) ∧ (r2 = (n % 101#32))) ∧ True)) := by
  intros; simp_all [Percent.Inv, Percent.raw, Percent.new, Percent.number, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

/-- Everything owed. -/
theorem owed : PercentClaims.Owed :=
  { a_percent_is_at_most_100, a_percent_of_at_most_100_is_itself_loop1, a_percent_is_the_remainder_loop1 }

end Proof
end PercentClaims
