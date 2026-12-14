import WaterClaimsOwed
import WaterProof

/-! The proofs about WaterClaims: a DRAFT by draft.py. Nothing here is trusted, and nothing here says
what is owed: that is `WaterClaims.Owed`, generated from the class. Each statement was tried by the
automatic proofs; a statement they did not close is `sorry`, marked LEFT, which the audit refuses. -/

set_option maxHeartbeats 400000

namespace WaterClaims
namespace Proof

theorem never_more_than_full : ((∀ (w1 : Water), Water.Inv w1 → ((∃ r2, Water.level w1 = some (w1, r2) ∧ (r2 ≤ 1000#32)) ∧ True)) ∧ True) := by
  intros; simp_all [Water.Inv, Water.raw, Water.new, Water.level, Water.take_pre, Water.take, Water.fill, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem new_is_full : (∃ w1, Water.new = some w1 ∧ ((∃ r2, Water.level w1 = some (w1, r2) ∧ (r2 = 1000#32)) ∧ True)) := by
  intros; simp_all [Water.Inv, Water.raw, Water.new, Water.level, Water.take_pre, Water.take, Water.fill, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem filled_is_full : ((∀ (w1 : Water), Water.Inv w1 → (∃ w2, Water.fill w1 = some (w2, ()) ∧ ((∃ r3, Water.level w2 = some (w2, r3) ∧ (r3 = 1000#32)) ∧ True))) ∧ True) := by
  intros; simp_all [Water.Inv, Water.raw, Water.new, Water.level, Water.take_pre, Water.take, Water.fill, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem all_taken_from_full_is_empty : (∃ w1, Water.new = some w1 ∧ (∃ w2, Water.take w1 (1000#32) = some (w2, ()) ∧ ((∃ r3, Water.level w2 = some (w2, r3) ∧ (r3 = 0#32)) ∧ True))) := by
  intros; simp_all [Water.Inv, Water.raw, Water.new, Water.level, Water.take_pre, Water.take, Water.fill, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem taken_from_full_loop1 : ∀ (n : BitVec 32), 0#32 ≤ n → n ≤ 1000#32 → (∃ w1, Water.new = some w1 ∧ (∃ w2, Water.take w1 (n) = some (w2, ()) ∧ ((∃ r3, Water.level w2 = some (w2, r3) ∧ (r3 = (1000#32 - n))) ∧ True))) := by
  intros; simp_all [Water.Inv, Water.raw, Water.new, Water.level, Water.take_pre, Water.take, Water.fill, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

/-- Everything owed. -/
theorem owed : WaterClaims.Owed :=
  { never_more_than_full, new_is_full, filled_is_full, all_taken_from_full_is_empty, taken_from_full_loop1 }

end Proof
end WaterClaims
