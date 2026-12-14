import bounded_ofClaimsOwed
import bounded_ofProof

/-! The proofs about bounded_ofClaims: a DRAFT by draft.py. Nothing here is trusted, and nothing here says
what is owed: that is `bounded_ofClaims.Owed`, generated from the class. Each statement was tried by the
automatic proofs; a statement they did not close is `sorry`, marked LEFT, which the audit refuses. -/

set_option maxHeartbeats 400000

namespace bounded_ofClaims
namespace Proof

theorem a_number_is_within_its_bounds : ((∀ (b1 : (bounded_of (BitVec 32))), (bounded_of.Inv 0#32 100#32) b1 → ((∃ r2, (bounded_of.number 0#32 100#32) b1 = some (b1, r2) ∧ (r2 ≤ 100#32)) ∧ True)) ∧ True) := by
  intros; simp_all [bounded_of.Inv, bounded_of.raw, bounded_of.new_pre, bounded_of.new, bounded_of.checked, bounded_of.number, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem every_number_is_within_its_bounds : ∀ {T : Type} [LE T] [DecidableLE T] [Inhabited T] (A : T) (B : T), ((∀ (b1 : (bounded_of (T))), (bounded_of.Inv A B) b1 → ((∃ r2 r3, (bounded_of.number A B) b1 = some (b1, r2) ∧ (bounded_of.number A B) b1 = some (b1, r3) ∧ ((A ≤ r2) ∧ (r3 ≤ B))) ∧ True)) ∧ True) := by
  intros; simp_all [bounded_of.Inv, bounded_of.raw, bounded_of.new_pre, bounded_of.new, bounded_of.checked, bounded_of.number, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem it_is_what_it_was_made_of_loop1 : ∀ (n : BitVec 32), 0#32 ≤ n → n ≤ 100#32 → (∃ b1, (bounded_of.new 0#32 100#32) (n) = some b1 ∧ ((∃ r2, (bounded_of.number 0#32 100#32) b1 = some (b1, r2) ∧ (r2 = n)) ∧ True)) := by
  intros; simp_all [bounded_of.Inv, bounded_of.raw, bounded_of.new_pre, bounded_of.new, bounded_of.checked, bounded_of.number, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

/-- Everything owed. -/
theorem owed : bounded_ofClaims.Owed :=
  { a_number_is_within_its_bounds, every_number_is_within_its_bounds, it_is_what_it_was_made_of_loop1 }

end Proof
end bounded_ofClaims
