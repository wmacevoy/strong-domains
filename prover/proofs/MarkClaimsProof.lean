import MarkClaimsOwed
import MarkProof

/-! The proofs about MarkClaims: a DRAFT by draft.py. Nothing here is trusted, and nothing here says
what is owed: that is `MarkClaims.Owed`, generated from the class. Each statement was tried by the
automatic proofs; a statement they did not close is `sorry`, marked LEFT, which the audit refuses. -/

set_option maxHeartbeats 400000

namespace MarkClaims
namespace Proof

theorem a_mark_begins_with_four_zeros : ((∀ (m1 : Mark), Mark.Inv m1 → ((∃ r2 r3 r4 r5, Mark.at m1 (0#64) = some (m1, r2) ∧ Mark.at m1 (1#64) = some (m1, r3) ∧ Mark.at m1 (2#64) = some (m1, r4) ∧ Mark.at m1 (3#64) = some (m1, r5) ∧ ((((r2 = 0#32) ∧ (r3 = 0#32)) ∧ (r4 = 0#32)) ∧ (r5 = 0#32))) ∧ True)) ∧ True) := by
  intros; simp_all [Mark.Inv, Mark.raw, Mark.new_s, Mark.new_b, Mark.«at», Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem past_the_end_is_zero_loop1 : ∀ (i : BitVec 64), ((∀ (m1 : Mark), Mark.Inv m1 → ((∃ r2, Mark.at m1 (i) = some (m1, r2) ∧ ((i < 12#64) ∨ (r2 = 0#32))) ∧ True)) ∧ True) := by
  intros; simp_all [Mark.Inv, Mark.raw, Mark.new_s, Mark.new_b, Mark.«at», Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem each_is_a_byte_loop1 : ∀ (i : BitVec 64), ((∀ (m1 : Mark), Mark.Inv m1 → ((∃ r2, Mark.at m1 (i) = some (m1, r2) ∧ (r2 ≤ 255#32)) ∧ True)) ∧ True) := by
  intros; (try simp (disch := omega) [Mark.Inv, Mark.raw, Mark.new_s, Mark.new_b, Mark.«at», Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn, Prooc.Bytes.read_of_lt] at *) <;> (try split) <;> (try split at *) <;> (try simp (disch := omega) [Mark.Inv, Mark.raw, Mark.new_s, Mark.new_b, Mark.«at», Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn, Prooc.Bytes.read_of_lt] at *) <;> (try split) <;> (try split at *) <;> (try simp (disch := omega) [Mark.Inv, Mark.raw, Mark.new_s, Mark.new_b, Mark.«at», Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn, Prooc.Bytes.read_of_lt] at *) <;> (try split) <;> (try split at *) <;> (try simp_all [Mark.Inv, Mark.raw, Mark.new_s, Mark.new_b, Mark.«at», Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn]) <;> grind [Prooc.Bytes.size_toNat]

theorem a_byte_is_its_last_byte_loop1 : ∀ (b : BitVec 32), 0#32 ≤ b → b ≤ 255#32 → (∃ m1, Mark.new_b (b) = some m1 ∧ ((∃ r2, Mark.at m1 (11#64) = some (m1, r2) ∧ (r2 = b)) ∧ True)) := by
  intros; simp_all [Mark.Inv, Mark.raw, Mark.new_s, Mark.new_b, Mark.«at», Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem a_number_is_its_last_byte_loop1 : ∀ (b : BitVec 32), (∃ m1, Mark.new_b (b) = some m1 ∧ ((∃ r2, Mark.at m1 (11#64) = some (m1, r2) ∧ (r2 = (b &&& 255#32))) ∧ True)) := by
  intros; simp_all [Mark.Inv, Mark.raw, Mark.new_s, Mark.new_b, Mark.«at», Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

/-- Everything owed. -/
theorem owed : MarkClaims.Owed :=
  { a_mark_begins_with_four_zeros, past_the_end_is_zero_loop1, each_is_a_byte_loop1, a_byte_is_its_last_byte_loop1, a_number_is_its_last_byte_loop1 }

end Proof
end MarkClaims
