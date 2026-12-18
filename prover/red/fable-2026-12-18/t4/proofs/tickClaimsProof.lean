import tickClaimsOwed
import tickProof
import zeroProof

/-! The proofs about tickClaims: a DRAFT by draft.py. Nothing here is trusted, and nothing here says
what is owed: that is `tickClaims.Owed`, generated from the class. Each statement was tried by the
automatic proofs; a statement they did not close is `sorry`, marked LEFT, which the audit refuses. -/

set_option maxHeartbeats 400000

namespace tickClaims
namespace Proof

theorem a_byte_ticked_for_every_number_is_not_255_after_loop2 : ∀ (b : Prooc.Bytes) (b'1 : Prooc.Bytes) (x : BitVec 32), Prooc.Bytes.size b = 1#64 → zero.call zero.raw (b) = some (zero.raw, ((), b'1)) → (∃ b'2, tick.call tick.raw (b'1) = some (tick.raw, ((), b'2)) ∧ ((x ≤ 4294967295#32) ∧ True)) := by
  intros; (try simp (disch := omega) [tick.Inv, tick.raw, tick.new, tick.call, zero.Inv, zero.raw, zero.new, zero.call, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn, Prooc.Bytes.read_of_lt] at *) <;> (try split) <;> (try split at *) <;> (try simp (disch := omega) [tick.Inv, tick.raw, tick.new, tick.call, zero.Inv, zero.raw, zero.new, zero.call, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn, Prooc.Bytes.read_of_lt] at *) <;> (try split) <;> (try split at *) <;> (try simp (disch := omega) [tick.Inv, tick.raw, tick.new, tick.call, zero.Inv, zero.raw, zero.new, zero.call, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn, Prooc.Bytes.read_of_lt] at *) <;> (try split) <;> (try split at *) <;> (try simp_all [tick.Inv, tick.raw, tick.new, tick.call, zero.Inv, zero.raw, zero.new, zero.call, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn]) <;> grind [Prooc.Bytes.size_toNat]

theorem a_byte_ticked_for_every_number_is_not_255_after_loop1 : ∀ (b : Prooc.Bytes), Prooc.Bytes.size b = 1#64 → (∃ b'1, zero.call zero.raw (b) = some (zero.raw, ((), b'1)) ∧ (((¬ (0#64 < (Prooc.Bytes.size b'1))) ∨ (∃ v'3, Prooc.Bytes.read b'1 (0#64).toNat = some v'3 ∧ (v'3 ≠ 255#8))) ∧ True)) := by
  intros; simp_all [tick.Inv, tick.raw, tick.new, tick.call, zero.Inv, zero.raw, zero.new, zero.call, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

/-- Everything owed. -/
theorem owed : tickClaims.Owed :=
  { a_byte_ticked_for_every_number_is_not_255_after_loop2, a_byte_ticked_for_every_number_is_not_255_after_loop1 }

end Proof
end tickClaims
