import zeroClaimsOwed
import zeroProof

/-! The proofs about zeroClaims: a DRAFT by draft.py. Nothing here is trusted, and nothing here says
what is owed: that is `zeroClaims.Owed`, generated from the class. Each statement was tried by the
automatic proofs; a statement they did not close is `sorry`, marked LEFT, which the audit refuses. -/

set_option maxHeartbeats 400000

namespace zeroClaims
namespace Proof

theorem the_byte_at_100_is_itself_loop2 : ∀ (b : Prooc.Bytes) (i : BitVec 64), ((¬ ((i = 100#64) ∧ (∃ v'1 v'2, Prooc.Bytes.read b (i).toNat = some v'1 ∧ Prooc.Bytes.read b (i).toNat = some v'2 ∧ (v'1 ≠ v'2)))) ∧ True) := by
  intros; simp_all [zero.Inv, zero.raw, zero.new, zero.call, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

/-- Everything owed. -/
theorem owed : zeroClaims.Owed :=
  { the_byte_at_100_is_itself_loop2 }

end Proof
end zeroClaims
