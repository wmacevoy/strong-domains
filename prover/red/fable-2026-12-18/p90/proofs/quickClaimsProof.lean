import quickClaimsOwed
import quickProof

/-! The proofs about quickClaims: a DRAFT by draft.py. Nothing here is trusted, and nothing here says
what is owed: that is `quickClaims.Owed`, generated from the class. Each statement was tried by the
automatic proofs; a statement they did not close is `sorry`, marked LEFT, which the audit refuses. -/

set_option maxHeartbeats 400000

namespace quickClaims
namespace Proof

theorem at_1000_a_byte_is_itself_loop2 : ∀ (b : Prooc.Bytes) (i : BitVec 64), (((¬ ((i ≠ 1000#64) ∨ (∃ v'1 v'2, Prooc.Bytes.read b (i).toNat = some v'1 ∧ Prooc.Bytes.read b (i).toNat = some v'2 ∧ (v'1 ≠ v'2)))) ∨ (i ≠ 1000#64)) ∧ True) := by
  intros; simp_all [quick.Inv, quick.raw, quick.new, quick.call.block1, quick.call.round1, quick.call.loop1, quick.call.step, quick.call, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

/-- Everything owed. -/
theorem owed : quickClaims.Owed :=
  { at_1000_a_byte_is_itself_loop2 }

end Proof
end quickClaims
