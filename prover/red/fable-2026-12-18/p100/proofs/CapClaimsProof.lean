import CapClaimsOwed
import CapProof

/-! The proofs about CapClaims: a DRAFT by draft.py. Nothing here is trusted, and nothing here says
what is owed: that is `CapClaims.Owed`, generated from the class. Each statement was tried by the
automatic proofs; a statement they did not close is `sorry`, marked LEFT, which the audit refuses. -/

set_option maxHeartbeats 400000

namespace CapClaims
namespace Proof

theorem never_over_100_loop1 : ∀ (n : BitVec 32), ((∀ (c'1 : Cap), Cap.Inv c'1 → ((∃ r'2, Cap.clip c'1 (n) = some (c'1, r'2) ∧ (r'2 ≤ 100#32)) ∧ True)) ∧ True) := by
  intros; simp_all [Cap.Inv, Cap.raw, Cap.new, Cap.clip, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

/-- Everything owed. -/
theorem owed : CapClaims.Owed :=
  { never_over_100_loop1 }

end Proof
end CapClaims
