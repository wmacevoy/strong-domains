import WideClaimsOwed
import WideProof

/-! The proofs about WideClaims: a DRAFT by draft.py. Nothing here is trusted, and nothing here says
what is owed: that is `WideClaims.Owed`, generated from the class. Each statement was tried by the
automatic proofs; a statement they did not close is `sorry`, marked LEFT, which the audit refuses. -/

set_option maxHeartbeats 400000

namespace WideClaims
namespace Proof

theorem what_is_kept_is_whole_loop1 : ∀ (v : BitVec 64), (∃ w'1, Wide.new = some w'1 ∧ (∃ w'2, Wide.keep w'1 (v) = some (w'2, ()) ∧ ((∃ r'3 r'4, Wide.get w'2 = some (w'2, r'3) ∧ Wide.get w'2 = some (w'2, r'4) ∧ ((r'3 = 0#64) ∨ (r'4 = v))) ∧ True))) := by
  intros; simp_all [Wide.Inv, Wide.raw, Wide.new, Wide.keep, Wide.get, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

/-- Everything owed. -/
theorem owed : WideClaims.Owed :=
  { what_is_kept_is_whole_loop1 }

end Proof
end WideClaims
