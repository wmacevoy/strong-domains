import step3ClaimsOwed
import step3Proof
import FiveProof
import clearProof

/-! The proofs about step3Claims: a DRAFT by draft.py. Nothing here is trusted, and nothing here says
what is owed: that is `step3Claims.Owed`, generated from the class. Each statement was tried by the
automatic proofs; a statement they did not close is `sorry`, marked LEFT, which the audit refuses. -/

set_option maxHeartbeats 400000

namespace step3Claims
namespace Proof

theorem stepped_under_every_five_is_zero_loop1 : ∀ (b : Prooc.Bytes), Prooc.Bytes.size b = 1#64 → (∃ b'1, clear.call clear.raw (b) = some (clear.raw, ((), b'1)) ∧ ((∀ (f'2 : Five), Five.Inv f'2 → (∃ b'3, step3.call step3.raw (b'1) = some (step3.raw, ((), b'3)) ∧ ((∃ r'4, Five.get f'2 = some (f'2, r'4) ∧ (r'4 < 5#32)) ∧ True))) ∧ (((¬ (0#64 < (Prooc.Bytes.size b'1))) ∨ (∃ v'5, Prooc.Bytes.read b'1 (0#64).toNat = some v'5 ∧ (v'5 = 0#8))) ∧ True))) := by
  intros; simp_all [step3.Inv, step3.raw, step3.new, step3.call, Five.Inv, Five.raw, Five.new, Five.get, clear.Inv, clear.raw, clear.new, clear.call, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

/-- Everything owed. -/
theorem owed : step3Claims.Owed :=
  { stepped_under_every_five_is_zero_loop1 }

end Proof
end step3Claims
