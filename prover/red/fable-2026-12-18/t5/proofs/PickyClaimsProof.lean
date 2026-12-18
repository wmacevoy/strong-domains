import PickyClaimsOwed
import PickyProof

/-! The proofs about PickyClaims: a DRAFT by draft.py. Nothing here is trusted, and nothing here says
what is owed: that is `PickyClaims.Owed`, generated from the class. Each statement was tried by the
automatic proofs; a statement they did not close is `sorry`, marked LEFT, which the audit refuses. -/

set_option maxHeartbeats 400000

namespace PickyClaims
namespace Proof

theorem a_pick_is_what_it_was_given : (∃ p'1, Picky.new = some p'1 ∧ ((Picky.Inv p'1) ∧ (∀ p'5 : Picky, Picky.Inv p'5 → True))) := by
  intros; simp_all [Picky.Inv, Picky.raw, Picky.new, Picky.zero, Picky.pick, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem a_pick_is_what_it_was_given_loop1 : ∀ (x : BitVec 32) (p'2 : Picky), Picky.Inv p'2 → ((∃ r'4, Picky.zero p'2 = some (p'2, r'4) ∧ (¬ ((r'4 ≠ 0#32) ∨ (∃ r'3, Picky.pick p'2 (x) = some (p'2, Prooc.Outcome.gave r'3) ∧ (r'3 ≠ x))))) ∧ (Picky.Inv p'2)) := by
  intros; simp_all [Picky.Inv, Picky.raw, Picky.new, Picky.zero, Picky.pick, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

/-- Everything owed. -/
theorem owed : PickyClaims.Owed :=
  { a_pick_is_what_it_was_given, a_pick_is_what_it_was_given_loop1 }

end Proof
end PickyClaims
