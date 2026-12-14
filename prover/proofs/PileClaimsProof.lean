import PileClaimsOwed
import PileProof

/-! The proofs about PileClaims: a DRAFT by draft.py. Nothing here is trusted, and nothing here says
what is owed: that is `PileClaims.Owed`, generated from the class. Each statement was tried by the
automatic proofs; a statement they did not close is `sorry`, marked LEFT, which the audit refuses. -/

set_option maxHeartbeats 400000

namespace PileClaims
namespace Proof

theorem one_number_is_the_least_loop1 : ∀ (x : BitVec 32), (∃ p1, Pile.new = some p1 ∧ (∃ p2, Pile.add p1 (x) = some (p2, ()) ∧ ((∃ r3, Pile.least p2 = some (p2, Prooc.Outcome.gave r3) ∧ (r3 = x)) ∧ True))) := by
  intros; simp_all [Pile.Inv, Pile.raw, Pile.new, Pile.add, Pile.least, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem two_numbers_the_least_is_the_smaller_loop2 : ∀ (a : BitVec 32) (b : BitVec 32), (∃ p1, Pile.new = some p1 ∧ (∃ p2, Pile.add p1 (a) = some (p2, ()) ∧ (∃ p3, Pile.add p2 (b) = some (p3, ()) ∧ ((∃ r4, Pile.least p3 = some (p3, Prooc.Outcome.gave r4) ∧ (r4 = (if (a < b) then a else b))) ∧ True)))) := by
  intros; simp_all [Pile.Inv, Pile.raw, Pile.new, Pile.add, Pile.least, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

/-- Everything owed. -/
theorem owed : PileClaims.Owed :=
  { one_number_is_the_least_loop1, two_numbers_the_least_is_the_smaller_loop2 }

end Proof
end PileClaims
