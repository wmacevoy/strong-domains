import BoundsClaimsOwed
import BoundsProof

/-! The proofs about BoundsClaims: a DRAFT by draft.py. Nothing here is trusted, and nothing here says
what is owed: that is `BoundsClaims.Owed`, generated from the class. Each statement was tried by the
automatic proofs; a statement they did not close is `sorry`, marked LEFT, which the audit refuses. -/

set_option maxHeartbeats 400000

namespace BoundsClaims
namespace Proof

theorem given_x_it_spans_x_loop1 : ∀ (x : BitVec 32), ((∀ (b1 : Bounds), Bounds.Inv b1 → (∃ b2, Bounds.add b1 (x) = some (b2, ()) ∧ ((∃ r3 r4, Bounds.least b2 = some (b2, r3) ∧ Bounds.greatest b2 = some (b2, r4) ∧ ((r3 ≤ x) ∧ (x ≤ r4))) ∧ True))) ∧ True) := by
  intro x
  refine ⟨fun b1 hb1 => ?_, trivial⟩
  obtain ⟨g, lo, hi⟩ := b1
  simp only [Bounds.Inv, ne_eq] at hb1
  simp [Bounds.add, Bounds.least, Bounds.greatest, Bounds.least_pre, Bounds.greatest_pre]
  repeat' split
  all_goals (try simp_all)
  all_goals bv_omega

theorem two_numbers_are_ordered_loop2 : ∀ (a : BitVec 32) (b : BitVec 32), (∃ s1, Bounds.new = some s1 ∧ (∃ s2, Bounds.add s1 (a) = some (s2, ()) ∧ (∃ s3, Bounds.add s2 (b) = some (s3, ()) ∧ ((∃ r4 r5 r6 r7, Bounds.least s3 = some (s3, r4) ∧ Bounds.least s3 = some (s3, r5) ∧ Bounds.least s3 = some (s3, r6) ∧ Bounds.least s3 = some (s3, r7) ∧ (((r4 ≤ a) ∧ (r5 ≤ b)) ∧ ((r6 = a) ∨ (r7 = b)))) ∧ ((∃ r8 r9 r10 r11, Bounds.greatest s3 = some (s3, r8) ∧ Bounds.greatest s3 = some (s3, r9) ∧ Bounds.greatest s3 = some (s3, r10) ∧ Bounds.greatest s3 = some (s3, r11) ∧ (((r8 ≥ a) ∧ (r9 ≥ b)) ∧ ((r10 = a) ∨ (r11 = b)))) ∧ True))))) := by
  intros; (try simp (disch := omega) [Bounds.Inv, Bounds.raw, Bounds.new, Bounds.add, Bounds.least_pre, Bounds.least, Bounds.greatest_pre, Bounds.greatest, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn, Prooc.Bytes.read_of_lt] at *) <;> (try split) <;> (try split at *) <;> (try simp (disch := omega) [Bounds.Inv, Bounds.raw, Bounds.new, Bounds.add, Bounds.least_pre, Bounds.least, Bounds.greatest_pre, Bounds.greatest, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn, Prooc.Bytes.read_of_lt] at *) <;> (try split) <;> (try split at *) <;> (try simp (disch := omega) [Bounds.Inv, Bounds.raw, Bounds.new, Bounds.add, Bounds.least_pre, Bounds.least, Bounds.greatest_pre, Bounds.greatest, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn, Prooc.Bytes.read_of_lt] at *) <;> (try split) <;> (try split at *) <;> (try simp_all [Bounds.Inv, Bounds.raw, Bounds.new, Bounds.add, Bounds.least_pre, Bounds.least, Bounds.greatest_pre, Bounds.greatest, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn]) <;> grind [Prooc.Bytes.size_toNat]

/-- Everything owed. -/
theorem owed : BoundsClaims.Owed :=
  { given_x_it_spans_x_loop1, two_numbers_are_ordered_loop2 }

end Proof
end BoundsClaims
