import decimal_digitsClaimsOwed
import decimal_digitsProof

/-! The proofs about decimal_digitsClaims: a DRAFT by draft.py. Nothing here is trusted, and nothing here says
what is owed: that is `decimal_digitsClaims.Owed`, generated from the class. Each statement was tried by the
automatic proofs; a statement they did not close is `sorry`, marked LEFT, which the audit refuses. -/

set_option maxHeartbeats 400000

namespace decimal_digitsClaims
namespace Proof

theorem one_to_ten_digits_loop1 : ∀ (n : BitVec 32), ((∃ r1 r2, decimal_digits.call decimal_digits.raw (n) = some (decimal_digits.raw, r1) ∧ decimal_digits.call decimal_digits.raw (n) = some (decimal_digits.raw, r2) ∧ ((r1 ≥ 1#64) ∧ (r2 ≤ 10#64))) ∧ True) := by
  intro n
  have key : ∃ r : BitVec 64, decimal_digits.call decimal_digits.raw n = some (decimal_digits.raw, r) ∧ 1#64 ≤ r ∧ r ≤ 10#64 := by
    unfold decimal_digits.call
    dsimp only
    repeat' split
    all_goals exact ⟨_, rfl, by first | decide | bv_omega, by first | decide | bv_omega⟩
  obtain ⟨r, h, h1, h2⟩ := key
  exact ⟨⟨r, r, h, h, h1, h2⟩, trivial⟩

theorem below_ten_is_one_digit_loop1 : ∀ (n : BitVec 32), 0#32 ≤ n → n ≤ 9#32 → ((∃ r1, decimal_digits.call decimal_digits.raw (n) = some (decimal_digits.raw, r1) ∧ (r1 = 1#64)) ∧ True) := by
  intros; simp_all [decimal_digits.Inv, decimal_digits.raw, decimal_digits.new, decimal_digits.call, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

/-- Everything owed. -/
theorem owed : decimal_digitsClaims.Owed :=
  { one_to_ten_digits_loop1, below_ten_is_one_digit_loop1 }

end Proof
end decimal_digitsClaims
