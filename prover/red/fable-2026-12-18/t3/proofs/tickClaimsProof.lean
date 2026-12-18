import tickClaimsOwed
import tickProof
import zeroProof

/-! The proofs about tickClaims: a DRAFT by draft.py. Nothing here is trusted, and nothing here says
what is owed: that is `tickClaims.Owed`, generated from the class. Each statement was tried by the
automatic proofs; a statement they did not close is `sorry`, marked LEFT, which the audit refuses. -/

set_option maxHeartbeats 400000

namespace tickClaims
namespace Proof

theorem a_ticked_byte_is_never_twenty_loop2 : ∀ (b : Prooc.Bytes) (b'1 : Prooc.Bytes) (x : BitVec 32), Prooc.Bytes.size b = 1#64 → zero.call zero.raw (b) = some (zero.raw, ((), b'1)) → (∃ b'2, tick.call tick.raw (b'1) = some (tick.raw, ((), b'2)) ∧ ((x ≤ 4294967295#32) ∧ (((¬ (0#64 < (Prooc.Bytes.size b'2))) ∨ (∃ v'3, Prooc.Bytes.read b'2 (0#64).toNat = some v'3 ∧ (v'3 ≠ 20#8))) ∧ True))) := by
  intro b b1 x hsz hz
  have hb : b.bytes.size = 1 := by
    have := (Prooc.Bytes.size_eq b 1#64).mp hsz
    simpa using this
  have h1 : ¬ (Prooc.Bytes.size b < 1#64) := by
    rw [hsz]; decide
  simp [zero.call, h1, Prooc.Bytes.write, hb] at hz
  subst hz
  have h2 : ¬ (Prooc.Bytes.size { bytes := b.bytes.set 0 0#8 (by omega), small := (by have := b.small; simp; omega) } < 1#64) := by
    simp [Prooc.Bytes.size, hb]
  simp [tick.call, h2, Prooc.Bytes.write, Prooc.Bytes.read, hb, BitVec.le_def]
  have := x.isLt
  omega

theorem a_ticked_byte_is_never_twenty_loop1 : ∀ (b : Prooc.Bytes), Prooc.Bytes.size b = 1#64 → (∃ b'1, zero.call zero.raw (b) = some (zero.raw, ((), b'1)) ∧ True) := by
  intros; simp_all [tick.Inv, tick.raw, tick.new, tick.call, zero.Inv, zero.raw, zero.new, zero.call, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

/-- Everything owed. -/
theorem owed : tickClaims.Owed :=
  { a_ticked_byte_is_never_twenty_loop2, a_ticked_byte_is_never_twenty_loop1 }

end Proof
end tickClaims
