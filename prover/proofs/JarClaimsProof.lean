import JarClaimsOwed
import JarProof
import fitsProof

/-! The proofs about JarClaims: a DRAFT by draft.py. Nothing here is trusted, and nothing here says
what is owed: that is `JarClaims.Owed`, generated from the class. Each statement was tried by the
automatic proofs; a statement they did not close is `sorry`, marked LEFT, which the audit refuses. -/

set_option maxHeartbeats 400000

namespace JarClaims
namespace Proof

theorem what_fits_is_what_a_jar_takes_loop1 : ∀ (n : BitVec 32), (∃ a1, Jar.new = some a1 ∧ (∃ b2, Jar.new = some b2 ∧ ((∃ r3 r4, Jar.roomFor a1 (n) = some (a1, r3) ∧ fits.call fits.raw (n) (100#32) = some (fits.raw, r4) ∧ (r3 = r4)) ∧ (∃ a5, Jar.add a1 (n) = some (a5, ()) ∧ (∃ r6, fits.call fits.raw (n) (100#32) = some (fits.raw, r6) ∧ (∃ b7, Jar.add b2 (r6) = some (b7, ()) ∧ ((∃ r8 r9, Jar.count a5 = some (a5, r8) ∧ Jar.count b7 = some (b7, r9) ∧ (r8 = r9)) ∧ ((∃ r10 r11 r12, Jar.count a5 = some (a5, r10) ∧ fits.call fits.raw (r10) (100#32) = some (fits.raw, r11) ∧ Jar.count a5 = some (a5, r12) ∧ (r11 = r12)) ∧ True)))))))) := by
  intros; simp_all [Jar.Inv, Jar.raw, Jar.new, Jar.add, Jar.count, Jar.roomFor, fits.Inv, fits.raw, fits.new, fits.call, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem room_for_is_at_most_what_is_asked_and_what_is_left_loop1 : ∀ (n : BitVec 32), ((∀ (j1 : Jar), Jar.Inv j1 → ((∃ r2 r3 r4, Jar.roomFor j1 (n) = some (j1, r2) ∧ Jar.roomFor j1 (n) = some (j1, r3) ∧ Jar.count j1 = some (j1, r4) ∧ ((r2 ≤ n) ∧ (r3 ≤ (100#32 - r4)))) ∧ True)) ∧ True) := by
  intros; simp_all [Jar.Inv, Jar.raw, Jar.new, Jar.add, Jar.count, Jar.roomFor, fits.Inv, fits.raw, fits.new, fits.call, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

/-- Everything owed. -/
theorem owed : JarClaims.Owed :=
  { what_fits_is_what_a_jar_takes_loop1, room_for_is_at_most_what_is_asked_and_what_is_left_loop1 }

end Proof
end JarClaims
