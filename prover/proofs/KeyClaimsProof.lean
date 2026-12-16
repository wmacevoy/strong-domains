import KeyClaimsOwed
import KeyProof

/-! The proofs about KeyClaims: a DRAFT by draft.py. Nothing here is trusted, and nothing here says
what is owed: that is `KeyClaims.Owed`, generated from the class. Each statement was tried by the
automatic proofs; a statement they did not close is `sorry`, marked LEFT, which the audit refuses. -/

set_option maxHeartbeats 400000

namespace KeyClaims
namespace Proof

theorem its_end_leaves_nothing_of_it_loop2 : ∀ (a : BitVec 64) (b : BitVec 64), (∃ k1, Key.new (a) (b) = some k1 ∧ ((∀ other2 : Key, Key.Inv other2 → Key.destructor k1 = Key.destructor other2) ∧ (∃ k3, Key.turn k1 = some (k3, ()) ∧ ((∀ other4 : Key, Key.Inv other4 → Key.destructor k3 = Key.destructor other4) ∧ True)))) := by
  intros; simp_all [Key.Inv, Key.raw, Key.new, Key.mix, Key.turn, Key.wipe, Key.destructor, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

/-- Everything owed. -/
theorem owed : KeyClaims.Owed :=
  { its_end_leaves_nothing_of_it_loop2 }

end Proof
end KeyClaims
