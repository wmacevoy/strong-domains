import BoxClaimsOwed
import BoxProof

/-! The proofs about BoxClaims: a DRAFT by draft.py. Nothing here is trusted, and nothing here says
what is owed: that is `BoxClaims.Owed`, generated from the class. Each statement was tried by the
automatic proofs; a statement they did not close is `sorry`, marked LEFT, which the audit refuses. -/

set_option maxHeartbeats 400000

namespace BoxClaims
namespace Proof

section
variable {Cap_S : Type} [Cap.ABI Cap_S] [laws_Cap : Cap.Laws Cap_S]
include laws_Cap

theorem never_over_100_loop1 : ∀ (n : BitVec 32), (∃ b'1, (Box.new (Cap_S := Cap_S)) = some b'1 ∧ (∃ b'2, (Box.put (Cap_S := Cap_S)) b'1 (n) = some (b'2, ()) ∧ ((∃ r'3, (Box.get (Cap_S := Cap_S)) b'2 = some (b'2, r'3) ∧ (r'3 ≤ 100#32)) ∧ True))) := by
  intro n
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (Box.Proof.new_safe (Cap_S := Cap_S))
  have hi := Box.Proof.new_inv (Cap_S := Cap_S) b hb
  obtain ⟨⟨b2, u⟩, hp⟩ := Option.isSome_iff_exists.mp (Box.Proof.put_safe (Cap_S := Cap_S) b n hi)
  have hi2 := Box.Proof.put_inv (Cap_S := Cap_S) b n b2 u hi hp
  exact ⟨b, hb, b2, hp, ⟨b2.v, by simp [Box.get], hi2.2⟩, trivial⟩

end

/-- Everything owed, of every implementation of what it uses that keeps its laws. -/
theorem owed : BoxClaims.Owed :=
  fun Cap_S _ _ => { never_over_100_loop1 := never_over_100_loop1 (Cap_S := Cap_S) }

end Proof
end BoxClaims
