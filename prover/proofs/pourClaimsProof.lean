import pourClaimsOwed
import pourProof

/-! The proofs about pourClaims: a DRAFT by draft.py. Nothing here is trusted, and nothing here says
what is owed: that is `pourClaims.Owed`, generated from the class. Each statement was tried by the
automatic proofs; a statement they did not close is `sorry`, marked LEFT, which the audit refuses. -/

set_option maxHeartbeats 400000

namespace pourClaims
namespace Proof

section
variable {Jar_S : Type} [Jar.ABI Jar_S] [laws_Jar : Jar.Laws Jar_S]
include laws_Jar

theorem two_jars_take_what_each_has_room_for_loop2 : ∀ (n : BitVec 32) (want : BitVec 32), (∃ first1, (Jar.ABI.new (S := Jar_S)) = some first1 ∧ (∃ second2, (Jar.ABI.new (S := Jar_S)) = some second2 ∧ (∃ first3, (Jar.ABI.add (S := Jar_S)) first1 (n) = some (first3, ()) ∧ ((∃ r4 r5, (pour.call (Jar_S := Jar_S)) (pour.raw (Jar_S := Jar_S)) (first3) (second2) (want) = some ((pour.raw (Jar_S := Jar_S)), r4) ∧ (Jar.ABI.roomFor (S := Jar_S)) first3 (want) = some (first3, r5) ∧ (r4 ≥ r5)) ∧ ((∃ r6, (pour.call (Jar_S := Jar_S)) (pour.raw (Jar_S := Jar_S)) (first3) (second2) (want) = some ((pour.raw (Jar_S := Jar_S)), r6) ∧ (r6 ≤ want)) ∧ True))))) := by
  sorry  -- LEFT: the automatic proof did not close it (draft.py); a person or an agent proves it

end

/-- Everything owed, of every implementation of what it uses that keeps its laws. -/
theorem owed : pourClaims.Owed :=
  fun Jar_S _ _ => { two_jars_take_what_each_has_room_for_loop2 := two_jars_take_what_each_has_room_for_loop2 (Jar_S := Jar_S) }

end Proof
end pourClaims
