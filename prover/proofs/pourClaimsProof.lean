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
  intro n want
  obtain ⟨f1, hf1⟩ := Option.isSome_iff_exists.mp (Jar.Laws.new_safe (S := Jar_S))
  obtain ⟨s2, hs2⟩ := Option.isSome_iff_exists.mp (Jar.Laws.new_safe (S := Jar_S))
  have hI1 := Jar.Laws.new_inv (S := Jar_S) f1 hf1
  have hI2 := Jar.Laws.new_inv (S := Jar_S) s2 hs2
  obtain ⟨⟨f3, ⟨⟩⟩, hadd⟩ := Option.isSome_iff_exists.mp (Jar.Laws.add_safe (S := Jar_S) f1 n hI1)
  have hI3 := Jar.Laws.add_inv (S := Jar_S) f1 n f3 () hI1 hadd
  obtain ⟨⟨f3', r5⟩, hr5'⟩ := Option.isSome_iff_exists.mp (Jar.Laws.roomFor_safe (S := Jar_S) f3 want hI3)
  have hs3 := Jar.Laws.roomFor_same (S := Jar_S) f3 want f3' r5 hr5'
  rw [hs3] at hr5'
  obtain ⟨⟨r2, -, -, h1, -, -, hb1, -⟩, -⟩ :=
    (Jar.Laws.room_for_is_at_most_what_is_asked_and_what_is_left_loop1 (S := Jar_S) want).1 f3 hI3
  rw [hr5'] at h1
  have e5 : r5 = r2 := (Prod.mk.inj (Option.some.inj h1)).2
  have hle1 : r5 ≤ want := by rw [e5]; exact hb1
  obtain ⟨⟨s2', rb⟩, hrB'⟩ := Option.isSome_iff_exists.mp (Jar.Laws.roomFor_safe (S := Jar_S) s2 (want - r5) hI2)
  have hs4 := Jar.Laws.roomFor_same (S := Jar_S) s2 (want - r5) s2' rb hrB'
  rw [hs4] at hrB'
  obtain ⟨⟨r2', -, -, h1', -, -, hb2, -⟩, -⟩ :=
    (Jar.Laws.room_for_is_at_most_what_is_asked_and_what_is_left_loop1 (S := Jar_S) (want - r5)).1 s2 hI2
  rw [hrB'] at h1'
  have eb : rb = r2' := (Prod.mk.inj (Option.some.inj h1')).2
  rw [← eb] at hb2
  have hcall : (pour.call (Jar_S := Jar_S)) (pour.raw (Jar_S := Jar_S)) f3 s2 want
      = some ((pour.raw (Jar_S := Jar_S)), r5 + rb) := by
    simp [pour.call, hr5', hrB']
  have hge : r5 ≤ r5 + rb := by bv_omega
  have hle : r5 + rb ≤ want := by bv_omega
  exact ⟨f1, hf1, s2, hs2, f3, hadd, ⟨r5 + rb, r5, hcall, hr5', hge⟩, ⟨r5 + rb, hcall, hle⟩, trivial⟩

end

/-- Everything owed, of every implementation of what it uses that keeps its laws. -/
theorem owed : pourClaims.Owed :=
  fun Jar_S _ _ => { two_jars_take_what_each_has_room_for_loop2 := two_jars_take_what_each_has_room_for_loop2 (Jar_S := Jar_S) }

end Proof
end pourClaims
