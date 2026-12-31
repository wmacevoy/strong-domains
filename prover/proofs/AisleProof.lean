import AisleOwed
import BayProof

/-! The proofs about Aisle. Nothing here is trusted, and nothing here says what is owed: that is
`Aisle.Owed`, generated from the class. An aisle has a bay, of its own domain, and the bay a keg, of
another: so an aisle's state is of a keg's state, as its bay's is. Of the bay these proofs use what
is proved of it (`Bay.Proof`); of the keg they know Kegs's laws alone (`laws_Keg`). -/

namespace Aisle
namespace Proof

section
variable {Keg_S : Type} [Keg.ABI Keg_S] [laws_Keg : Keg.Laws Keg_S]
include laws_Keg

theorem new_safe : (Aisle.new (Keg_S := Keg_S)).isSome := by
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (Bay.Proof.new_safe (Keg_S := Keg_S))
  simp [Aisle.new, hb]

theorem new_inv : ∀ (me : (Aisle Keg_S)), Aisle.new (Keg_S := Keg_S) = some me → Aisle.Inv (Keg_S := Keg_S) me := by
  intro me h
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (Bay.Proof.new_safe (Keg_S := Keg_S))
  have hbi := Bay.Proof.new_inv b hb
  simp [Aisle.new, Aisle.raw, hb] at h
  subst h
  exact ⟨hbi, trivial⟩

theorem level_safe : ∀ (me : (Aisle Keg_S)), Aisle.Inv (Keg_S := Keg_S) me → (Aisle.level (Keg_S := Keg_S) me).isSome := by
  intro me h
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (Bay.Proof.level_safe _ h.1)
  simp [Aisle.level, hv]

theorem level_same : ∀ (me : (Aisle Keg_S)) (me' : (Aisle Keg_S)) (r : BitVec 32), Aisle.level (Keg_S := Keg_S) me = some (me', r) → me' = me := by
  intro me me' r h
  cases hv : Bay.level (Keg_S := Keg_S) me.bay with
  | none => simp [Aisle.level, hv] at h
  | some v => simp [Aisle.level, hv] at h; exact h.1.symm

theorem refill_safe : ∀ (me : (Aisle Keg_S)), Aisle.Inv (Keg_S := Keg_S) me → (Aisle.refill (Keg_S := Keg_S) me).isSome := by
  intro me h
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (Bay.Proof.refill_safe _ h.1)
  simp [Aisle.refill, hv]

theorem refill_inv : ∀ (me : (Aisle Keg_S)) (me' : (Aisle Keg_S)) (r : Unit), Aisle.Inv (Keg_S := Keg_S) me → Aisle.refill (Keg_S := Keg_S) me = some (me', r) → Aisle.Inv (Keg_S := Keg_S) me' := by
  intro me me' r h hr
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (Bay.Proof.refill_safe _ h.1)
  have hvi := Bay.Proof.refill_inv _ v.1 v.2 h.1 hv
  simp [Aisle.refill, hv] at hr
  subst hr
  exact ⟨hvi, trivial⟩

end

/-- Everything owed, of every implementation of what it uses that keeps its laws. -/
theorem owed : Aisle.Owed :=
  fun Keg_S _ _ => { new_safe := new_safe (Keg_S := Keg_S), new_inv := new_inv (Keg_S := Keg_S), level_safe := level_safe (Keg_S := Keg_S), level_same := level_same (Keg_S := Keg_S), refill_safe := refill_safe (Keg_S := Keg_S), refill_inv := refill_inv (Keg_S := Keg_S) }

end Proof
end Aisle
