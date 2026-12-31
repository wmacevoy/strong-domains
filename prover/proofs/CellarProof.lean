import CellarOwed

/-! The proofs about Cellar: a DRAFT by draft.py. Nothing here is trusted, and nothing here says
what is owed: that is `Cellar.Owed`, generated from the class. Each statement was tried by the
automatic proofs; a statement they did not close is `sorry`, marked LEFT, which the audit refuses. -/

set_option maxHeartbeats 400000

namespace Cellar
namespace Proof

section
variable {Keg_S : Type} [Keg.ABI Keg_S] [laws_Keg : Keg.Laws Keg_S]
variable {Water_S : Type} [Water.ABI Water_S] [laws_Water : Water.Laws Water_S]
include laws_Keg laws_Water

theorem new_safe : (Cellar.new (Keg_S := Keg_S) (Water_S := Water_S)).isSome := by
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp (Keg.Laws.new_safe (S := Keg_S))
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (Water.Laws.new_safe (S := Water_S))
  simp [Cellar.new, hk, hw]

theorem new_inv : ∀ (me : (Cellar Keg_S Water_S)), Cellar.new (Keg_S := Keg_S) (Water_S := Water_S) = some me → Cellar.Inv (Keg_S := Keg_S) (Water_S := Water_S) me := by
  intro me h
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp (Keg.Laws.new_safe (S := Keg_S))
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (Water.Laws.new_safe (S := Water_S))
  simp [Cellar.new, Cellar.raw, hk, hw] at h
  subst h
  exact ⟨laws_Keg.new_inv _ hk, laws_Water.new_inv _ hw, trivial⟩

theorem beer_safe : ∀ (me : (Cellar Keg_S Water_S)), Cellar.Inv (Keg_S := Keg_S) (Water_S := Water_S) me → (Cellar.beer (Keg_S := Keg_S) (Water_S := Water_S) me).isSome := by
  intro me h
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (laws_Keg.level_safe _ h.1)
  simp [Cellar.beer, hv]

theorem beer_same : ∀ (me : (Cellar Keg_S Water_S)) (me' : (Cellar Keg_S Water_S)) (r : BitVec 32), Cellar.beer (Keg_S := Keg_S) (Water_S := Water_S) me = some (me', r) → me' = me := by
  intro me me' r h
  cases hv : Keg.ABI.level (S := Keg_S) me.keg with
  | none => simp [Cellar.beer, hv] at h
  | some v => simp [Cellar.beer, hv] at h; exact h.1.symm

theorem wet_safe : ∀ (me : (Cellar Keg_S Water_S)), Cellar.Inv (Keg_S := Keg_S) (Water_S := Water_S) me → (Cellar.wet (Keg_S := Keg_S) (Water_S := Water_S) me).isSome := by
  intro me h
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (laws_Water.level_safe _ h.2.1)
  simp [Cellar.wet, hv]

theorem wet_same : ∀ (me : (Cellar Keg_S Water_S)) (me' : (Cellar Keg_S Water_S)) (r : BitVec 32), Cellar.wet (Keg_S := Keg_S) (Water_S := Water_S) me = some (me', r) → me' = me := by
  intro me me' r h
  cases hv : Water.ABI.level (S := Water_S) me.water with
  | none => simp [Cellar.wet, hv] at h
  | some v => simp [Cellar.wet, hv] at h; exact h.1.symm

theorem restock_safe : ∀ (me : (Cellar Keg_S Water_S)), Cellar.Inv (Keg_S := Keg_S) (Water_S := Water_S) me → (Cellar.restock (Keg_S := Keg_S) (Water_S := Water_S) me).isSome := by
  intro me h
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp (laws_Keg.fill_safe _ h.1)
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (laws_Water.fill_safe _ h.2.1)
  simp [Cellar.restock, hk, hw]

theorem restock_inv : ∀ (me : (Cellar Keg_S Water_S)) (me' : (Cellar Keg_S Water_S)) (r : Unit), Cellar.Inv (Keg_S := Keg_S) (Water_S := Water_S) me → Cellar.restock (Keg_S := Keg_S) (Water_S := Water_S) me = some (me', r) → Cellar.Inv (Keg_S := Keg_S) (Water_S := Water_S) me' := by
  intro me me' r h hr
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp (laws_Keg.fill_safe _ h.1)
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (laws_Water.fill_safe _ h.2.1)
  simp [Cellar.restock, hk, hw] at hr
  subst hr
  exact ⟨laws_Keg.fill_inv _ k.1 k.2 h.1 hk, laws_Water.fill_inv _ w.1 w.2 h.2.1 hw, trivial⟩

end

/-- Everything owed, of every implementation of what it uses that keeps its laws. -/
theorem owed : Cellar.Owed :=
  fun Keg_S _ _ Water_S _ _ => { new_safe := new_safe (Keg_S := Keg_S) (Water_S := Water_S), new_inv := new_inv (Keg_S := Keg_S) (Water_S := Water_S), beer_safe := beer_safe (Keg_S := Keg_S) (Water_S := Water_S), beer_same := beer_same (Keg_S := Keg_S) (Water_S := Water_S), wet_safe := wet_safe (Keg_S := Keg_S) (Water_S := Water_S), wet_same := wet_same (Keg_S := Keg_S) (Water_S := Water_S), restock_safe := restock_safe (Keg_S := Keg_S) (Water_S := Water_S), restock_inv := restock_inv (Keg_S := Keg_S) (Water_S := Water_S) }

end Proof
end Cellar
