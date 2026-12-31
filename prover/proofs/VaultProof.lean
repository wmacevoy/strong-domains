import VaultOwed
import CellarProof

/-! The proofs about Vault: a DRAFT by draft.py. Nothing here is trusted, and nothing here says
what is owed: that is `Vault.Owed`, generated from the class. Each statement was tried by the
automatic proofs; a statement they did not close is `sorry`, marked LEFT, which the audit refuses. -/

set_option maxHeartbeats 400000

namespace Vault
namespace Proof

section
variable {Water_S : Type} [Water.ABI Water_S] [laws_Water : Water.Laws Water_S]
variable {Keg_S : Type} [Keg.ABI Keg_S] [laws_Keg : Keg.Laws Keg_S]
include laws_Water laws_Keg

theorem new_safe : (Vault.new (Water_S := Water_S) (Keg_S := Keg_S)).isSome := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (Cellar.Proof.new_safe (Keg_S := Keg_S) (Water_S := Water_S))
  simp [Vault.new, hc]

theorem new_inv : ∀ (me : (Vault Water_S Keg_S)), Vault.new (Water_S := Water_S) (Keg_S := Keg_S) = some me → Vault.Inv (Water_S := Water_S) (Keg_S := Keg_S) me := by
  intro me h
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (Cellar.Proof.new_safe (Keg_S := Keg_S) (Water_S := Water_S))
  simp [Vault.new, Vault.raw, hc] at h
  subst h
  exact ⟨Cellar.Proof.new_inv c hc, trivial⟩

theorem beer_safe : ∀ (me : (Vault Water_S Keg_S)), Vault.Inv (Water_S := Water_S) (Keg_S := Keg_S) me → (Vault.beer (Water_S := Water_S) (Keg_S := Keg_S) me).isSome := by
  intro me h
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (Cellar.Proof.beer_safe _ h.1)
  simp [Vault.beer, hv]

theorem beer_same : ∀ (me : (Vault Water_S Keg_S)) (me' : (Vault Water_S Keg_S)) (r : BitVec 32), Vault.beer (Water_S := Water_S) (Keg_S := Keg_S) me = some (me', r) → me' = me := by
  intro me me' r h
  cases hv : Cellar.beer (Keg_S := Keg_S) (Water_S := Water_S) me.cellar with
  | none => simp [Vault.beer, hv] at h
  | some v => simp [Vault.beer, hv] at h; exact h.1.symm

theorem restock_safe : ∀ (me : (Vault Water_S Keg_S)), Vault.Inv (Water_S := Water_S) (Keg_S := Keg_S) me → (Vault.restock (Water_S := Water_S) (Keg_S := Keg_S) me).isSome := by
  intro me h
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (Cellar.Proof.restock_safe _ h.1)
  simp [Vault.restock, hv]

theorem restock_inv : ∀ (me : (Vault Water_S Keg_S)) (me' : (Vault Water_S Keg_S)) (r : Unit), Vault.Inv (Water_S := Water_S) (Keg_S := Keg_S) me → Vault.restock (Water_S := Water_S) (Keg_S := Keg_S) me = some (me', r) → Vault.Inv (Water_S := Water_S) (Keg_S := Keg_S) me' := by
  intro me me' r h hr
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (Cellar.Proof.restock_safe _ h.1)
  simp [Vault.restock, hv] at hr
  subst hr
  exact ⟨Cellar.Proof.restock_inv _ v.1 v.2 h.1 hv, trivial⟩

end

/-- Everything owed, of every implementation of what it uses that keeps its laws. -/
theorem owed : Vault.Owed :=
  fun Water_S _ _ Keg_S _ _ => { new_safe := new_safe (Water_S := Water_S) (Keg_S := Keg_S), new_inv := new_inv (Water_S := Water_S) (Keg_S := Keg_S), beer_safe := beer_safe (Water_S := Water_S) (Keg_S := Keg_S), beer_same := beer_same (Water_S := Water_S) (Keg_S := Keg_S), restock_safe := restock_safe (Water_S := Water_S) (Keg_S := Keg_S), restock_inv := restock_inv (Water_S := Water_S) (Keg_S := Keg_S) }

end Proof
end Vault
