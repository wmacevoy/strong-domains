import TankOwed

/-! The proofs about Tank: a DRAFT by draft.py. Nothing here is trusted, and nothing here says
what is owed: that is `Tank.Owed`, generated from the class. Each statement was tried by the
automatic proofs; a statement they did not close is `sorry`, marked LEFT, which the audit refuses. -/

set_option maxHeartbeats 400000

namespace Tank
namespace Proof

section
variable {bounded_of_S : Type → Type} [bounded_of.ABI bounded_of_S] [laws_bounded_of : bounded_of.Laws bounded_of_S]
include laws_bounded_of

/-- Tank's instance, 0 to 100, of the range claimed of every instance. -/
theorem number_within : ∀ (to : (bounded_of_S (BitVec 32))), (bounded_of.ABI.Inv (S := bounded_of_S)) 0#32 100#32 to → ∃ r2, (bounded_of.ABI.number (S := bounded_of_S)) 0#32 100#32 to = some (to, r2) ∧ r2 ≤ 100#32 := by
  intro to hto
  obtain ⟨⟨r2, r3, h2, h3, -, hle⟩, -⟩ := (laws_bounded_of.every_number_is_within_its_bounds 0#32 100#32).1 to hto
  rw [h2] at h3
  simp only [Option.some.injEq, Prod.mk.injEq, true_and] at h3
  subst h3
  exact ⟨r2, h2, hle⟩

theorem new_safe : (Tank.new (bounded_of_S := bounded_of_S)).isSome := by
  intros; simp_all [Tank.Inv, Tank.raw, Tank.new, Tank.fill, Tank.fill_number, Tank.«at», Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem new_inv : ∀ (me : Tank), Tank.new (bounded_of_S := bounded_of_S) = some me → Tank.Inv (bounded_of_S := bounded_of_S) me := by
  intros; simp_all [Tank.Inv, Tank.raw, Tank.new, Tank.fill, Tank.fill_number, Tank.«at», Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem fill_safe : ∀ (me : Tank) (to : (bounded_of_S (BitVec 32))), Tank.Inv (bounded_of_S := bounded_of_S) me → (bounded_of.ABI.Inv (S := bounded_of_S)) 0#32 100#32 to → (Tank.fill (bounded_of_S := bounded_of_S) me to).isSome := by
  intro me to hme hto
  obtain ⟨marks, level⟩ := me
  have hs := laws_bounded_of.number_safe 0#32 100#32 to hto
  obtain ⟨⟨to', r⟩, hnum⟩ := Option.isSome_iff_exists.mp hs
  obtain ⟨r2, h2, hle⟩ := number_within (bounded_of_S := bounded_of_S) to hto
  rw [h2] at hnum
  simp only [Option.some.injEq, Prod.mk.injEq] at hnum
  obtain ⟨-, hr⟩ := hnum
  have hlt : r.toNat < 101 := by bv_omega
  simp [Tank.fill, h2, hr, Prooc.get_of_lt marks hlt, Prooc.set_of_lt _ _ hlt]

theorem fill_inv : ∀ (me : Tank) (to : (bounded_of_S (BitVec 32))) (me' : Tank) (r : Unit), Tank.Inv (bounded_of_S := bounded_of_S) me → (bounded_of.ABI.Inv (S := bounded_of_S)) 0#32 100#32 to → Tank.fill (bounded_of_S := bounded_of_S) me to = some (me', r) → Tank.Inv (bounded_of_S := bounded_of_S) me' := by
  intro me to me' r hme hto hfill
  obtain ⟨r2, hr2, hle⟩ := number_within (bounded_of_S := bounded_of_S) to hto
  simp [Tank.fill, hr2] at hfill
  simp only [Tank.Inv] at hme ⊢
  unfold Option.bind at hfill
  iterate 3 (try split at hfill)
  all_goals (try simp_all)
  all_goals (try bv_omega)
  all_goals (try grind)

theorem fill_number_safe : ∀ (me : Tank) (n : BitVec 32), Tank.Inv (bounded_of_S := bounded_of_S) me → (Tank.fill_number (bounded_of_S := bounded_of_S) me n).isSome := by
  intro me n hme
  have hlt : (n % 101#32).toNat < 101 := by
    rw [BitVec.toNat_umod]
    have h101 : (101#32).toNat = 101 := rfl
    rw [h101]
    exact Nat.mod_lt _ (by decide)
  have hb : (0#32 ≤ n % 101#32) ∧ (n % 101#32 ≤ 100#32) := by constructor <;> bv_omega
  obtain ⟨to, hn⟩ := Option.isSome_iff_exists.mp
    (laws_bounded_of.new_safe 0#32 100#32 (n % 101#32) ((laws_bounded_of.new_pre_is 0#32 100#32 (n % 101#32)).2 hb))
  have hto := laws_bounded_of.new_inv _ _ _ to hn
  obtain ⟨⟨me1, u⟩, hf⟩ := Option.isSome_iff_exists.mp (fill_safe (bounded_of_S := bounded_of_S) me to hme hto)
  simp [Tank.fill_number, hn, hf]

theorem fill_number_inv : ∀ (me : Tank) (n : BitVec 32) (me' : Tank) (r : Unit), Tank.Inv (bounded_of_S := bounded_of_S) me → Tank.fill_number (bounded_of_S := bounded_of_S) me n = some (me', r) → Tank.Inv (bounded_of_S := bounded_of_S) me' := by
  intro me n me' r hme h
  unfold Tank.fill_number at h
  cases hn : (bounded_of.ABI.new (S := bounded_of_S) 0#32 100#32 (n % 101#32)) with
  | none => simp [hn] at h
  | some to =>
    have hto := laws_bounded_of.new_inv _ _ _ to hn
    obtain ⟨r2, hr2, hle⟩ := number_within (bounded_of_S := bounded_of_S) to hto
    simp only [Tank.Inv] at hme ⊢
    simp [hn, Tank.fill, hr2] at h
    cases hg : Prooc.get me.marks r2.toNat with
    | none => simp [hg] at h
    | some g =>
      cases hs : Prooc.set me.marks r2.toNat (g + 1#32) with
      | none => simp [hg, hs] at h
      | some m =>
        simp [hg, hs] at h
        subst h
        exact hle

theorem at_safe : ∀ (me : Tank), Tank.Inv (bounded_of_S := bounded_of_S) me → (Tank.«at» (bounded_of_S := bounded_of_S) me).isSome := by
  intros; simp_all [Tank.Inv, Tank.raw, Tank.new, Tank.fill, Tank.fill_number, Tank.«at», Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem at_same : ∀ (me : Tank) (me' : Tank) (r : BitVec 32), Tank.«at» (bounded_of_S := bounded_of_S) me = some (me', r) → me' = me := by
  intros; simp_all [Tank.Inv, Tank.raw, Tank.new, Tank.fill, Tank.fill_number, Tank.«at», Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

end

/-- Everything owed, of every implementation of what it uses that keeps its laws. -/
theorem owed : Tank.Owed :=
  fun bounded_of_S _ _ => { new_safe := new_safe (bounded_of_S := bounded_of_S), new_inv := new_inv (bounded_of_S := bounded_of_S), fill_safe := fill_safe (bounded_of_S := bounded_of_S), fill_inv := fill_inv (bounded_of_S := bounded_of_S), fill_number_safe := fill_number_safe (bounded_of_S := bounded_of_S), fill_number_inv := fill_number_inv (bounded_of_S := bounded_of_S), at_safe := at_safe (bounded_of_S := bounded_of_S), at_same := at_same (bounded_of_S := bounded_of_S) }

end Proof
end Tank
