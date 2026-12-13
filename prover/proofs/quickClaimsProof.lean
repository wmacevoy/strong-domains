import quickClaimsOwed
import quickProof

/-! The proofs about quickClaims: a DRAFT by draft.py. Nothing here is trusted, and nothing here says
what is owed: that is `quickClaims.Owed`, generated from the class. Each statement was tried by the
automatic proofs; a statement they did not close is `sorry`, marked LEFT, which the audit refuses. -/

set_option maxHeartbeats 400000

namespace quickClaims
namespace Proof

theorem what_quick_is_lent_is_in_order_after_loop3 : ∀ (b : Prooc.Bytes) (fuel1 : Nat) (b2 : Prooc.Bytes) (i : BitVec 64) (j : BitVec 64), Prooc.Bytes.size b = 2#64 → quick.call fuel1 quick.raw (b) (0#64) ((Prooc.Bytes.size b)) = some (quick.raw, ((), b2)) → (((¬ ((i < j) ∧ (j < (Prooc.Bytes.size b2)))) ∨ (∃ v3 v4, Prooc.Bytes.read b2 (i).toNat = some v3 ∧ Prooc.Bytes.read b2 (j).toNat = some v4 ∧ (v3 ≤ v4))) ∧ True) := by
  intro b fuel1 b2 i j hsz h
  refine ⟨?_, trivial⟩
  -- the two bytes of the window, b0 at 0 and b1 at 1 (the pivot is b1)
  have hn : b.bytes.size = 2 := by
    have := (Prooc.Bytes.size_eq b 2#64).mp hsz
    simpa using this
  have hb0 : b.read 0 = some (b.byte 0) := Prooc.Bytes.read_of_lt b (by omega)
  have hb1 : b.read 1 = some (b.byte 1) := Prooc.Bytes.read_of_lt b (by omega)
  -- the literal indices and bounds of the window, as numbers
  have hr0 : (0#64).toNat = 0 := by decide
  have hr1 : (2#64 - 1#64).toNat = 1 := by decide
  have hr2 : (1#64).toNat = 1 := by decide
  have c1 : ¬ ((2#64 : BitVec 64) > 2#64) := by bv_omega
  have c2 : ¬ ((0#64 : BitVec 64) ≥ 2#64) := by bv_omega
  have c3 : ¬ ((2#64 : BitVec 64) - 0#64 < 2#64) := by bv_omega
  -- a window of 2 bytes, so a swap of two of its indices is in it
  have hsome : ∀ (w : Prooc.Bytes) (x y : Nat), w.bytes.size = 2 → x < 2 → y < 2 →
      (w.swap x y).isSome := by
    intro w x y hw hx hy
    simp [Prooc.Bytes.swap, hw, hx, hy]
  -- a swap of an index with itself, or of 0 with 1, keeps the window's size and says where the bytes go
  have gs00 : ∀ (w c : Prooc.Bytes), w.bytes.size = 2 → w.swap 0 0 = some c →
      c.bytes.size = 2 ∧ c.byte 0 = w.byte 0 ∧ c.byte 1 = w.byte 1 := by
    intro w c hw hc
    unfold Prooc.Bytes.swap at hc
    split at hc
    · injection hc with hc
      subst hc
      simp [Prooc.Bytes.byte, Array.getD, hw, Array.getElem_swap]
    · simp at hc
  have gs11 : ∀ (w c : Prooc.Bytes), w.bytes.size = 2 → w.swap 1 1 = some c →
      c.bytes.size = 2 ∧ c.byte 0 = w.byte 0 ∧ c.byte 1 = w.byte 1 := by
    intro w c hw hc
    unfold Prooc.Bytes.swap at hc
    split at hc
    · injection hc with hc
      subst hc
      simp [Prooc.Bytes.byte, Array.getD, hw, Array.getElem_swap]
    · simp at hc
  have gs01 : ∀ (w c : Prooc.Bytes), w.bytes.size = 2 → w.swap 0 1 = some c →
      c.bytes.size = 2 ∧ c.byte 0 = w.byte 1 ∧ c.byte 1 = w.byte 0 := by
    intro w c hw hc
    unfold Prooc.Bytes.swap at hc
    split at hc
    · injection hc with hc
      subst hc
      simp [Prooc.Bytes.byte, Array.getD, hw, Array.getElem_swap]
    · simp at hc
  -- the order of two bytes as the signed comparison of the model makes it
  have hcmp1 : ∀ x y : BitVec 8, BitVec.slt (x.setWidth 32) (y.setWidth 32) = true → x ≤ y := by
    intro x y h
    have hx := x.isLt
    have hy := y.isLt
    rw [BitVec.le_def]
    simp only [BitVec.slt, BitVec.toInt, BitVec.toNat_setWidth, decide_eq_true_eq] at h
    split at h <;> (try split at h) <;> omega
  have hcmp2 : ∀ x y : BitVec 8, ¬ (BitVec.slt (x.setWidth 32) (y.setWidth 32) = true) → y ≤ x := by
    intro x y h
    have hx := x.isLt
    have hy := y.isLt
    rw [BitVec.le_def]
    simp only [BitVec.slt, BitVec.toInt, BitVec.toNat_setWidth, decide_eq_true_eq] at h
    split at h <;> (try split at h) <;> omega
  -- a call of a range that is empty, or of fewer than two bytes, returns the window as it was
  have hshort : ∀ (n : Nat) (w : Prooc.Bytes) (lo hi : BitVec 64), (hi ≤ lo ∨ hi - lo < 2#64) →
      quick.call (n+1) quick.raw w lo hi = some (quick.raw, ((), w)) := by
    intro n w lo hi hc
    show quick.call.step n (quick.call n) quick.raw w lo hi = _
    unfold quick.call.step
    dsimp only
    split
    · rfl
    split
    · rfl
    split
    · rfl
    · exfalso
      rcases hc with hc | hc <;> bv_omega
  have hres : b2.bytes.size = 2 ∧ b2.byte 0 ≤ b2.byte 1 := by
    rcases fuel1 with _ | _ | _ | m
    · simp [quick.call] at h
    · -- one round, then the loop has no round left
      have hcall : quick.call (0+1) quick.raw b 0#64 2#64
          = quick.call.step 0 (quick.call 0) quick.raw b 0#64 2#64 := rfl
      have hL : quick.call.loop1 0 0 quick.raw b 0#64 2#64 (b.byte 1) 0#64 0#64 = none := rfl
      rw [hsz, hcall] at h
      simp only [quick.call.step] at h
      rw [hsz, if_neg c1, if_neg c2, if_neg c3, hr1, hb1] at h
      simp only [bind, Option.bind, hL] at h
      all_goals simp at h
    · have hcall : quick.call (0+1+1) quick.raw b 0#64 2#64
          = quick.call.step (0+1) (quick.call (0+1)) quick.raw b 0#64 2#64 := rfl
      have hL1 : quick.call.loop1 1 1 quick.raw b 0#64 2#64 (b.byte 1) 0#64 0#64 = none := by
        by_cases hs : BitVec.slt ((b.byte 0).setWidth 32) ((b.byte 1).setWidth 32) = true
        · obtain ⟨w1, hw1⟩ := Option.isSome_iff_exists.mp (hsome b 0 0 hn (by omega) (by omega))
          simp [quick.call.loop1, quick.call.round1, quick.call.block1, hb0, hs, hw1, hr0]
        · simp [quick.call.loop1, quick.call.round1, hb0, hs, hr0]
      rw [hsz, hcall] at h
      simp only [quick.call.step] at h
      rw [hsz, if_neg c1, if_neg c2, if_neg c3, hr1, hb1] at h
      simp only [bind, Option.bind, hL1] at h
      all_goals simp at h
    · have hcall : quick.call (m+1+1+1) quick.raw b 0#64 2#64
          = quick.call.step (m+1+1) (quick.call (m+1+1)) quick.raw b 0#64 2#64 := rfl
      rw [hsz, hcall] at h
      simp only [quick.call.step] at h
      rw [hsz, if_neg c1, if_neg c2, if_neg c3, hr1, hb1] at h
      have hA : ∀ w : Prooc.Bytes, quick.call (m+1+1) quick.raw w 0#64 1#64 = some (quick.raw, ((), w)) :=
        fun w => hshort (m+1) w 0#64 1#64 (Or.inr (by decide))
      have hB : ∀ w : Prooc.Bytes, quick.call (m+1+1) quick.raw w (1#64+1#64) 2#64 = some (quick.raw, ((), w)) :=
        fun w => hshort (m+1) w (1#64+1#64) 2#64 (Or.inl (by decide))
      have hC : ∀ w : Prooc.Bytes, quick.call (m+1+1) quick.raw w 0#64 0#64 = some (quick.raw, ((), w)) :=
        fun w => hshort (m+1) w 0#64 0#64 (Or.inl (by decide))
      have hD : ∀ w : Prooc.Bytes, quick.call (m+1+1) quick.raw w (0#64+1#64) 2#64 = some (quick.raw, ((), w)) :=
        fun w => hshort (m+1) w (0#64+1#64) 2#64 (Or.inr (by decide))
      by_cases hs : BitVec.slt ((b.byte 0).setWidth 32) ((b.byte 1).setWidth 32) = true
      · -- the pivot is above byte 0: the first byte is swapped with itself, the store goes on to 1
        obtain ⟨w1, hw1⟩ := Option.isSome_iff_exists.mp (hsome b 0 0 hn (by omega) (by omega))
        obtain ⟨hw1n, hw1a, hw1b⟩ := gs00 b w1 hn hw1
        obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp (hsome w1 1 1 hw1n (by omega) (by omega))
        obtain ⟨hun, hua, hub⟩ := gs11 w1 u hw1n hu
        have hL : quick.call.loop1 (m+1+1) (m+1+1) quick.raw b 0#64 2#64 (b.byte 1) 0#64 0#64
            = some (.done (w1, 1#64, 1#64)) := by
          simp [quick.call.loop1, quick.call.round1, quick.call.block1, hb0, hs, hw1, hr0]
        simp only [bind, Option.bind, pure, hL, hr2, hu, hA, hB, Option.some.injEq, Prod.mk.injEq, true_and] at h
        subst h
        exact ⟨hun, by rw [hua, hub, hw1a, hw1b]; exact hcmp1 _ _ hs⟩
      · -- the pivot is not above byte 0: the store stays at 0, and the last swap is of 0 with 1
        obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp (hsome b 0 1 hn (by omega) (by omega))
        obtain ⟨hun, hua, hub⟩ := gs01 b u hn hu
        have hL : quick.call.loop1 (m+1+1) (m+1+1) quick.raw b 0#64 2#64 (b.byte 1) 0#64 0#64
            = some (.done (b, 0#64, 1#64)) := by
          simp [quick.call.loop1, quick.call.round1, hb0, hs, hr0]
        simp only [bind, Option.bind, pure, hL, hr0, hu, hC, hD, Option.some.injEq, Prod.mk.injEq, true_and] at h
        subst h
        exact ⟨hun, by rw [hua, hub]; exact hcmp2 _ _ hs⟩
  obtain ⟨hs2, hle⟩ := hres
  by_cases hc : i < j ∧ j < Prooc.Bytes.size b2
  · right
    have hsz2 : Prooc.Bytes.size b2 = 2#64 :=
      (Prooc.Bytes.size_eq b2 2#64).mpr (by simpa using hs2)
    rw [hsz2] at hc
    obtain ⟨hc1, hc2⟩ := hc
    have hj : j = 1#64 := by bv_omega
    have hi : i = 0#64 := by bv_omega
    subst hj
    subst hi
    exact ⟨b2.byte 0, b2.byte 1,
      by simpa using Prooc.Bytes.read_of_lt b2 (show 0 < b2.bytes.size by omega),
      by simpa using Prooc.Bytes.read_of_lt b2 (show 1 < b2.bytes.size by omega), hle⟩
  · left
    exact hc

theorem what_quick_is_lent_is_in_order_after_loop1 : ∀ (b : Prooc.Bytes), Prooc.Bytes.size b = 2#64 → (∃ fuel1 b2, quick.call fuel1 quick.raw (b) (0#64) ((Prooc.Bytes.size b)) = some (quick.raw, ((), b2)) ∧ True) := by
  intro b _
  obtain ⟨fuel, hf⟩ := quick.Proof.call_ends quick.raw b 0#64 (Prooc.Bytes.size b) (by unfold quick.Inv; trivial)
  obtain ⟨⟨me', u, b2⟩, h⟩ := Option.isSome_iff_exists.mp hf
  exact ⟨fuel, b2, h.trans rfl, trivial⟩

/-- Everything owed. -/
theorem owed : quickClaims.Owed :=
  { what_quick_is_lent_is_in_order_after_loop3, what_quick_is_lent_is_in_order_after_loop1 }

end Proof
end quickClaims
