import quickClaimsOwed
import quickProof

/-! The proofs about quickClaims: a DRAFT by draft.py. Nothing here is trusted, and nothing here says
what is owed: that is `quickClaims.Owed`, generated from the class. Each statement was tried by the
automatic proofs; a statement they did not close is `sorry`, marked LEFT, which the audit refuses. -/

set_option maxHeartbeats 400000

namespace quickClaims
namespace Proof

theorem what_quick_is_lent_is_in_order_after_loop3 : ∀ (b : Prooc.Bytes) (fuel1 : Nat) (b2 : Prooc.Bytes) (i : BitVec 64) (j : BitVec 64), quick.call fuel1 quick.raw (b) = some (quick.raw, ((), b2)) → (((¬ ((i < j) ∧ (j < (Prooc.Bytes.size b2)))) ∨ (∃ v3 v4, Prooc.Bytes.read b2 (i).toNat = some v3 ∧ Prooc.Bytes.read b2 (j).toNat = some v4 ∧ (v3 ≤ v4))) ∧ True) := by
  -- a byte in the window is its element
  have hread : ∀ (b : Prooc.Bytes) (k : Nat), k < b.bytes.size → Prooc.Bytes.read b k = some (b.byte k) := by
    intro b k hk
    simp [Prooc.Bytes.read, Prooc.Bytes.byte, Array.getD, hk]
  -- the C++ compares zero-extended bytes with a signed compare: that is the unsigned order
  have slt8 : ∀ (x p : BitVec 8), BitVec.slt (x.setWidth 32) (p.setWidth 32) = true ↔ x.toNat < p.toNat := by
    intro x p
    simp only [BitVec.slt, decide_eq_true_eq, BitVec.toInt, BitVec.toNat_setWidth]
    omega
  -- a swap moves two bytes and changes no other
  have swap_get : ∀ (b c : Prooc.Bytes) (i j k : Nat), Prooc.Bytes.swap b i j = some c → k < b.bytes.size →
      c.byte k = b.byte (if k = i then j else if k = j then i else k) := by
    intro b c i j k hc hk
    unfold Prooc.Bytes.swap at hc
    split at hc
    · rename_i hij
      injection hc with hc
      subst hc
      unfold Prooc.Bytes.byte Array.getD
      by_cases hki : k = i
      · subst hki; simp_all
      · by_cases hkj : k = j
        · subst hkj; simp_all
        · simp_all
    · simp at hc
  -- the rounds of the partition: one round keeps the invariant
  -- (n is the window's size; pv the pivot; bytes below s are below pv; from s to i, at least pv)
  have round_ok : ∀ (f : Nat) (me : quick) (w : Prooc.Bytes) (n : BitVec 64) (pv : BitVec 8) (s i : BitVec 64),
      n.toNat = w.bytes.size → 2 ≤ n.toNat → s.toNat ≤ i.toNat → i.toNat < n.toNat - 1 →
      (∀ k, k < s.toNat → (w.byte k).toNat < pv.toNat) →
      (∀ k, s.toNat ≤ k → k < i.toNat → pv.toNat ≤ (w.byte k).toNat) →
      w.byte (n.toNat - 1) = pv →
      ∀ r, quick.call.round1 f me w n pv s i = some r →
        (∃ w2 s2, r = .next (w2, s2, i + 1#64) ∧ w2.bytes.size = w.bytes.size ∧ s2.toNat ≤ (i + 1#64).toNat ∧
          (∀ k, k < s2.toNat → (w2.byte k).toNat < pv.toNat) ∧
          (∀ k, s2.toNat ≤ k → k < (i + 1#64).toNat → pv.toNat ≤ (w2.byte k).toNat) ∧
          w2.byte (n.toNat - 1) = pv) := by
    intro f me w n pv s i hn hn2 hsi hi hlo hhi hp r hr
    have hlt : i < n - 1#64 := by bv_omega
    have hI : (i + 1#64).toNat = i.toNat + 1 := by bv_omega
    have hS : (s + 1#64).toNat = s.toNat + 1 := by bv_omega
    have hiN : i.toNat < w.bytes.size := by omega
    have hsN : s.toNat < w.bytes.size := by omega
    have hpN : n.toNat - 1 < w.bytes.size := by omega
    simp [quick.call.round1, quick.call.block1, hlt, hread w i.toNat hiN] at hr
    split at hr
    · rename_i hx
      have hx' := (slt8 _ _).mp hx
      rcases hsw : Prooc.Bytes.swap w i.toNat s.toNat with _ | c
      · simp [hsw] at hr
      · simp [hsw] at hr
        subst hr
        have hcs := Prooc.Bytes.swap_size hsw
        refine ⟨c, s + 1#64, rfl, hcs, by rw [hS, hI]; omega, ?_, ?_, ?_⟩
        · intro k hk
          rw [hS] at hk
          rw [swap_get w c i.toNat s.toNat k hsw (by omega)]
          by_cases h1 : k = i.toNat
          · rw [if_pos h1]
            have : s.toNat = i.toNat := by omega
            rw [this]
            exact hx'
          · rw [if_neg h1]
            by_cases h2 : k = s.toNat
            · rw [if_pos h2]; exact hx'
            · rw [if_neg h2]; exact hlo k (by omega)
        · intro k hk1 hk2
          rw [hS] at hk1
          rw [hI] at hk2
          rw [swap_get w c i.toNat s.toNat k hsw (by omega)]
          by_cases h1 : k = i.toNat
          · rw [if_pos h1]; exact hhi s.toNat (Nat.le_refl _) (by omega)
          · rw [if_neg h1]
            by_cases h2 : k = s.toNat
            · rw [if_pos h2]; omega
            · rw [if_neg h2]; exact hhi k (by omega) (by omega)
        · simp [swap_get w c i.toNat s.toNat _ hsw hpN, show n.toNat - 1 ≠ i.toNat by omega,
            show n.toNat - 1 ≠ s.toNat by omega, hp]
    · rename_i hx
      have hx' : ¬ (w.byte i.toNat).toNat < pv.toNat := fun h => hx ((slt8 _ _).mpr h)
      simp at hr
      subst hr
      refine ⟨w, s, rfl, rfl, by omega, hlo, ?_, hp⟩
      intro k hk1 hk2
      rw [hI] at hk2
      by_cases hki : k = i.toNat
      · rw [hki]; omega
      · exact hhi k hk1 (by omega)
  have hb : ∀ (b : Prooc.Bytes) (k : Nat) (h : k < b.bytes.size), b.byte k = b.bytes[k] := by
    intro b k h
    simp [Prooc.Bytes.byte, Array.getD, h]
  -- a property of every byte passes from one window to a permutation of it
  have perm_all : ∀ (a b : Prooc.Bytes) (P : BitVec 8 → Prop), Prooc.Bytes.Perm a b →
      (∀ k, k < a.bytes.size → P (a.byte k)) → ∀ k, k < b.bytes.size → P (b.byte k) := by
    intro a b P hp ha k hk
    have hm : b.bytes[k] ∈ a.bytes := (Array.Perm.mem_iff hp).mpr (Array.getElem_mem hk)
    obtain ⟨m, hm', he⟩ := Array.mem_iff_getElem.mp hm
    have h2 := ha m hm'
    rw [hb a m hm'] at h2
    rw [hb b k hk, ← he]
    exact h2
  have hbind : ∀ {α β : Type} (x : Option α) (g : α → Option β) (y : β), Option.bind x g = some y → ∃ a, x = some a ∧ g a = some y := by
    intro α β x g y h
    cases x with
    | none => simp at h
    | some a => exact ⟨a, rfl, h⟩
  have round_done : ∀ (f : Nat) (me : quick) (w : Prooc.Bytes) (n : BitVec 64) (pv : BitVec 8) (s i : BitVec 64),
      ¬ (i < n - 1#64) → quick.call.round1 f me w n pv s i = some (.done (w, s, i)) := by
    intro f me w n pv s i hc
    simp [quick.call.round1, hc]
  -- the loop: if it is done, it is done at the window's last byte, and the invariant holds there
  have loop_ok : ∀ (left : Nat) (f : Nat) (me : quick) (w : Prooc.Bytes) (n : BitVec 64) (pv : BitVec 8) (s i : BitVec 64)
      (w' : Prooc.Bytes) (s' i' : BitVec 64),
      quick.call.loop1 f left me w n pv s i = some (.done (w', s', i')) →
      n.toNat = w.bytes.size → 2 ≤ n.toNat → s.toNat ≤ i.toNat → i.toNat ≤ n.toNat - 1 →
      (∀ k, k < s.toNat → (w.byte k).toNat < pv.toNat) →
      (∀ k, s.toNat ≤ k → k < i.toNat → pv.toNat ≤ (w.byte k).toNat) →
      w.byte (n.toNat - 1) = pv →
      w'.bytes.size = w.bytes.size ∧ s'.toNat ≤ i'.toNat ∧ i'.toNat = n.toNat - 1 ∧
      (∀ k, k < s'.toNat → (w'.byte k).toNat < pv.toNat) ∧
      (∀ k, s'.toNat ≤ k → k < i'.toNat → pv.toNat ≤ (w'.byte k).toNat) ∧
      w'.byte (n.toNat - 1) = pv := by
    intro left
    induction left with
    | zero => intro f me w n pv s i w' s' i' h; simp [quick.call.loop1] at h
    | succ left ih =>
      intro f me w n pv s i w' s' i' h hn hn2 hsi hi hlo hhi hp
      simp only [quick.call.loop1] at h
      by_cases hc : i < n - 1#64
      · have hi' : i.toNat < n.toNat - 1 := by bv_omega
        have hI : (i + 1#64).toNat = i.toNat + 1 := by bv_omega
        obtain ⟨r, hr, h⟩ := hbind _ _ _ h
        obtain ⟨w2, s2, hr2, hw2, hs2, hlo2, hhi2, hp2⟩ :=
          round_ok f me w n pv s i hn hn2 hsi hi' hlo hhi hp r hr
        subst hr2
        dsimp only at h
        obtain ⟨e1, e2, e3, e4, e5, e6⟩ :=
          ih f me w2 n pv s2 (i + 1#64) w' s' i' h (by omega) hn2 (by omega) (by omega) hlo2 hhi2 hp2
        exact ⟨e1.trans hw2, e2, e3, e4, e5, e6⟩
      · have hr := round_done f me w n pv s i hc
        obtain ⟨r, hr', h⟩ := hbind _ _ _ h
        rw [hr] at hr'
        cases hr'
        simp at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨rfl, hsi, by bv_omega, hlo, hhi, hp⟩
  -- every round is `.next` or `.done`, never `.ret`
  have round_shape : ∀ (f : Nat) (me : quick) (w : Prooc.Bytes) (n : BitVec 64) (pv : BitVec 8) (s i : BitVec 64) (r : Prooc.Step (Prooc.Bytes × BitVec 64 × BitVec 64) (quick × Unit × Prooc.Bytes)), quick.call.round1 f me w n pv s i = some r → ∃ (w' : Prooc.Bytes) (st i' : BitVec 64), (r = .next (w', st, i') ∨ r = .done (w', st, i')) := by
    intro f me w n pv s i r hs
    simp [quick.call.round1, quick.call.block1] at hs
    by_cases hc : n - 1#64 ≤ i
    · rw [if_pos hc] at hs
      cases hs
      exact ⟨w, s, i, Or.inr rfl⟩
    · rw [if_neg hc] at hs
      obtain ⟨d, -, h⟩ := hbind _ _ _ hs
      try dsimp only at h
      split at h
      · obtain ⟨a, ha, h⟩ := hbind _ _ _ h
        try dsimp only at h
        obtain ⟨d2, hd2, h3⟩ := hbind _ _ _ ha
        try dsimp only at h3
        cases h3
        cases h
        exact ⟨d2, _, _, Or.inl rfl⟩
      · cases h
        exact ⟨w, s, i + 1#64, Or.inl rfl⟩
  -- item 1: the loop's result is always `.done`
  have loop_done : ∀ (left f : Nat) (me : quick) (w : Prooc.Bytes) (n : BitVec 64) (pv : BitVec 8) (s i : BitVec 64) (res : Prooc.Step (Prooc.Bytes × BitVec 64 × BitVec 64) (quick × Unit × Prooc.Bytes)), quick.call.loop1 f left me w n pv s i = some res → ∃ (w' : Prooc.Bytes) (s' i' : BitVec 64), res = .done (w', s', i') := by
    intro left
    induction left with
    | zero => intro f me w n pv s i res h; simp [quick.call.loop1] at h
    | succ left ih =>
      intro f me w n pv s i res h
      simp only [quick.call.loop1] at h
      obtain ⟨r, hr, h⟩ := hbind _ _ _ h
      obtain ⟨w2, s2, i2, hs⟩ := round_shape f me w n pv s i r hr
      rcases hs with rfl | rfl
      · try dsimp only at h
        exact ih f me w2 n pv s2 i2 res h
      · try dsimp only at h
        try change some _ = some res at h
        cases h
        exact ⟨w2, s2, i2, rfl⟩
  -- item 2: what sub and put give, byte by byte
  have sub_size : ∀ (b x : Prooc.Bytes) (j n : Nat), Prooc.Bytes.sub b j n = some x → x.bytes.size = n := by
    intro b x j n h
    unfold Prooc.Bytes.sub at h
    split at h
    · rename_i hjn
      injection h with h
      subst h
      simp only [Array.size_extract]
      omega
    · simp at h
  have sub_byte : ∀ (b x : Prooc.Bytes) (j n k : Nat), Prooc.Bytes.sub b j n = some x → k < n → x.byte k = b.byte (j + k) := by
    intro b x j n k h hk
    unfold Prooc.Bytes.sub at h
    split at h
    · rename_i hjn
      injection h with h
      subst h
      have hk2 : k < (b.bytes.extract j (j + n)).size := by
        simp only [Array.size_extract]
        omega
      have hjk : j + k < b.bytes.size := by omega
      unfold Prooc.Bytes.byte
      dsimp only
      rw [Array.getD, Array.getD, dif_pos hk2, dif_pos hjk]
      simp
    · simp at h
  have put_byte : ∀ (b c s : Prooc.Bytes) (i k : Nat), Prooc.Bytes.put b i s = some c → c.byte k = (if i ≤ k ∧ k < i + s.bytes.size then s.byte (k - i) else b.byte k) := by
    intro b c s i k h
    unfold Prooc.Bytes.put at h
    split at h
    · rename_i hfit
      injection h with h
      subst h
      by_cases h1 : i ≤ k ∧ k < i + s.bytes.size
      · rw [if_pos h1]
        simp only [Prooc.Bytes.byte, Array.getD, Array.getInternal_eq_getElem]
        grind
      · rw [if_neg h1]
        simp only [Prooc.Bytes.byte, Array.getD, Array.getInternal_eq_getElem]
        grind
    · simp at h
  -- casts: an operation at an index (or length) equal to another is the same operation
  have cast_sw : ∀ (b c : Prooc.Bytes) (i i' j j' : Nat), i = i' → j = j' → Prooc.Bytes.swap b i j = some c → Prooc.Bytes.swap b i' j' = some c := by
    intro b c i i' j j' e1 e2 h
    subst e1
    subst e2
    exact h
  have cast_sub : ∀ (b x : Prooc.Bytes) (j j' n n' : Nat), j = j' → n = n' → Prooc.Bytes.sub b j n = some x → Prooc.Bytes.sub b j' n' = some x := by
    intro b x j j' n n' e1 e2 h
    subst e1
    subst e2
    exact h
  have cast_put : ∀ (b c s : Prooc.Bytes) (i i' : Nat), i = i' → Prooc.Bytes.put b i s = some c → Prooc.Bytes.put b i' s = some c := by
    intro b c s i i' e1 h
    subst e1
    exact h
  have cast_read : ∀ (b : Prooc.Bytes) (i i' : Nat) (v : Option (BitVec 8)), i = i' → b.read i = v → b.read i' = v := by
    intro b i i' v e1 h
    subst e1
    exact h
  -- item 3: by induction on fuel, a call's result is sorted (the post is call_post_w)
  have sorted_call : ∀ (fuel : Nat) (me : quick) (w : Prooc.Bytes) (me' : quick) (r : Unit × Prooc.Bytes), quick.call fuel me w = some (me', r) → ∀ k l, k < l → l < r.2.bytes.size → (r.2.byte k).toNat ≤ (r.2.byte l).toNat := by
    intro fuel
    induction fuel with
    | zero => intro me w me' r h; simp [quick.call] at h
    | succ f ih =>
      intro me w me' r h
      simp [quick.call, quick.call.step] at h
      split at h
      · rename_i hn2
        try change some _ = some (me', r) at h
        cases h
        dsimp only
        intro k l hkl hl
        have hN := Prooc.Bytes.size_toNat w
        have h2 : (Prooc.Bytes.size w).toNat < 2 := by bv_omega
        omega
      · rename_i hn2
        obtain ⟨p, hpread, h⟩ := hbind _ _ _ h
        try dsimp only at h
        obtain ⟨res, hres, h⟩ := hbind _ _ _ h
        obtain ⟨w1, s1, i1, rfl⟩ := loop_done f f me w _ _ _ _ res hres
        try dsimp only at h
        obtain ⟨w2, hsw, h⟩ := hbind _ _ _ h
        try dsimp only at h
        obtain ⟨x1, hx1, h⟩ := hbind _ _ _ h
        try dsimp only at h
        obtain ⟨called, hc1, h⟩ := hbind _ _ _ h
        try dsimp only at h
        obtain ⟨w3, hp1, h⟩ := hbind _ _ _ h
        try dsimp only at h
        obtain ⟨x2, hx2, h⟩ := hbind _ _ _ h
        try dsimp only at h
        obtain ⟨called2, hc2, h⟩ := hbind _ _ _ h
        try dsimp only at h
        obtain ⟨w4, hp2, h⟩ := hbind _ _ _ h
        try dsimp only at h
        try change some _ = some (me', r) at h
        cases h
        dsimp only
        -- the pivot, and the loop's facts
        have hN := Prooc.Bytes.size_toNat w
        have hz : (0#64).toNat = 0 := rfl
        have hn2' : 2 ≤ (Prooc.Bytes.size w).toNat := by bv_omega
        have hsmall := w.small
        have hlast : w.bytes.size - 1 < w.bytes.size := by omega
        have hpread' : Prooc.Bytes.read w (w.bytes.size - 1) = some p :=
          cast_read _ _ _ _ (by first | rfl | omega | bv_omega) hpread
        have hp : w.byte (w.bytes.size - 1) = p := by
          rw [hread w _ hlast] at hpread'
          exact Option.some.inj hpread'
        have hL := loop_ok f f me w _ p 0#64 0#64 w1 s1 i1 hres hN hn2' (Nat.le_refl _) (by omega) (fun k hk => absurd hk (by omega)) (fun k _ hk => absurd hk (by omega)) (by rw [hN]; exact hp)
        obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hL
        rw [hN] at e3 e6
        rw [e3] at e5
        -- the swap, and its effect on each byte
        have hsw' : Prooc.Bytes.swap w1 s1.toNat (w.bytes.size - 1) = some w2 :=
          cast_sw _ _ _ _ _ _ (by first | rfl | omega | bv_omega) (by first | rfl | omega | bv_omega) hsw
        have hS1lt : s1.toNat < w1.bytes.size := by omega
        have sw : ∀ k, k < w1.bytes.size → w2.byte k = w1.byte (if k = s1.toNat then w.bytes.size - 1 else if k = w.bytes.size - 1 then s1.toNat else k) :=
          fun k hk => swap_get _ _ _ _ k hsw' hk
        have wL : ∀ k, k < s1.toNat → w2.byte k = w1.byte k := by
          intro k hk
          rw [sw k (by omega), if_neg (show ¬ (k = s1.toNat) by omega), if_neg (show ¬ (k = w.bytes.size - 1) by omega)]
        have wS : w2.byte s1.toNat = p := by
          rw [sw s1.toNat hS1lt, if_pos rfl]
          exact e6
        have wR : ∀ k, s1.toNat < k → k < w.bytes.size - 1 → w2.byte k = w1.byte k := by
          intro k hk1 hk2
          rw [sw k (by omega), if_neg (show ¬ (k = s1.toNat) by omega), if_neg (show ¬ (k = w.bytes.size - 1) by omega)]
        have wLast : s1.toNat < w.bytes.size - 1 → w2.byte (w.bytes.size - 1) = w1.byte s1.toNat := by
          intro hk
          rw [sw _ (by omega), if_neg (show ¬ (w.bytes.size - 1 = s1.toNat) by omega), if_pos rfl]
        -- the left window: its bytes are below the pivot, and the recursion sorts them
        have hx1' : Prooc.Bytes.sub w2 0 s1.toNat = some x1 :=
          cast_sub _ _ _ _ _ _ (by first | rfl | omega | bv_omega) (by first | rfl | omega | bv_omega) hx1
        have hx1sz : x1.bytes.size = s1.toNat := sub_size _ _ _ _ hx1'
        have hx1b : ∀ k, k < x1.bytes.size → x1.byte k = w2.byte k := by
          intro k hk
          have h' := sub_byte w2 x1 0 s1.toNat k hx1' (by omega)
          rw [Nat.zero_add] at h'
          exact h'
        have hx1lt : ∀ k, k < x1.bytes.size → (x1.byte k).toNat < p.toNat := by
          intro k hk
          rw [hx1b k hk, wL k (by omega)]
          exact e4 k (by omega)
        have hperm1 := quick.Proof.call_post_w f me x1 called.1 called.2 (by unfold quick.Inv; trivial) hc1
        have hy1s := ih me x1 called.1 called.2 hc1
        have hy1len : called.2.2.bytes.size = s1.toNat := by
          have := Array.Perm.size_eq hperm1
          omega
        have hy1lt : ∀ k, k < called.2.2.bytes.size → (called.2.2.byte k).toNat < p.toNat :=
          perm_all x1 called.2.2 (fun b => b.toNat < p.toNat) hperm1 (fun k hk => hx1lt k hk)
        have hp1' : Prooc.Bytes.put w2 0 called.2.2 = some w3 :=
          cast_put _ _ _ _ _ (by first | rfl | omega | bv_omega) hp1
        have hw3lo : ∀ k, k < s1.toNat → w3.byte k = called.2.2.byte k := by
          intro k hk
          rw [put_byte _ _ _ _ k hp1']
          split
          · rw [Nat.sub_zero]
          · exfalso
            omega
        have hw3hi : ∀ k, s1.toNat ≤ k → w3.byte k = w2.byte k := by
          intro k hk
          rw [put_byte _ _ _ _ k hp1']
          split
          · exfalso
            omega
          · rfl
        -- the right window: its bytes are at least the pivot, and the recursion sorts them
        have hx2' : Prooc.Bytes.sub w3 (s1.toNat + 1) (w.bytes.size - s1.toNat - 1) = some x2 :=
          cast_sub _ _ _ _ _ _ (by first | rfl | omega | bv_omega) (by first | rfl | omega | bv_omega) hx2
        have hx2sz : x2.bytes.size = w.bytes.size - s1.toNat - 1 := sub_size _ _ _ _ hx2'
        have hx2b : ∀ k, k < x2.bytes.size → x2.byte k = w3.byte (s1.toNat + 1 + k) := by
          intro k hk
          exact sub_byte w3 x2 _ _ k hx2' (by omega)
        have hx2lo : ∀ k, k < x2.bytes.size → p.toNat ≤ (x2.byte k).toNat := by
          intro k hk
          rw [hx2b k hk, hw3hi (s1.toNat + 1 + k) (by omega)]
          by_cases hm : s1.toNat + 1 + k = w.bytes.size - 1
          · rw [hm, wLast (by omega)]
            exact e5 s1.toNat (Nat.le_refl _) (by omega)
          · rw [wR (s1.toNat + 1 + k) (by omega) (by omega)]
            exact e5 (s1.toNat + 1 + k) (by omega) (by omega)
        have hperm2 := quick.Proof.call_post_w f me x2 called2.1 called2.2 (by unfold quick.Inv; trivial) hc2
        have hy2s := ih me x2 called2.1 called2.2 hc2
        have hy2len : called2.2.2.bytes.size = w.bytes.size - s1.toNat - 1 := by
          have := Array.Perm.size_eq hperm2
          omega
        have hy2lo : ∀ j, j < called2.2.2.bytes.size → p.toNat ≤ (called2.2.2.byte j).toNat :=
          perm_all x2 called2.2.2 (fun b => p.toNat ≤ b.toNat) hperm2 (fun k hk => hx2lo k hk)
        -- the result: left, pivot, right
        have hp2' : Prooc.Bytes.put w3 (s1.toNat + 1) called2.2.2 = some w4 :=
          cast_put _ _ _ _ _ (by first | rfl | omega | bv_omega) hp2
        have hsz4 : w4.bytes.size = w.bytes.size := by
          rw [Prooc.Bytes.put_size hp2', Prooc.Bytes.put_size hp1', Prooc.Bytes.swap_size hsw', e1]
        have hw4 : ∀ k, w4.byte k = (if s1.toNat + 1 ≤ k ∧ k < s1.toNat + 1 + called2.2.2.bytes.size then called2.2.2.byte (k - (s1.toNat + 1)) else w3.byte k) :=
          fun k => put_byte _ _ _ _ k hp2'
        have hw4lo : ∀ k, k < s1.toNat → w4.byte k = w3.byte k := by
          intro k hk
          rw [hw4 k]
          split
          · exfalso
            omega
          · rfl
        have hw4R : ∀ k, s1.toNat < k → k < w.bytes.size → w4.byte k = called2.2.2.byte (k - (s1.toNat + 1)) := by
          intro k hk1 hk2
          rw [hw4 k]
          split
          · rfl
          · exfalso
            omega
        have hw4S : w4.byte s1.toNat = p := by
          rw [hw4 s1.toNat]
          split
          · exfalso
            omega
          · rw [hw3hi s1.toNat (Nat.le_refl _), wS]
        have hR : ∀ m, s1.toNat < m → m < w.bytes.size → p.toNat ≤ (w4.byte m).toNat := by
          intro m hm1 hm2
          rw [hw4R m hm1 hm2]
          exact hy2lo (m - (s1.toNat + 1)) (by omega)
        intro k l hkl hl
        have hl' : l < w.bytes.size := by omega
        by_cases hlS : l < s1.toNat
        · rw [hw4lo k (by omega), hw4lo l hlS, hw3lo k (by omega), hw3lo l hlS]
          exact hy1s k l hkl (by omega)
        · by_cases hlS2 : l = s1.toNat
          · rw [hlS2, hw4S, hw4lo k (by omega), hw3lo k (by omega)]
            exact Nat.le_of_lt (hy1lt k (by omega))
          · by_cases hkS : k < s1.toNat
            · rw [hw4lo k hkS, hw3lo k hkS]
              exact Nat.le_trans (Nat.le_of_lt (hy1lt k (by omega))) (hR l (by omega) hl')
            · by_cases hkS2 : k = s1.toNat
              · rw [hkS2, hw4S]
                exact hR l (by omega) hl'
              · rw [hw4R k (by omega) (by omega), hw4R l (by omega) hl']
                exact hy2s (k - (s1.toNat + 1)) (l - (s1.toNat + 1)) (by omega) (by omega)
  -- the goal, from the sortedness of the result
  intro b fuel1 b2 i j h
  refine ⟨?_, trivial⟩
  by_cases hij : i < j ∧ j < Prooc.Bytes.size b2
  · right
    have hsrt := sorted_call fuel1 quick.raw b quick.raw ((), b2) h
    have hN := Prooc.Bytes.size_toNat b2
    have hlt : i.toNat < j.toNat := BitVec.lt_def.mp hij.1
    have hjl' := BitVec.lt_def.mp hij.2
    have hjl : j.toNat < b2.bytes.size := by omega
    exact ⟨b2.byte i.toNat, b2.byte j.toNat, Prooc.Bytes.read_of_lt b2 (by omega), Prooc.Bytes.read_of_lt b2 hjl, BitVec.le_def.mpr (hsrt i.toNat j.toNat hlt hjl)⟩
  · left
    exact hij

theorem what_quick_is_lent_is_in_order_after_loop1 : ∀ (b : Prooc.Bytes), (∃ fuel1 b2, quick.call fuel1 quick.raw (b) = some (quick.raw, ((), b2)) ∧ True) := by
  intro b
  obtain ⟨fuel, hf⟩ := quick.Proof.call_ends quick.raw b (by unfold quick.Inv; trivial)
  obtain ⟨⟨me', u, b2⟩, h⟩ := Option.isSome_iff_exists.mp hf
  have hme : me' = quick.raw := by cases me'; rfl
  refine ⟨fuel, b2, ?_, trivial⟩
  rw [h, hme]

/-- Everything owed. -/
theorem owed : quickClaims.Owed :=
  { what_quick_is_lent_is_in_order_after_loop3, what_quick_is_lent_is_in_order_after_loop1 }

end Proof
end quickClaims
