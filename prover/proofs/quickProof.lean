import quickOwed

/-! The proofs about quick: a DRAFT by draft.py. Nothing here is trusted, and nothing here says
what is owed: that is `quick.Owed`, generated from the class. Each statement was tried by the
automatic proofs; a statement they did not close is `sorry`, marked LEFT, which the audit refuses. -/

set_option maxHeartbeats 400000

namespace quick
namespace Proof

theorem new_safe : quick.new.isSome := by
  intros; simp_all [quick.Inv, quick.raw, quick.new, quick.call.block1, quick.call.round1, quick.call.loop1, quick.call.step, quick.call, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem new_inv : ∀ (me : quick), quick.new = some me → quick.Inv me := by
  intros; simp_all [quick.Inv, quick.raw, quick.new, quick.call.block1, quick.call.round1, quick.call.loop1, quick.call.step, quick.call, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem call_ends : ∀ (me : quick) (w : Prooc.Bytes), quick.Inv me → ∃ (fuel : Nat), (quick.call fuel me w).isSome := by
  intro me0 w0 _
  have sw : ∀ (b : Prooc.Bytes) (i j : Nat), i < b.bytes.size → j < b.bytes.size →
      ∃ c, Prooc.Bytes.swap b i j = some c ∧ c.bytes.size = b.bytes.size := by
    intro b i j hi hj
    obtain ⟨c, hc⟩ : ∃ c, Prooc.Bytes.swap b i j = some c := by
      unfold Prooc.Bytes.swap
      rw [dif_pos ⟨hi, hj⟩]
      exact ⟨_, rfl⟩
    exact ⟨c, hc, Prooc.Bytes.swap_size hc⟩
  have pu : ∀ (b s : Prooc.Bytes) (i : Nat), i + s.bytes.size ≤ b.bytes.size →
      ∃ c, Prooc.Bytes.put b i s = some c ∧ c.bytes.size = b.bytes.size := by
    intro b s i h
    obtain ⟨c, hc⟩ : ∃ c, Prooc.Bytes.put b i s = some c := by
      unfold Prooc.Bytes.put
      rw [dif_pos h]
      exact ⟨_, rfl⟩
    exact ⟨c, hc, Prooc.Bytes.put_size hc⟩
  have sb : ∀ (b : Prooc.Bytes) (j n : Nat), j + n ≤ b.bytes.size →
      ∃ c : Prooc.Bytes, Prooc.Bytes.sub b j n = some c ∧ c.bytes.size = n := by
    intro b j n h
    obtain ⟨c, hc⟩ : ∃ c, Prooc.Bytes.sub b j n = some c := by
      unfold Prooc.Bytes.sub
      rw [dif_pos h]
      exact ⟨_, rfl⟩
    refine ⟨c, hc, ?_⟩
    unfold Prooc.Bytes.sub at hc
    rw [dif_pos h] at hc
    injection hc with hc
    subst hc
    simp only [Array.size_extract]
    omega
  have hstep : ∀ (k : Nat) (g : quick × Prooc.Bytes → Option (quick × Unit × Prooc.Bytes))
      (m : quick) (v : Prooc.Bytes), v.bytes.size ≤ k →
      (∀ a' : quick × Prooc.Bytes, a'.2.bytes.size < v.bytes.size →
        ∃ s, g a' = some s ∧ s.2.2.bytes.size = a'.2.bytes.size) →
      ∃ s, quick.call.step k (fun m' v' => g (m', v')) m v = some s ∧
        s.2.2.bytes.size = v.bytes.size := by
    intro k g m v hk hg
    have hsz := v.small
    have hn : (Prooc.Bytes.size v).toNat = v.bytes.size := Prooc.Bytes.size_toNat v
    by_cases h2 : v.bytes.size < 2
    · have hl : Prooc.Bytes.size v < 2#64 := by
        rw [BitVec.lt_def, hn]
        simpa using h2
      exact ⟨(m, (), v), by simp [quick.call.step, hl], rfl⟩
    have hbig : ¬ (Prooc.Bytes.size v < 2#64) := by
      rw [BitVec.lt_def, hn]
      simpa using h2
    have hn1 : (Prooc.Bytes.size v - 1#64).toNat = v.bytes.size - 1 := by bv_omega
    have hpvl : (Prooc.Bytes.size v - 1#64).toNat < v.bytes.size := by
      rw [hn1]; omega
    obtain ⟨pv, hpv⟩ : ∃ p, Prooc.Bytes.read v (Prooc.Bytes.size v - 1#64).toNat = some p :=
      ⟨_, Prooc.Bytes.read_of_lt v hpvl⟩
    have round_done : ∀ (w : Prooc.Bytes) (store i : BitVec 64), ¬ (i < Prooc.Bytes.size v - 1#64) →
        quick.call.round1 k m w (Prooc.Bytes.size v) pv store i = some (.done (w, store, i)) := by
      intro w store i hc
      simp [quick.call.round1, hc]
    have round_next : ∀ (w : Prooc.Bytes) (store i : BitVec 64), w.bytes.size = v.bytes.size →
        store.toNat ≤ i.toNat → i < Prooc.Bytes.size v - 1#64 →
        ∃ w2 s2, quick.call.round1 k m w (Prooc.Bytes.size v) pv store i =
          some (.next (w2, s2, i + 1#64)) ∧ w2.bytes.size = v.bytes.size ∧
          s2.toNat ≤ i.toNat + 1 := by
      intro w store i hw hs hc
      have hlt : i.toNat < v.bytes.size - 1 := by
        have := BitVec.lt_def.mp hc
        rw [hn1] at this
        exact this
      have hwr : i.toNat < w.bytes.size := by omega
      by_cases hp : BitVec.slt ((w.byte i.toNat).setWidth 32) (pv.setWidth 32) = true
      · obtain ⟨c, hcs, hcsz⟩ := sw w i.toNat store.toNat hwr (by omega)
        refine ⟨c, store + 1#64, ?_, by omega, ?_⟩
        · simp [quick.call.round1, quick.call.block1, Prooc.Bytes.read_of_lt w hwr, hcs, hp, hc]
        · bv_omega
      · refine ⟨w, store, ?_, hw, by omega⟩
        simp [quick.call.round1, Prooc.Bytes.read_of_lt w hwr, hp, hc]
    have loop : ∀ (left : Nat) (w : Prooc.Bytes) (store i : BitVec 64), w.bytes.size = v.bytes.size →
        store.toNat ≤ i.toNat → i.toNat < v.bytes.size → v.bytes.size - i.toNat ≤ left →
        ∃ w' s' i', quick.call.loop1 k left m w (Prooc.Bytes.size v) pv store i =
          some (.done (w', s', i')) ∧ w'.bytes.size = v.bytes.size ∧ s'.toNat < v.bytes.size := by
      intro left
      induction left with
      | zero =>
        intro w store i _ _ hi hl
        exfalso
        omega
      | succ left ih =>
        intro w store i hw hs hi hl
        by_cases hc : i < Prooc.Bytes.size v - 1#64
        · have hlt : i.toNat < v.bytes.size - 1 := by
            have := BitVec.lt_def.mp hc
            rw [hn1] at this
            exact this
          have hi1 : (i + 1#64).toNat = i.toNat + 1 := by bv_omega
          obtain ⟨w2, s2, hr, hw2, hs2⟩ := round_next w store i hw hs hc
          obtain ⟨w', s', i', hl', hw', hs'⟩ :=
            ih w2 s2 (i + 1#64) hw2 (by rw [hi1]; exact hs2) (by rw [hi1]; omega)
              (by rw [hi1]; omega)
          exact ⟨w', s', i', by simp [quick.call.loop1, hr]; exact hl', hw', hs'⟩
        · exact ⟨w, store, i, by simp [quick.call.loop1, round_done w store i hc], hw, by omega⟩
    have h0 : (0#64).toNat < v.bytes.size := by bv_omega
    obtain ⟨wl, sl, il, hl, hwl, hsl⟩ :=
      loop k v 0#64 0#64 rfl (Nat.le_refl _) h0 (by bv_omega)
    obtain ⟨c1, hc1, hc1sz⟩ := sw wl sl.toNat (Prooc.Bytes.size v - 1#64).toNat
      (by rw [hwl]; exact hsl) (by rw [hn1, hwl]; omega)
    obtain ⟨c2, hc2, hc2sz⟩ := sb c1 0 sl.toNat (by omega)
    obtain ⟨⟨m1, u1, b1⟩, hg1, hg1sz⟩ :=
      hg (m, c2) (by show c2.bytes.size < v.bytes.size; omega)
    dsimp only at hg1sz
    obtain ⟨c3, hc3, hc3sz⟩ := pu c1 b1 (0#64).toNat (by bv_omega)
    obtain ⟨c4, hc4, hc4sz⟩ := sb c3 (sl + 1#64).toNat ((Prooc.Bytes.size v - sl) - 1#64).toNat
      (by bv_omega)
    obtain ⟨⟨m2, u2, b2⟩, hg2, hg2sz⟩ :=
      hg (m, c4) (by show c4.bytes.size < v.bytes.size; rw [hc4sz]; bv_omega)
    dsimp only at hg2sz
    obtain ⟨c5, hc5, hc5sz⟩ := pu c3 b2 (sl + 1#64).toNat (by bv_omega)
    refine ⟨(m, (), c5), ?_, ?_⟩
    · simp only [quick.call.step, hbig, ↓reduceIte, hpv, Option.bind_eq_bind, Option.pure_def, Option.bind_some, hl,
        hc1, hc2, hg1, hc3, hc4, hg2, hc5]
    · show c5.bytes.size = v.bytes.size
      omega
  have key := Prooc.rec_within (α := quick × Prooc.Bytes) (β := quick × Unit × Prooc.Bytes)
    (fun fuel a => quick.call fuel a.1 a.2)
    (fun n g a => quick.call.step n (fun m v => g (m, v)) a.1 a.2)
    (fun n a => rfl)
    (fun a => a.2.bytes.size) (fun _ => True) (fun a b => b.2.2.bytes.size = a.2.bytes.size)
    (fun n g a _ hn hg => hstep n g a.1 a.2 hn (fun a' h => hg a' trivial h))
  have hk := key w0.bytes.size (me0, w0) trivial (Nat.le_refl _)
  obtain ⟨s, hs, -⟩ := hk
  exact ⟨w0.bytes.size + 1, by simp [show quick.call (w0.bytes.size + 1) me0 w0 = some s from hs]⟩

theorem call_post_w : ∀ (fuel : Nat) (me : quick) (w : Prooc.Bytes) (me' : quick) (r : Unit × Prooc.Bytes), quick.Inv me → quick.call fuel me w = some (me', r) → Prooc.Bytes.Perm w r.2 := by
  have hsub : ∀ (b : Prooc.Bytes) (j n : Nat) (x : Prooc.Bytes), Prooc.Bytes.sub b j n = some x → j + n ≤ b.bytes.size ∧ x.bytes = b.bytes.extract j (j + n) := by
    intro b j n x h
    unfold Prooc.Bytes.sub at h
    split at h
    · rename_i hj
      cases h
      exact ⟨hj, rfl⟩
    · simp at h
  have hbind : ∀ {α β : Type} (x : Option α) (f : α → Option β) (y : β), Option.bind x f = some y → ∃ a, x = some a ∧ f a = some y := by
    intro α β x f y h
    cases x with
    | none => simp at h
    | some a => exact ⟨a, rfl, h⟩
  have hL : ∀ (L S : List (BitVec 8)) (j n : Nat), j + n ≤ L.length → List.Perm S ((L.drop j).take n) → List.Perm L (L.take j ++ S ++ L.drop (j + n)) := by
    intro L S j n hjn hS
    have e : L = L.take j ++ ((L.drop j).take n ++ L.drop (j + n)) := by
      have h3 : L.drop (j + n) = (L.drop j).drop n := by simp [List.drop_drop, Nat.add_comm]
      rw [h3, List.take_append_drop, List.take_append_drop]
    have p : List.Perm (L.take j ++ ((L.drop j).take n ++ L.drop (j + n))) (L.take j ++ (S ++ L.drop (j + n))) :=
      List.Perm.append_left _ (List.Perm.append_right _ hS.symm)
    rw [← e] at p
    rw [List.append_assoc]
    exact p
  have hput : ∀ (b x s c : Prooc.Bytes) (j n : Nat), Prooc.Bytes.sub b j n = some x → Prooc.Bytes.Perm x s → Prooc.Bytes.put b j s = some c → Prooc.Bytes.Perm b c := by
    intro b x s c j n hx hxs hc
    obtain ⟨hjn, hxb⟩ := hsub b j n x hx
    have hxs2 : x.bytes.Perm s.bytes := hxs
    have hsz : s.bytes.size = n := by
      have := hxs2.size_eq
      rw [hxb, Array.size_extract] at this
      omega
    have hcb : c.bytes = b.bytes.extract 0 j ++ s.bytes ++ b.bytes.extract (j + n) b.bytes.size := by
      unfold Prooc.Bytes.put at hc
      split at hc
      · cases hc
        simp [hsz]
      · simp at hc
    have hx1 : x.bytes.toList = (b.bytes.toList.drop j).take n := by
      rw [hxb]
      simp [Array.toList_extract]
    have hS : s.bytes.toList.Perm ((b.bytes.toList.drop j).take n) := by
      rw [← hx1]
      exact hxs2.toList.symm
    have hlen : j + n ≤ b.bytes.toList.length := by simpa using hjn
    have key := hL b.bytes.toList s.bytes.toList j n hlen hS
    have eq : (b.bytes.extract 0 j ++ s.bytes ++ b.bytes.extract (j + n) b.bytes.size).toList = b.bytes.toList.take j ++ s.bytes.toList ++ b.bytes.toList.drop (j + n) := by
      simp [Array.toList_append, Array.toList_extract, List.take_of_length_le]
    unfold Prooc.Bytes.Perm
    rw [Array.perm_iff_toList_perm, hcb, eq]
    exact key
  have hround : ∀ (f : Nat) (me : quick) (w : Prooc.Bytes) (n : BitVec 64) (pivot : BitVec 8) (store i : BitVec 64) (s : Prooc.Step (Prooc.Bytes × BitVec 64 × BitVec 64) (quick × Unit × Prooc.Bytes)), quick.call.round1 f me w n pivot store i = some s → ∃ (w' : Prooc.Bytes) (st i' : BitVec 64), (s = .next (w', st, i') ∨ s = .done (w', st, i')) ∧ Prooc.Bytes.Perm w w' := by
    intro f me w n pivot store i s hs
    simp [quick.call.round1, quick.call.block1] at hs
    by_cases hc : n - 1#64 ≤ i
    · rw [if_pos hc] at hs
      cases hs
      exact ⟨w, store, i, Or.inr rfl, Prooc.Bytes.Perm.refl _⟩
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
        exact ⟨d2, _, _, Or.inl rfl, Prooc.Bytes.swap_perm hd2⟩
      · cases h
        exact ⟨w, store, i + 1#64, Or.inl rfl, Prooc.Bytes.Perm.refl _⟩
  have hloop : ∀ (left f : Nat) (me : quick) (w : Prooc.Bytes) (n : BitVec 64) (pivot : BitVec 8) (store i : BitVec 64) (res : Prooc.Step (Prooc.Bytes × BitVec 64 × BitVec 64) (quick × Unit × Prooc.Bytes)), quick.call.loop1 f left me w n pivot store i = some res → ∃ (w' : Prooc.Bytes) (st i' : BitVec 64), res = .done (w', st, i') ∧ Prooc.Bytes.Perm w w' := by
    intro left
    induction left with
    | zero => intro f me w n pivot store i res h; simp [quick.call.loop1] at h
    | succ left ih =>
      intro f me w n pivot store i res h
      simp only [quick.call.loop1] at h
      obtain ⟨r, hr, h⟩ := hbind _ _ _ h
      obtain ⟨w2, st2, i2, hs, hp⟩ := hround f me w n pivot store i r hr
      rcases hs with rfl | rfl
      · try dsimp only at h
        obtain ⟨w', st, i', hd, hp'⟩ := ih f me w2 n pivot st2 i2 res h
        exact ⟨w', st, i', hd, Prooc.Bytes.Perm.trans hp hp'⟩
      · try dsimp only at h
        try change some _ = some res at h
        cases h
        exact ⟨w2, st2, i2, rfl, hp⟩
  intro fuel
  induction fuel with
  | zero => intro me w me' r _ h; simp [quick.call] at h
  | succ f ih =>
    intro me w me' r _ h
    simp [quick.call, quick.call.step] at h
    split at h
    · try change some _ = some (me', r) at h
      cases h
      exact Prooc.Bytes.Perm.refl _
    · obtain ⟨p, -, h⟩ := hbind _ _ _ h
      try dsimp only at h
      obtain ⟨res, hres, h⟩ := hbind _ _ _ h
      obtain ⟨w1, st, i1, rfl, hpw⟩ := hloop f f me w _ _ _ _ res hres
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
      have e1 := ih me x1 called.1 called.2 (by unfold quick.Inv; trivial) hc1
      have e2 := ih me x2 called2.1 called2.2 (by unfold quick.Inv; trivial) hc2
      exact Prooc.Bytes.Perm.trans hpw (Prooc.Bytes.Perm.trans (Prooc.Bytes.swap_perm hsw) (Prooc.Bytes.Perm.trans (hput w2 x1 called.2.2 w3 _ _ hx1 e1 hp1) (hput w3 x2 called2.2.2 w4 _ _ hx2 e2 hp2)))

/-- Everything owed. -/
theorem owed : quick.Owed :=
  { new_safe, new_inv, call_ends, call_post_w }

end Proof
end quick
