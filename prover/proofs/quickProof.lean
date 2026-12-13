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

theorem call_ends : ∀ (me : quick) (w : Prooc.Bytes) (lo : BitVec 64) (hi : BitVec 64), quick.Inv me → ∃ (fuel : Nat), (quick.call fuel me w lo hi).isSome := by
  intro me w lo hi _
  -- a swap is possible when both bytes are in the window
  have hswap : ∀ (v : Prooc.Bytes) (i j : Nat), i < v.bytes.size → j < v.bytes.size →
      ∃ c, Prooc.Bytes.swap v i j = some c := by
    intro v i j h1 h2
    unfold Prooc.Bytes.swap
    rw [dif_pos ⟨h1, h2⟩]
    exact ⟨_, rfl⟩
  -- the block of a round: one swap, then the store goes on; the window keeps its size
  have hblock : ∀ (f : Nat) (m : quick) (pv : BitVec 8) (v : Prooc.Bytes) (l u store i : BitVec 64),
      i.toNat < v.bytes.size → store.toNat < v.bytes.size →
      ∃ c, quick.call.block1 f m v l u pv store i = some (c, store + 1#64) ∧
        c.bytes.size = v.bytes.size := by
    intro f m pv v l u store i h1 h2
    obtain ⟨c, hc⟩ := hswap v i.toNat store.toNat h1 h2
    exact ⟨c, by simp [quick.call.block1, hc], Prooc.Bytes.swap_size hc⟩
  -- one round of the loop: it goes on with i one more, or it is done with i at hi - 1
  have hround : ∀ (f : Nat) (m : quick) (pv : BitVec 8) (l u : BitVec 64) (V : Nat)
      (v : Prooc.Bytes) (store i : BitVec 64), v.bytes.size = V → u.toNat ≤ V →
      l.toNat ≤ store.toNat → store.toNat ≤ i.toNat → i.toNat < u.toNat →
      (∃ v' s' i', quick.call.round1 f m v l u pv store i = some (.next (v', s', i')) ∧
          v'.bytes.size = V ∧ l.toNat ≤ s'.toNat ∧ s'.toNat ≤ i'.toNat ∧
          i'.toNat < u.toNat ∧ i'.toNat = i.toNat + 1) ∨
      (∃ v' s' i', quick.call.round1 f m v l u pv store i = some (.done (v', s', i')) ∧
          v'.bytes.size = V ∧ l.toNat ≤ s'.toNat ∧ s'.toNat < u.toNat ∧
          i'.toNat + 1 = u.toNat) := by
    intro f m pv l u V v store i hV hu hls hsi hiu
    have hx : v.read i.toNat = some (v.byte i.toNat) := Prooc.Bytes.read_of_lt v (by omega)
    by_cases hc : i < u - 1#64
    · obtain ⟨c, hcs, hcsz⟩ := hblock f m pv v l u store i (by omega) (by omega)
      by_cases hs : BitVec.slt ((v.byte i.toNat).setWidth 32) (pv.setWidth 32) = true
      · refine Or.inl ⟨c, store + 1#64, i + 1#64, ?_, hcsz.trans hV, ?_, ?_, ?_, ?_⟩
        · simp [quick.call.round1, hx, hc, hs, hcs]
        all_goals bv_omega
      · refine Or.inl ⟨v, store, i + 1#64, ?_, hV, ?_, ?_, ?_, ?_⟩
        · simp [quick.call.round1, hx, hc, hs]
        all_goals bv_omega
    · refine Or.inr ⟨v, store, i, ?_, hV, ?_, ?_, ?_⟩
      · simp [quick.call.round1, hc]
      all_goals bv_omega
  -- the loop is done within `u - i` rounds, and the store stays between lo and hi
  have hloop : ∀ (left f : Nat) (m : quick) (pv : BitVec 8) (l u : BitVec 64) (V : Nat)
      (v : Prooc.Bytes) (store i : BitVec 64), v.bytes.size = V → u.toNat ≤ V →
      l.toNat ≤ store.toNat → store.toNat ≤ i.toNat → i.toNat < u.toNat →
      u.toNat - i.toNat ≤ left →
      ∃ v' s' i', quick.call.loop1 f left m v l u pv store i = some (.done (v', s', i')) ∧
        v'.bytes.size = V ∧ l.toNat ≤ s'.toNat ∧ s'.toNat < u.toNat := by
    intro left
    induction left with
    | zero =>
      intro f m pv l u V v store i _ _ _ _ hiu hm
      exfalso
      omega
    | succ k ih =>
      intro f m pv l u V v store i hV hu hls hsi hiu hm
      rcases hround f m pv l u V v store i hV hu hls hsi hiu with
        ⟨v', s', i', hr, hV', hl', hsi', hiu', hi'⟩ | ⟨v', s', i', hr, hV', hl', hs', hi'⟩
      · obtain ⟨v2, s2, i2, hl2, hV2, hl2', hs2'⟩ :=
          ih f m pv l u V v' s' i' hV' hu hl' hsi' hiu' (by omega)
        exact ⟨v2, s2, i2, by simp only [quick.call.loop1, hr, bind, Option.bind]; exact hl2,
          hV2, hl2', hs2'⟩
      · exact ⟨v', s', i', by simp only [quick.call.loop1, hr, bind, Option.bind]; rfl, hV', hl', hs'⟩
  -- a call with fuel n + 1 has a result when hi is at most lo + n
  have hstep_eq : ∀ (n : Nat) (m : quick) (v : Prooc.Bytes) (l u : BitVec 64),
      quick.call (n + 1) m v l u = quick.call.step n (quick.call n) m v l u := fun _ _ _ _ _ => rfl
  have hmain : ∀ (n : Nat) (m : quick) (v : Prooc.Bytes) (l u : BitVec 64),
      u.toNat ≤ l.toNat + n → (quick.call (n + 1) m v l u).isSome = true := by
    intro n
    induction n with
    | zero =>
      intro m v l u hle
      rw [hstep_eq]
      unfold quick.call.step
      dsimp only
      repeat' (first | rfl | (exfalso; bv_omega) | split)
    | succ k ih =>
      intro m v l u hle
      rw [hstep_eq]
      unfold quick.call.step
      dsimp only
      split
      · rfl
      split
      · rfl
      split
      · rfl
      rename_i h1 h2 h3
      have hW : (Prooc.Bytes.size v).toNat = v.bytes.size := Prooc.Bytes.size_toNat v
      have hu1 : u.toNat ≤ v.bytes.size := by bv_omega
      have hl1 : l.toNat + 2 ≤ u.toNat := by bv_omega
      have hk : (u - 1#64).toNat = u.toNat - 1 := by bv_omega
      have hx : v.read (u - 1#64).toNat = some (v.byte (u - 1#64).toNat) :=
        Prooc.Bytes.read_of_lt v (by omega)
      obtain ⟨w', s, i', hl, hV', hls, hsu⟩ :=
        hloop (k + 1) (k + 1) m (v.byte (u - 1#64).toNat) l u v.bytes.size v l l rfl hu1
          (Nat.le_refl _) (Nat.le_refl _) (by omega) (by omega)
      obtain ⟨w2, hsw⟩ := hswap w' s.toNat (u - 1#64).toNat (by omega) (by omega)
      obtain ⟨⟨m1, u1, w3⟩, hc1⟩ := Option.isSome_iff_exists.mp (ih m w2 l s (by omega))
      obtain ⟨⟨m2, u2, w4⟩, hc2⟩ :=
        Option.isSome_iff_exists.mp (ih m w3 (s + 1#64) u (by bv_omega))
      simp only [hx, hl, hsw, hc1, hc2, bind, Option.bind]
      rfl
  exact ⟨hi.toNat + 1, hmain hi.toNat me w lo hi (by omega)⟩

theorem call_post_w : ∀ (fuel : Nat) (me : quick) (w : Prooc.Bytes) (lo : BitVec 64) (hi : BitVec 64) (me' : quick) (r : Unit × Prooc.Bytes), quick.Inv me → quick.call fuel me w lo hi = some (me', r) → Prooc.Bytes.Perm w r.2 := by
  intro fuel me w lo hi me' r _ h
  -- a block swaps two bytes of the window: a permutation of it
  have hblock : ∀ (f : Nat) (m : quick) (pv : BitVec 8) (v : Prooc.Bytes) (l u store i : BitVec 64)
      (w1 : Prooc.Bytes) (s1 : BitVec 64),
      quick.call.block1 f m v l u pv store i = some (w1, s1) → Prooc.Bytes.Perm v w1 := by
    intro f m pv v l u store i w1 s1 h
    unfold quick.call.block1 at h
    dsimp only at h
    rcases hs : Prooc.Bytes.swap v i.toNat store.toNat with _ | w2
    · simp [hs] at h
    · simp [hs] at h
      obtain ⟨rfl, -⟩ := h
      exact Prooc.Bytes.swap_perm hs
  -- one round: a round that is done, or goes on, leaves w a permutation of itself
  have hround_d : ∀ (f : Nat) (m : quick) (pv : BitVec 8) (v : Prooc.Bytes) (l u store i : BitVec 64)
      (w' : Prooc.Bytes) (s i' : BitVec 64),
      quick.call.round1 f m v l u pv store i = some (.done (w', s, i')) → Prooc.Bytes.Perm v w' := by
    intro f m pv v l u store i w' s i' h
    unfold quick.call.round1 at h
    dsimp only at h
    split at h
    · simp at h
      obtain ⟨rfl, -, -⟩ := h
      exact Prooc.Bytes.Perm.refl _
    · rcases hx : v.read i.toNat with _ | b
      · simp [hx] at h
      · simp [hx] at h
        split at h
        · rcases hb : quick.call.block1 f m v l u pv store i with _ | p
          · simp [hb] at h
          · obtain ⟨w1, s1⟩ := p
            simp [hb] at h
        · simp at h
  have hround_n : ∀ (f : Nat) (m : quick) (pv : BitVec 8) (v : Prooc.Bytes) (l u store i : BitVec 64)
      (w' : Prooc.Bytes) (s i' : BitVec 64),
      quick.call.round1 f m v l u pv store i = some (.next (w', s, i')) → Prooc.Bytes.Perm v w' := by
    intro f m pv v l u store i w' s i' h
    unfold quick.call.round1 at h
    dsimp only at h
    split at h
    · simp at h
    · rcases hx : v.read i.toNat with _ | b
      · simp [hx] at h
      · simp [hx] at h
        split at h
        · rcases hb : quick.call.block1 f m v l u pv store i with _ | p
          · simp [hb] at h
          · obtain ⟨w1, s1⟩ := p
            simp [hb] at h
            obtain ⟨rfl, -, -⟩ := h
            exact hblock _ _ _ _ _ _ _ _ _ _ hb
        · simp at h
          obtain ⟨rfl, -, -⟩ := h
          exact Prooc.Bytes.Perm.refl _
  have hround_r : ∀ (f : Nat) (m : quick) (pv : BitVec 8) (v : Prooc.Bytes) (l u store i : BitVec 64)
      (q : quick × Unit × Prooc.Bytes),
      quick.call.round1 f m v l u pv store i = some (.ret q) → False := by
    intro f m pv v l u store i q h
    unfold quick.call.round1 at h
    dsimp only at h
    split at h
    · simp at h
    · rcases hx : v.read i.toNat with _ | b
      · simp [hx] at h
      · simp [hx] at h
        split at h
        · rcases hb : quick.call.block1 f m v l u pv store i with _ | p
          · simp [hb] at h
          · obtain ⟨w1, s1⟩ := p
            simp [hb] at h
        · simp at h
  -- the loop keeps w a permutation of itself, and ends with a done
  have hloop : ∀ (left : Nat) (f : Nat) (m : quick) (v : Prooc.Bytes) (l u : BitVec 64) (pv : BitVec 8)
      (store i : BitVec 64) (st : Prooc.Step (Prooc.Bytes × BitVec 64 × BitVec 64) (quick × Unit × Prooc.Bytes)),
      quick.call.loop1 f left m v l u pv store i = some st →
      ∃ (w' : Prooc.Bytes) (s i' : BitVec 64), st = .done (w', s, i') ∧ Prooc.Bytes.Perm v w' := by
    intro left
    induction left with
    | zero => intro f m v l u pv store i st h; simp [quick.call.loop1] at h
    | succ left ih =>
      intro f m v l u pv store i st h
      simp only [quick.call.loop1] at h
      cases hr : quick.call.round1 f m v l u pv store i with
      | none => simp [hr] at h
      | some sr =>
        cases sr with
        | next p =>
          obtain ⟨w1, s1, i1⟩ := p
          simp [hr] at h
          obtain ⟨w', s, i', hst, hp⟩ := ih f m w1 l u pv s1 i1 st h
          exact ⟨w', s, i', hst, Prooc.Bytes.Perm.trans (hround_n _ _ _ _ _ _ _ _ _ _ _ hr) hp⟩
        | done p =>
          obtain ⟨w1, s1, i1⟩ := p
          simp [hr] at h
          subst h
          exact ⟨w1, s1, i1, rfl, hround_d _ _ _ _ _ _ _ _ _ _ _ hr⟩
        | ret q => exact (hround_r _ _ _ _ _ _ _ _ _ hr).elim
  -- the whole call: by induction on fuel, the calls it makes are permutations too
  have hcall : ∀ (n : Nat) (m : quick) (v : Prooc.Bytes) (l u : BitVec 64) (m' : quick)
      (r' : Unit × Prooc.Bytes), quick.call n m v l u = some (m', r') → Prooc.Bytes.Perm v r'.2 := by
    intro n
    induction n with
    | zero => intro m v l u m' r' h; simp [quick.call] at h
    | succ n ih =>
      intro m v l u m' r' h
      simp only [quick.call] at h
      unfold quick.call.step at h
      dsimp only at h
      split at h
      · simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        exact Prooc.Bytes.Perm.refl _
      split at h
      · simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        exact Prooc.Bytes.Perm.refl _
      split at h
      · simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        exact Prooc.Bytes.Perm.refl _
      rcases hx : v.read (u - 1#64).toNat with _ | pv
      · simp only [bind, Option.bind, hx, reduceCtorEq] at h
      · rcases hl : quick.call.loop1 n n m v l u pv l l with _ | st
        · simp only [bind, Option.bind, hx, hl, reduceCtorEq] at h
        · obtain ⟨w', s, i', rfl, hp⟩ := hloop _ _ _ _ _ _ _ _ _ _ hl
          rcases hsw : Prooc.Bytes.swap w' s.toNat (u - 1#64).toNat with _ | w2
          · simp only [bind, Option.bind, hx, hl, hsw, reduceCtorEq] at h
          · rcases hc1 : quick.call n m w2 l s with _ | ⟨m1, u1, w3⟩
            · simp only [bind, Option.bind, hx, hl, hsw, hc1, reduceCtorEq] at h
            · rcases hc2 : quick.call n m w3 (s + 1#64) u with _ | ⟨m2, u2, w4⟩
              · simp only [bind, Option.bind, hx, hl, hsw, hc1, hc2, reduceCtorEq] at h
              · simp only [bind, Option.bind, hx, hl, hsw, hc1, hc2, Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨-, rfl⟩ := h
                exact hp.trans ((Prooc.Bytes.swap_perm hsw).trans ((ih _ _ _ _ _ _ hc1).trans (ih _ _ _ _ _ _ hc2)))
  exact hcall fuel me w lo hi me' r h

/-- Everything owed. -/
theorem owed : quick.Owed :=
  { new_safe, new_inv, call_ends, call_post_w }

end Proof
end quick
