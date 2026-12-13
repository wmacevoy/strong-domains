import quickOwed

/-! The proofs about quick: a DRAFT by draft.py. Nothing here is trusted, and nothing here says
what is owed: that is `quick.Owed`, generated from the class. Each statement was tried by the
automatic proofs; a statement they did not close is `sorry`, marked LEFT, which the audit refuses. -/

set_option maxHeartbeats 400000

namespace quick
namespace Proof

theorem new_safe : quick.new.isSome := by
  intros; simp_all [quick.Inv, quick.raw, quick.new, quick.call.block1, quick.call.round1, quick.call.loop1, quick.call.step, quick.call, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem new_inv : ∀ (me : quick), quick.new = some me → quick.Inv me := by
  intros; simp_all [quick.Inv, quick.raw, quick.new, quick.call.block1, quick.call.round1, quick.call.loop1, quick.call.step, quick.call, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem call_ends : ∀ (me : quick) (w : Prooc.Bytes) (lo : BitVec 64) (hi : BitVec 64), quick.Inv me → ∃ (fuel : Nat), (quick.call fuel me w lo hi).isSome := by
  intro me w lo hi _
  -- one write of a byte at i, given i is inside the bytes
  have wr : ∀ (b : Prooc.Bytes) (i : Nat) (x : BitVec 8), i < b.bytes.size → ∃ c, Prooc.Bytes.write b i x = some c := by
    intro b i x hb
    unfold Prooc.Bytes.write
    rw [dif_pos hb]
    exact ⟨_, rfl⟩
  -- the do-blocks are bind of the Option monad, which simp does not match to Option.bind by itself
  have ob : ∀ {α β : Type} (x : Option α) (f : α → Option β), (x >>= f) = x.bind f := fun _ _ => rfl
  -- the loop of a call: from lo ≤ store ≤ i < hi, with hi inside the bytes, it ends with store < hi
  have loop : ∀ (m : quick) (lo hi : BitVec 64) (fuel : Nat) (pivot : BitVec 8) (left : Nat)
      (s : Prooc.Bytes × BitVec 64 × BitVec 64),
      hi.toNat ≤ s.1.bytes.size → lo.toNat ≤ s.2.1.toNat → s.2.1.toNat ≤ s.2.2.toNat →
      s.2.2.toNat < hi.toNat → 1 ≤ hi.toNat → (hi - 1#64).toNat - s.2.2.toNat < left →
      Prooc.DoneWith (quick.call.loop1 fuel left m s.1 lo hi pivot s.2.1 s.2.2)
        (fun t => t.1.bytes.size = s.1.bytes.size ∧ lo.toNat ≤ t.2.1.toNat ∧ t.2.1.toNat < hi.toNat) := by
    intro m lo hi fuel pivot left s h2 h3 h4 h5 h1 h6
    have hm1 : (hi - 1#64).toNat = hi.toNat - 1 := by bv_omega
    refine Prooc.done_within (fun t => quick.call.round1 fuel m t.1 lo hi pivot t.2.1 t.2.2)
      (fun left t => quick.call.loop1 fuel left m t.1 lo hi pivot t.2.1 t.2.2) ?_
      (fun t => (hi - 1#64).toNat - t.2.2.toNat)
      (fun t => t.1.bytes.size = s.1.bytes.size ∧ hi.toNat ≤ t.1.bytes.size ∧ lo.toNat ≤ t.2.1.toNat ∧
        t.2.1.toNat ≤ t.2.2.toNat ∧ t.2.2.toNat < hi.toNat)
      (fun t => t.1.bytes.size = s.1.bytes.size ∧ lo.toNat ≤ t.2.1.toNat ∧ t.2.1.toNat < hi.toNat) ?_
      left s ⟨rfl, h2, h3, h4, h5⟩ h6
    · intro left t
      simp only [quick.call.loop1]
      cases quick.call.round1 fuel m t.1 lo hi pivot t.2.1 t.2.2 with
      | none => rfl
      | some r => cases r <;> rfl
    · intro t ht
      -- a name for hi - 1, so that simp does not rewrite the BitVec subtraction in every hypothesis
      generalize hH : hi - 1#64 = H at hm1 ⊢
      obtain ⟨t1, t2, t3⟩ := t
      obtain ⟨hs0, ha, hb, hc, hd⟩ : t1.bytes.size = s.1.bytes.size ∧ hi.toNat ≤ t1.bytes.size ∧
          lo.toNat ≤ t2.toNat ∧ t2.toNat ≤ t3.toNat ∧ t3.toNat < hi.toNat := ht
      have hsm := t1.small
      have hx : t3.toNat < t1.bytes.size := by omega
      have hy : t2.toNat < t1.bytes.size := by omega
      have e1 : (t2 + 1#64).toNat = t2.toNat + 1 := by bv_omega
      have e2 : (t3 + 1#64).toNat = t3.toNat + 1 := by bv_omega
      have hr : t1.read t3.toNat = some (t1.byte t3.toNat) := Prooc.Bytes.read_of_lt t1 hx
      have hr2 : t1.read t2.toNat = some (t1.byte t2.toNat) := Prooc.Bytes.read_of_lt t1 hy
      obtain ⟨W1, hW1⟩ := wr t1 t3.toNat (t1.byte t2.toNat) hx
      have sW1 := Prooc.Bytes.write_size hW1
      obtain ⟨W2, hW2⟩ := wr W1 t2.toNat (t1.byte t3.toNat) (by omega)
      have sW2 := Prooc.Bytes.write_size hW2
      by_cases hk : t3 < H
      · have hkn : t3.toNat < H.toNat := BitVec.lt_def.mp hk
        by_cases hs : BitVec.slt ((t1.byte t3.toNat).setWidth 32) ((pivot).setWidth 32) = true
        · left
          refine ⟨(W2, t2 + 1#64, t3 + 1#64), ?_, ?_, ?_⟩
          · simp only [quick.call.round1, quick.call.block1, hH, hk, hs, hr, hr2, hW1, hW2, ob, Option.bind_some, ↓reduceIte] <;> rfl
          · try dsimp only
            refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega
          · try dsimp only
            omega
        · left
          refine ⟨(t1, t2, t3 + 1#64), ?_, ?_, ?_⟩
          · simp only [quick.call.round1, hH, hk, hs, hr, ob, Option.bind_some, ↓reduceIte] <;> rfl
          · try dsimp only
            refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega
          · try dsimp only
            omega
      · right
        refine ⟨(t1, t2, t3), ?_, ?_⟩
        · simp only [quick.call.round1, hH, hk, ob, ↓reduceIte] <;> rfl
        · exact ⟨hs0, hb, by show t2.toNat < hi.toNat; omega⟩
  refine ⟨hi.toNat + 1, Prooc.Ok.isSome (Prooc.rec_within
    (fun n (a : quick × Prooc.Bytes × BitVec 64 × BitVec 64) => quick.call n a.1 a.2.1 a.2.2.1 a.2.2.2)
    (fun n g a => quick.call.step n (fun m v l h => g (m, v, l, h)) a.1 a.2.1 a.2.2.1 a.2.2.2)
    (fun _ _ => rfl) (fun a => a.2.2.2.toNat - a.2.2.1.toNat) (fun _ => True)
    (fun a r => r.2.2.bytes.size = a.2.1.bytes.size) ?_ hi.toNat (me, w, lo, hi) trivial ?_)⟩
  · intro n g a _ hm ih
    obtain ⟨m0, v, l, h⟩ := a
    unfold Prooc.Ok at ih ⊢
    try dsimp only at hm ih ⊢
    have hsz : (Prooc.Bytes.size v).toNat = v.bytes.size := Prooc.Bytes.size_toNat v
    have hsm := v.small
    by_cases c0 : h > Prooc.Bytes.size v
    · refine ⟨(m0, (), v), ?_, rfl⟩
      simp [quick.call.step, c0]
    by_cases c1 : l ≥ h
    · refine ⟨(m0, (), v), ?_, rfl⟩
      simp [quick.call.step, c0, c1]
    by_cases c2 : h - l < 2#64
    · refine ⟨(m0, (), v), ?_, rfl⟩
      simp [quick.call.step, c0, c1, c2]
    have hlh : l.toNat < h.toNat := by bv_omega
    have hh : h.toNat ≤ v.bytes.size := by rw [← hsz]; bv_omega
    have hpm : (h - 1#64).toNat = h.toNat - 1 := by bv_omega
    obtain ⟨p, hp⟩ : ∃ p, Prooc.Bytes.read v (h - 1#64).toNat = some p :=
      ⟨_, Prooc.Bytes.read_of_lt v (by omega)⟩
    obtain ⟨⟨v1, st1, i1⟩, hl, hP⟩ := loop m0 l h n p n (v, l, l) hh (Nat.le_refl _) (Nat.le_refl _) hlh
      (by omega) (by show (h - 1#64).toNat - l.toNat < n; omega)
    have hl' : quick.call.loop1 n n m0 v l h p l l = some (Prooc.Step.done (v1, st1, i1)) := hl
    obtain ⟨hP1, hP2, hP3⟩ : v1.bytes.size = v.bytes.size ∧ l.toNat ≤ st1.toNat ∧ st1.toNat < h.toNat := hP
    obtain ⟨q, hq⟩ : ∃ q, Prooc.Bytes.read v1 st1.toNat = some q :=
      ⟨_, Prooc.Bytes.read_of_lt v1 (by omega)⟩
    obtain ⟨v2, hw2⟩ := wr v1 (h - 1#64).toNat q (by omega)
    obtain ⟨v3, hw3⟩ := wr v2 st1.toNat p (by have := Prooc.Bytes.write_size hw2; omega)
    obtain ⟨⟨m1, u1, b1⟩, hr1, hq1⟩ := ih (m0, v3, l, st1) trivial
      (by show st1.toNat - l.toNat < h.toNat - l.toNat; omega)
    have e1 : (st1 + 1#64).toNat = st1.toNat + 1 := by bv_omega
    obtain ⟨⟨m2, u2, b2⟩, hr2, hq2⟩ := ih (m0, b1, st1 + 1#64, h) trivial
      (by show h.toNat - (st1 + 1#64).toNat < h.toNat - l.toNat; omega)
    refine ⟨(m0, (), b2), ?_, ?_⟩
    · simp only [quick.call.step, c0, c1, c2, hp, hl', ob, Option.bind_some, hq, hw2, hw3, hr1, hr2, ↓reduceIte] <;> rfl
    · have s1 : b1.bytes.size = v3.bytes.size := hq1
      have s2 : b2.bytes.size = b1.bytes.size := hq2
      have s3 := Prooc.Bytes.write_size hw3
      have s4 := Prooc.Bytes.write_size hw2
      show b2.bytes.size = v.bytes.size
      omega
  · show hi.toNat - lo.toNat ≤ hi.toNat
    omega

/-- Everything owed. -/
theorem owed : quick.Owed :=
  { new_safe, new_inv, call_ends }

end Proof
end quick
