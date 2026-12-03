import LineOwed

/-! The proofs about Line: a line of up to 64 tickets, its order said as a loop over neighbours.
The generator gives the view (`view_ticket`) and the bridge (`sorted_ticket_iff`); the laws are said
of the view, and what is owed follows from them. -/

set_option maxHeartbeats 400000

namespace Line

theorem length_view (o : Line) (h : o.count ≤ 64#32) : (view_ticket o).length = o.count.toNat :=
  length_view_ticket o (by bv_omega)

theorem getElem_view (o : Line) (k : Nat) (hk : k < (view_ticket o).length) :
    (view_ticket o)[k] = o.ticket[k]'(by simp [view_ticket, Prooc.view] at hk; omega) :=
  getElem_view_ticket o k hk

/-- The invariant, by the bridge: the count fits, and the view is in order. -/
theorem inv_iff (o : Line) : Inv o ↔ o.count ≤ 64#32 ∧ (view_ticket o).Pairwise (· < ·) :=
  ⟨fun ⟨hc, hs⟩ => ⟨hc, (sorted_ticket_iff o (by bv_omega)).1 hs⟩,
   fun ⟨hc, hp⟩ => ⟨hc, (sorted_ticket_iff o (by bv_omega)).2 hp⟩⟩

namespace Laws

/-- THE SORTED CLAIM, as a collection says it. -/
theorem sorted (o : Line) : Inv o → (view_ticket o).Pairwise (· < ·) := fun h => ((inv_iff o).1 h).2

theorem size (o : Line) (n : BitVec 32) : Inv o → size_checked o = some (o, n) → n.toNat = (view_ticket o).length := by
  intro h e; simp [size_checked] at e; subst e; rw [length_view o h.1]

theorem at_ (o : Line) (i : BitVec 32) (hi : i.toNat < (view_ticket o).length) : Inv o →
    at_checked o i = some (o, (view_ticket o)[i.toNat]) := by
  intro h
  have hc := h.1
  have hl := length_view o hc
  have h64 : i.toNat < 64 := by bv_omega
  simp [at_checked, show ¬ i ≥ o.count by bv_omega, Prooc.get_of_lt _ h64, getElem_view]

/-- Below the last of an ordered line, everything in it is below the last. -/
theorem lt_of_last (l : List (BitVec 32)) (hp : l.Pairwise (· < ·)) (hl : 0 < l.length) (t : BitVec 32)
    (ht : l[l.length - 1] < t) : ∀ x ∈ l, x < t := by
  intro x hx
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
  by_cases e : k = l.length - 1
  · subst e; exact ht
  · exact BitVec.lt_trans (List.pairwise_iff_getElem.1 hp k (l.length - 1) hk (by omega) (by omega)) ht

theorem view_add (tk : Vector (BitVec 32) 64) (c t : BitVec 32) (h : c.toNat < 64) :
    view_ticket ⟨tk.set c.toNat t h, c + 1#32⟩ = view_ticket ⟨tk, c⟩ ++ [t] := by
  have hc1 : (c + 1#32).toNat = c.toNat + 1 := by bv_omega
  apply List.ext_getElem
  · simp [view_ticket, Prooc.view, hc1]; omega
  · intro k h1 h2
    simp only [view_ticket, Prooc.view, hc1, List.getElem_take, Vector.getElem_toList]
    by_cases e : k = c.toNat
    · subst e; rw [List.getElem_append_right (by simp; omega)]; simp
    · have hk : k < c.toNat := by simp [view_ticket, Prooc.view, hc1] at h1; omega
      rw [List.getElem_append_left (by simp; omega)]
      simp [Ne.symm e]

/-- Adding: refused, and nothing changes; or accepted, and the ticket is put at the end. Either way
the line stays in order. -/
theorem add (o : Line) (t : BitVec 32) (o' : Line) (r : BitVec 8) : Inv o → add_checked o t = some (o', r) →
    Inv o' ∧ ((r = 1#8 ∧ view_ticket o' = view_ticket o ++ [t]) ∨ (r = 0#8 ∧ o' = o)) := by
  intro hv h
  obtain ⟨tk, c⟩ := o
  have hc : c ≤ 64#32 := hv.1
  have hv' := (inv_iff _).1 hv
  have hl := length_view ⟨tk, c⟩ hc
  simp only [add_checked] at h
  by_cases full : c ≥ 64#32
  · simp [full] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨hv, Or.inr ⟨rfl, rfl⟩⟩
  have h64 : c.toNat < 64 := by bv_omega
  -- accepted: the ticket at the end, and it is above everything in line
  have accept : (∀ x ∈ view_ticket ⟨tk, c⟩, x < t) → o' = ⟨tk.set c.toNat t h64, c + 1#32⟩ → r = 1#8 →
      Inv o' ∧ ((r = 1#8 ∧ view_ticket o' = view_ticket ⟨tk, c⟩ ++ [t]) ∨ (r = 0#8 ∧ o' = ⟨tk, c⟩)) := by
    intro above ho hr; subst ho hr
    refine ⟨(inv_iff _).2 ⟨by bv_omega, ?_⟩, Or.inl ⟨rfl, view_add tk c t h64⟩⟩
    rw [view_add tk c t h64, List.pairwise_append]
    exact ⟨hv'.2, by simp, fun x hx y hy => by simp at hy; subst hy; exact above x hx⟩
  by_cases z : c > 0#32
  · have hi : (c - 1#32).toNat < 64 := by bv_omega
    have hg := Prooc.get_of_lt tk hi
    simp only [hg] at h
    simp [full, z, Prooc.set_of_lt _ _ h64] at h
    have e : (4294967295 + c.toNat) % 4294967296 = (c - 1#32).toNat := by bv_omega
    split at h
    · simp at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨hv, Or.inr ⟨rfl, rfl⟩⟩
    · rename_i low
      simp only [e] at low
      simp at h
      refine accept ?_ h.1.symm h.2.symm
      apply lt_of_last _ hv'.2 (by bv_omega)
      have : (view_ticket ⟨tk, c⟩).length - 1 = (c - 1#32).toNat := by bv_omega
      simp only [this, getElem_view]; bv_omega
  · simp [full, z, Prooc.set_of_lt _ _ h64] at h
    refine accept ?_ h.1.symm h.2.symm
    intro x hx; have := List.length_pos_of_mem hx; bv_omega

/-- THE LOOP of serve, by induction on the rounds left: from place `i` on, each ticket is moved
down one place, and those before `i` are left as they were. -/
theorem shift (fuel left : Nat) (first : BitVec 32) : ∀ (me : Line) (i : BitVec 32), me.count ≤ 64#32 →
    1 ≤ i.toNat → i.toNat ≤ me.count.toNat → me.count.toNat - i.toNat < left →
    ∃ me', serve_checked.loop1 fuel left me first i = some (.done (me', me.count)) ∧ me'.count = me.count ∧
      ∀ k (h : k + 1 < 64), k + 1 < me.count.toNat →
        me'.ticket[k] = if k + 1 < i.toNat then me.ticket[k] else me.ticket[k + 1] := by
  induction left with
  | zero => intros; omega
  | succ left ih =>
    intro me i hc h1 hi hl
    by_cases e : i = me.count
    · subst e
      refine ⟨me, ?_, rfl, fun k h hk => by simp [hk]⟩
      simp [serve_checked.loop1, serve_checked.round1]
    · have hlt : i.toNat < me.count.toNat := by bv_omega
      have h64 : i.toNat < 64 := by bv_omega
      have hm : (i - 1#32).toNat < 64 := by bv_omega
      let me1 : Line := { me with ticket := me.ticket.set (i - 1#32).toNat me.ticket[i.toNat] hm }
      have e1 : me1.count = me.count := rfl
      obtain ⟨me', hloop, hcnt, hel⟩ := ih me1 (i + 1#32) (by rw [e1]; exact hc) (by bv_omega)
        (by rw [e1]; bv_omega) (by rw [e1]; bv_omega)
      rw [e1] at hloop hcnt hel
      refine ⟨me', ?_, hcnt, ?_⟩
      · have hr : serve_checked.round1 fuel me first i = some (.next (me1, i + 1#32)) := by
          simp only [serve_checked.round1, Prooc.get_of_lt _ h64, Prooc.set_of_lt _ _ hm]
          simp [show i < me.count by bv_omega, me1]
        simp only [serve_checked.loop1, hr, Option.bind_eq_bind, Option.bind_some]; exact hloop
      · intro k h hk
        rw [hel k h hk]
        have hi1 : (i + 1#32).toNat = i.toNat + 1 := by bv_omega
        have hm1 : (i - 1#32).toNat = i.toNat - 1 := by bv_omega
        simp only [me1, hi1, hm1, Vector.getElem_set]
        by_cases a : k + 1 < i.toNat
        · simp [a, show k + 1 < i.toNat + 1 by omega, show i.toNat - 1 ≠ k by omega]
        · by_cases b : k + 1 = i.toNat
          · simp [a, show k + 1 < i.toNat + 1 by omega, show i.toNat - 1 = k by omega]; congr 1; omega
          · simp [a, show ¬ k + 1 < i.toNat + 1 by omega, show i.toNat - 1 ≠ k + 1 by omega]

/-- Serving: the first in line is given, and the rest are the line. -/
theorem serve (o : Line) (x : BitVec 32) (rest : List (BitVec 32)) : Inv o → view_ticket o = x :: rest →
    ∃ fuel o', serve_checked fuel o = some (o', x) ∧ Inv o' ∧ view_ticket o' = rest := by
  intro hv hx
  have hc : o.count ≤ 64#32 := hv.1
  have hv' := (inv_iff o).1 hv
  have hl := length_view o hc
  have hlen : (view_ticket o).length = rest.length + 1 := by rw [hx]; simp
  have hpos : 0 < o.count.toNat := by omega
  obtain ⟨me', hloop, hcnt, hel⟩ := shift 64 64 o.ticket[0] o 1#32 hc (by simp) (by bv_omega) (by bv_omega)
  have hx0 : o.ticket[0] = x := by
    have := getElem_view o 0 (by omega); simp only [hx] at this; simpa using this.symm
  rw [hx0] at hloop
  refine ⟨64, { me' with count := o.count - 1#32 }, ?_, ?_⟩
  · simp only [serve_checked, Prooc.get_of_lt _ (show 0 < 64 by omega), hx0]
    simp [show o.count ≠ 0#32 by bv_omega, hloop, hcnt]
  have hview : view_ticket { me' with count := o.count - 1#32 } = rest := by
    apply List.ext_getElem
    · simp [view_ticket, Prooc.view]; bv_omega
    · intro k h1 h2
      have hk : k + 1 < o.count.toNat := by simp [view_ticket, Prooc.view] at h1; bv_omega
      simp only [view_ticket, Prooc.view, List.getElem_take, Vector.getElem_toList]
      rw [hel k (by bv_omega) hk]
      simp only [show ¬ k + 1 < (1#32).toNat by simp]
      have := getElem_view o (k + 1) (by omega)
      simp only [hx, List.getElem_cons_succ] at this
      exact this.symm
  refine ⟨(inv_iff _).2 ⟨by simp; bv_omega, ?_⟩, hview⟩
  rw [hview]; have p := hv'.2; rw [hx] at p; exact (List.pairwise_cons.1 p).2

end Laws


namespace Claims

theorem new_safe : Line.new.isSome := by simp [Line.new]

theorem new_inv : ∀ (me : Line), Line.new = some me → Line.Inv me := by
  intro me h; simp [Line.new] at h; subst h
  exact ⟨by decide, fun i _ hc => by simp at hc⟩

theorem size_checked_safe : ∀ (me : Line), Line.Inv me → (Line.size_checked me).isSome := by
  intros; simp [Line.size_checked]

theorem size_checked_same : ∀ (me : Line) (me' : Line) (r : BitVec 32), Line.size_checked me = some (me', r) → me' = me := by
  intro me me' r h; simp [Line.size_checked] at h; exact h.1.symm

theorem at_checked_safe : ∀ (me : Line) (place : BitVec 32), Line.Inv me → (Line.at_checked me place).isSome := by
  intro me place h
  have hc : me.count ≤ 64#32 := h.1
  simp only [Line.at_checked]
  split
  · rfl
  · simp [Prooc.get_of_lt _ (show place.toNat < 64 by bv_omega)]

theorem at_checked_same : ∀ (me : Line) (place : BitVec 32) (me' : Line) (r : BitVec 32), Line.at_checked me place = some (me', r) → me' = me := by
  intro me place me' r h
  simp only [Line.at_checked] at h
  split at h
  · simp at h; exact h.1.symm
  · cases hg : Prooc.get me.ticket place.toNat <;> simp [hg] at h; exact h.1.symm

theorem add_checked_safe : ∀ (me : Line) (t : BitVec 32), Line.Inv me → (Line.add_checked me t).isSome := by
  intro me t h
  have hc : me.count ≤ 64#32 := h.1
  simp only [Line.add_checked]
  by_cases full : me.count ≥ 64#32
  · simp [full]
  · have h64 : me.count.toNat < 64 := by bv_omega
    by_cases z : me.count > 0#32
    · have hg := Prooc.get_of_lt me.ticket (show (me.count - 1#32).toNat < 64 by bv_omega)
      simp only [hg]
      simp [full, z, Prooc.set_of_lt _ _ h64]
      split <;> simp
    · simp [full, z, Prooc.set_of_lt _ _ h64]

theorem add_checked_inv : ∀ (me : Line) (t : BitVec 32) (me' : Line) (r : BitVec 8), Line.Inv me → Line.add_checked me t = some (me', r) → Line.Inv me' :=
  fun me t me' r hv h => (Laws.add me t me' r hv h).1

theorem serve_checked_ends : ∀ (me : Line), Line.Inv me → ∃ (fuel : Nat) (me' : Line) (r : BitVec 32), Line.serve_checked fuel me = some (me', r) ∧ Line.Inv me' := by
  intro me hv
  cases hx : view_ticket me with
  | nil =>
    have hl := length_view me hv.1
    rw [hx] at hl
    refine ⟨0, me, 0#32, ?_, hv⟩
    simp [Line.serve_checked, show me.count = 0#32 by simp at hl; bv_omega]
  | cons x rest =>
    obtain ⟨fuel, o', hs, hi, -⟩ := Laws.serve me x rest hv hx
    exact ⟨fuel, o', x, hs, hi⟩

/-- Everything owed. -/
theorem owed : Line.Owed :=
  { new_safe, new_inv, size_checked_safe, size_checked_same, at_checked_safe, at_checked_same, add_checked_safe, add_checked_inv, serve_checked_ends }

end Claims
end Line
