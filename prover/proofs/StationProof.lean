import StationOwed

/-! The proofs about Station: a DRAFT by draft.py. Nothing here is trusted, and nothing here says
what is owed: that is `Station.Owed`, generated from the class. Each statement was tried by the
automatic proofs; a statement they did not close is `sorry`, marked LEFT, which the audit refuses. -/

set_option maxHeartbeats 400000

namespace Station
namespace Proof

section
variable {Water_S : Type} [Water.ABI Water_S] [laws_Water : Water.Laws Water_S]
variable {Tray_S : Type} [Tray.ABI Tray_S] [laws_Tray : Tray.Laws Tray_S]
include laws_Water laws_Tray

theorem new_safe : (Station.new (Water_S := Water_S) (Tray_S := Tray_S)).isSome := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (Water.Laws.new_safe (S := Water_S))
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp (Tray.Laws.new_safe (S := Tray_S))
  simp [Station.new, hw, ht]

theorem new_inv : ∀ (me : (Station Water_S Tray_S)), Station.new (Water_S := Water_S) (Tray_S := Tray_S) = some me → Station.Inv (Water_S := Water_S) (Tray_S := Tray_S) me := by
  intro me h
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp laws_Water.new_safe
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp laws_Tray.new_safe
  obtain ⟨t1, ht1, ⟨r2, hr2, hr2z⟩, -⟩ := laws_Tray.new_is_empty
  have ht1t : t1 = t := Option.some.inj (ht1.symm.trans ht)
  have hheld : Tray.ABI.held (S := Tray_S) t = some (t, 0#32) := by
    rw [← ht1t, hr2, hr2z]
  have hwi := laws_Water.new_inv _ hw
  have hti := laws_Tray.new_inv _ ht
  simp [Station.new, Station.raw, hw, ht] at h
  subst h
  unfold Station.Inv
  refine ⟨hwi, hti, ?_⟩
  simp [hheld]

theorem pull_safe : ∀ (me : (Station Water_S Tray_S)), Station.Inv (Water_S := Water_S) (Tray_S := Tray_S) me → (Station.pull (Water_S := Water_S) (Tray_S := Tray_S) me).isSome := by
  intro me h
  obtain ⟨w, t, s⟩ := me
  simp only [Station.Inv] at h
  obtain ⟨hw, ht, -⟩ := h
  have hl := Water.Laws.level_safe (S := Water_S) w hw
  have hr := Tray.Laws.room_safe (S := Tray_S) t ht
  simp only [Station.pull]
  cases hL : Water.ABI.level (S := Water_S) w with
  | none => simp_all
  | some p =>
    obtain ⟨w1, lv⟩ := p
    have e1 := Water.Laws.level_same (S := Water_S) w w1 lv hL
    subst e1
    cases hR : Tray.ABI.room (S := Tray_S) t with
    | none => simp_all
    | some q =>
      obtain ⟨t1, rm⟩ := q
      have e2 := Tray.Laws.room_same (S := Tray_S) t t1 rm hR
      subst e2
      by_cases h1 : lv < 30#32
      · simp [hL, hR, h1]
      by_cases h2 : rm < 10#32
      · simp [hL, hR, h2]
      have hp1 : Water.ABI.take_pre (S := Water_S) w1 30#32 :=
        (Water.Laws.take_pre_is (S := Water_S) w1 30#32 hw).2 ⟨lv, hL, by bv_omega⟩
      have hT := Water.Laws.take_safe (S := Water_S) w1 30#32 hw hp1
      obtain ⟨⟨w2, u⟩, hW2⟩ := Option.isSome_iff_exists.mp hT
      have hp2 : Tray.ABI.add_pre (S := Tray_S) t1 10#32 :=
        (Tray.Laws.add_pre_is (S := Tray_S) t1 10#32 ht).2 ⟨rm, hR, by bv_omega⟩
      have hA := Tray.Laws.add_safe (S := Tray_S) t1 10#32 ht hp2
      obtain ⟨⟨t2, u2⟩, hT2⟩ := Option.isSome_iff_exists.mp hA
      simp [hL, hR, h1, h2, hW2, hT2]

theorem pull_inv : ∀ (me : (Station Water_S Tray_S)) (me' : (Station Water_S Tray_S)) (r : BitVec 32), Station.Inv (Water_S := Water_S) (Tray_S := Tray_S) me → Station.pull (Water_S := Water_S) (Tray_S := Tray_S) me = some (me', r) → Station.Inv (Water_S := Water_S) (Tray_S := Tray_S) me' := by
  intro me me' r h hop
  obtain ⟨w, t, s⟩ := me
  obtain ⟨w', t', s'⟩ := me'
  simp only [Station.Inv] at h ⊢
  obtain ⟨hw, ht, hs⟩ := h
  have h40 : (40#32 / 10#32 : BitVec 32) = 4#32 := by decide
  have hl := Water.Laws.level_safe (S := Water_S) w hw
  have hr := Tray.Laws.room_safe (S := Tray_S) t ht
  cases hL : Water.ABI.level (S := Water_S) w with
  | none => simp_all [Station.pull]
  | some p =>
    obtain ⟨w1, lv⟩ := p
    have e1 := Water.Laws.level_same (S := Water_S) w w1 lv hL
    subst e1
    by_cases h1 : lv < 30#32
    · have hp : Station.pull (Water_S := Water_S) (Tray_S := Tray_S) { water := w1, tray := t, shots := s } = some ({ water := w1, tray := t, shots := s }, 0#32) := by
        simp [Station.pull, hL, h1]
      rw [hp] at hop
      have hme := (Prod.mk.inj (Option.some.inj hop)).1
      cases hme
      exact ⟨hw, ht, hs⟩
    cases hR : Tray.ABI.room (S := Tray_S) t with
    | none => simp_all [Station.pull]
    | some q =>
      obtain ⟨t1, rm⟩ := q
      have e2 := Tray.Laws.room_same (S := Tray_S) t t1 rm hR
      subst e2
      by_cases h2 : rm < 10#32
      · have hp : Station.pull (Water_S := Water_S) (Tray_S := Tray_S) { water := w1, tray := t1, shots := s } = some ({ water := w1, tray := t1, shots := s }, 0#32) := by
          simp [Station.pull, hL, hR, h1, h2]
        rw [hp] at hop
        have hme := (Prod.mk.inj (Option.some.inj hop)).1
        cases hme
        exact ⟨hw, ht, hs⟩
      have hp1 : Water.ABI.take_pre (S := Water_S) w1 30#32 :=
        (Water.Laws.take_pre_is (S := Water_S) w1 30#32 hw).2 ⟨lv, hL, by bv_omega⟩
      have hT := Water.Laws.take_safe (S := Water_S) w1 30#32 hw hp1
      obtain ⟨⟨w2, u⟩, hW2⟩ := Option.isSome_iff_exists.mp hT
      have hp2 : Tray.ABI.add_pre (S := Tray_S) t1 10#32 :=
        (Tray.Laws.add_pre_is (S := Tray_S) t1 10#32 ht).2 ⟨rm, hR, by bv_omega⟩
      have hA := Tray.Laws.add_safe (S := Tray_S) t1 10#32 ht hp2
      obtain ⟨⟨t2, u2⟩, hT2⟩ := Option.isSome_iff_exists.mp hA
      have hWi := Water.Laws.take_inv (S := Water_S) w1 30#32 w2 u hw hp1 hW2
      have hTi := Tray.Laws.add_inv (S := Tray_S) t1 10#32 t2 u2 ht hp2 hT2
      obtain ⟨g, hg, hg2⟩ := Tray.Laws.after_add_held (S := Tray_S) t1 10#32 t2 u2 ht hp2 hT2
      have hsle : s ≤ 4#32 := by
        by_cases hc : s ≤ 4#32
        · exact hc
        · simp [hc, h40] at hs
      have hgs : g = s * 10#32 := by simpa [hg, hsle, h40] using hs
      obtain ⟨⟨r2, r3, hr2, hr3, hr23⟩, -⟩ := (Tray.Laws.room_is_what_is_left (S := Tray_S)).1 t1 ht
      have hrm : rm = r2 := by simpa using hR.symm.trans hr2
      have hgr : g = r3 := by simpa using hg.symm.trans hr3
      have hs3 : s ≤ 3#32 := by bv_omega
      have hcase : s = 0#32 ∨ s = 1#32 ∨ s = 2#32 ∨ s = 3#32 := by bv_omega
      have hk1 : s + 1#32 ≤ 4#32 := by
        rcases hcase with rfl | rfl | rfl | rfl <;> decide
      have hk2 : g + 10#32 = (s + 1#32) * 10#32 := by
        rcases hcase with rfl | rfl | rfl | rfl <;> rw [hgs] <;> decide
      have hpull : Station.pull (Water_S := Water_S) (Tray_S := Tray_S) { water := w1, tray := t1, shots := s } = some ({ water := w2, tray := t2, shots := s + 1#32 }, 1#32) := by
        simp [Station.pull, hL, hR, h1, h2, hW2, hT2]
      rw [hpull] at hop
      have hme := (Prod.mk.inj (Option.some.inj hop)).1
      cases hme
      refine ⟨hWi, hTi, ?_⟩
      simp [hg2, h40, hk1, hk2]

theorem emptyTray_safe : ∀ (me : (Station Water_S Tray_S)), Station.Inv (Water_S := Water_S) (Tray_S := Tray_S) me → (Station.emptyTray (Water_S := Water_S) (Tray_S := Tray_S) me).isSome := by
  intro me h
  obtain ⟨w, t, s⟩ := me
  simp only [Station.Inv] at h
  obtain ⟨_, ht, _⟩ := h
  have hsafe := laws_Tray.empty_safe t ht
  simp only [Station.emptyTray]
  cases hE : (Tray.ABI.empty (S := Tray_S)) t with
  | none => simp [hE] at hsafe
  | some p => simp [hE]

theorem emptyTray_inv : ∀ (me : (Station Water_S Tray_S)) (me' : (Station Water_S Tray_S)) (r : Unit), Station.Inv (Water_S := Water_S) (Tray_S := Tray_S) me → Station.emptyTray (Water_S := Water_S) (Tray_S := Tray_S) me = some (me', r) → Station.Inv (Water_S := Water_S) (Tray_S := Tray_S) me' := by
  intro me me' r hinv hop
  obtain ⟨wm, tm, sm⟩ := me
  obtain ⟨wm', tm', sm'⟩ := me'
  obtain ⟨t2, ht2, ⟨⟨r3, hr3, hr30⟩, -⟩⟩ := (Tray.Laws.emptied_is_empty (S := Tray_S)).1 tm hinv.2.1
  have hT2 := Tray.Laws.empty_inv (S := Tray_S) tm t2 () hinv.2.1 ht2
  simp_all [Station.Inv, Station.emptyTray]
  <;> grind

theorem refill_safe : ∀ (me : (Station Water_S Tray_S)), Station.Inv (Water_S := Water_S) (Tray_S := Tray_S) me → (Station.refill (Water_S := Water_S) (Tray_S := Tray_S) me).isSome := by
  intro me h
  obtain ⟨f1, f2, f3⟩ := me
  simp only [Station.Inv] at h
  have hw := Water.Laws.fill_safe (S := Water_S) f1 h.1
  obtain ⟨⟨w', u⟩, hf⟩ := Option.isSome_iff_exists.mp hw
  simp [Station.refill, hf]

theorem refill_inv : ∀ (me : (Station Water_S Tray_S)) (me' : (Station Water_S Tray_S)) (r : Unit), Station.Inv (Water_S := Water_S) (Tray_S := Tray_S) me → Station.refill (Water_S := Water_S) (Tray_S := Tray_S) me = some (me', r) → Station.Inv (Water_S := Water_S) (Tray_S := Tray_S) me' := by
  intro me me' r h1 h2
  obtain ⟨w, t, s⟩ := me
  simp only [Station.Inv] at h1
  cases hf : (Water.ABI.fill (S := Water_S)) w with
  | none => simp [Station.refill, hf] at h2
  | some p =>
    obtain ⟨w2, u⟩ := p
    have hI := Water.Laws.fill_inv w w2 u h1.1 hf
    simp [Station.refill, hf] at h2
    subst_vars
    simp only [Station.Inv] at h1 ⊢
    simp_all

theorem pulled_safe : ∀ (me : (Station Water_S Tray_S)), Station.Inv (Water_S := Water_S) (Tray_S := Tray_S) me → (Station.pulled (Water_S := Water_S) (Tray_S := Tray_S) me).isSome := by
  intros; simp_all [Station.Inv, Station.raw, Station.new, Station.pull, Station.emptyTray, Station.refill, Station.pulled, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem pulled_same : ∀ (me : (Station Water_S Tray_S)) (me' : (Station Water_S Tray_S)) (r : BitVec 32), Station.pulled (Water_S := Water_S) (Tray_S := Tray_S) me = some (me', r) → me' = me := by
  intros; simp_all [Station.Inv, Station.raw, Station.new, Station.pull, Station.emptyTray, Station.refill, Station.pulled, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

end

/-- Everything owed, of every implementation of what it uses that keeps its laws. -/
theorem owed : Station.Owed :=
  fun Water_S _ _ Tray_S _ _ => { new_safe := new_safe (Water_S := Water_S) (Tray_S := Tray_S), new_inv := new_inv (Water_S := Water_S) (Tray_S := Tray_S), pull_safe := pull_safe (Water_S := Water_S) (Tray_S := Tray_S), pull_inv := pull_inv (Water_S := Water_S) (Tray_S := Tray_S), emptyTray_safe := emptyTray_safe (Water_S := Water_S) (Tray_S := Tray_S), emptyTray_inv := emptyTray_inv (Water_S := Water_S) (Tray_S := Tray_S), refill_safe := refill_safe (Water_S := Water_S) (Tray_S := Tray_S), refill_inv := refill_inv (Water_S := Water_S) (Tray_S := Tray_S), pulled_safe := pulled_safe (Water_S := Water_S) (Tray_S := Tray_S), pulled_same := pulled_same (Water_S := Water_S) (Tray_S := Tray_S) }

end Proof
end Station
