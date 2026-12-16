import MixOwed

/-! The proofs about Mix: a DRAFT by draft.py. Nothing here is trusted, and nothing here says
what is owed: that is `Mix.Owed`, generated from the class. Each statement was tried by the
automatic proofs; the four they left (ones_ends, ones_same, before_zero_ends, before_zero_same) were
proved by four Claude Haiku agents, one statement each, from draft.py's briefs (2026-12-16). -/

set_option maxHeartbeats 400000

namespace Mix
namespace Proof

theorem new_safe : Mix.new.isSome := by
  intros; simp_all [Mix.Inv, Mix.raw, Mix.new, Mix.flip, Mix.nonzero, Mix.little, Mix.ones.round1, Mix.ones.loop1, Mix.ones, Mix.before_zero.round1, Mix.before_zero.loop1, Mix.before_zero, Mix.top, Mix.widened, Mix.negative, Mix.down, Mix.truth, Mix.after, Mix.sum, Mix.get, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem new_inv : ∀ (me : Mix), Mix.new = some me → Mix.Inv me := by
  intros; simp_all [Mix.Inv, Mix.raw, Mix.new, Mix.flip, Mix.nonzero, Mix.little, Mix.ones.round1, Mix.ones.loop1, Mix.ones, Mix.before_zero.round1, Mix.before_zero.loop1, Mix.before_zero, Mix.top, Mix.widened, Mix.negative, Mix.down, Mix.truth, Mix.after, Mix.sum, Mix.get, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem flip_safe : ∀ (me : Mix) (x : BitVec 64), Mix.Inv me → (Mix.flip me x).isSome := by
  intros; simp_all [Mix.Inv, Mix.raw, Mix.new, Mix.flip, Mix.nonzero, Mix.little, Mix.ones.round1, Mix.ones.loop1, Mix.ones, Mix.before_zero.round1, Mix.before_zero.loop1, Mix.before_zero, Mix.top, Mix.widened, Mix.negative, Mix.down, Mix.truth, Mix.after, Mix.sum, Mix.get, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem flip_inv : ∀ (me : Mix) (x : BitVec 64) (me' : Mix) (r : BitVec 64), Mix.Inv me → Mix.flip me x = some (me', r) → Mix.Inv me' := by
  intros; simp_all [Mix.Inv, Mix.raw, Mix.new, Mix.flip, Mix.nonzero, Mix.little, Mix.ones.round1, Mix.ones.loop1, Mix.ones, Mix.before_zero.round1, Mix.before_zero.loop1, Mix.before_zero, Mix.top, Mix.widened, Mix.negative, Mix.down, Mix.truth, Mix.after, Mix.sum, Mix.get, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem nonzero_safe : ∀ (me : Mix) (x : BitVec 32), Mix.Inv me → (Mix.nonzero me x).isSome := by
  intros; simp_all [Mix.Inv, Mix.raw, Mix.new, Mix.flip, Mix.nonzero, Mix.little, Mix.ones.round1, Mix.ones.loop1, Mix.ones, Mix.before_zero.round1, Mix.before_zero.loop1, Mix.before_zero, Mix.top, Mix.widened, Mix.negative, Mix.down, Mix.truth, Mix.after, Mix.sum, Mix.get, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem nonzero_same : ∀ (me : Mix) (x : BitVec 32) (me' : Mix) (r : BitVec 8), Mix.nonzero me x = some (me', r) → me' = me := by
  intros; simp_all [Mix.Inv, Mix.raw, Mix.new, Mix.flip, Mix.nonzero, Mix.little, Mix.ones.round1, Mix.ones.loop1, Mix.ones, Mix.before_zero.round1, Mix.before_zero.loop1, Mix.before_zero, Mix.top, Mix.widened, Mix.negative, Mix.down, Mix.truth, Mix.after, Mix.sum, Mix.get, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem little_safe : ∀ (me : Mix) (x : BitVec 64), Mix.Inv me → (Mix.little me x).isSome := by
  intros; simp_all [Mix.Inv, Mix.raw, Mix.new, Mix.flip, Mix.nonzero, Mix.little, Mix.ones.round1, Mix.ones.loop1, Mix.ones, Mix.before_zero.round1, Mix.before_zero.loop1, Mix.before_zero, Mix.top, Mix.widened, Mix.negative, Mix.down, Mix.truth, Mix.after, Mix.sum, Mix.get, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem little_same : ∀ (me : Mix) (x : BitVec 64) (me' : Mix) (r : BitVec 64), Mix.little me x = some (me', r) → me' = me := by
  intros; simp_all [Mix.Inv, Mix.raw, Mix.new, Mix.flip, Mix.nonzero, Mix.little, Mix.ones.round1, Mix.ones.loop1, Mix.ones, Mix.before_zero.round1, Mix.before_zero.loop1, Mix.before_zero, Mix.top, Mix.widened, Mix.negative, Mix.down, Mix.truth, Mix.after, Mix.sum, Mix.get, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem ones_ends : ∀ (me : Mix) (x : BitVec 64), Mix.Inv me → ∃ (fuel : Nat), (Mix.ones fuel me x).isSome := by
  intro me x _
  have step : ∀ (n i : BitVec 64), i < 16#64 → Mix.ones.round1 17 me x n i =
      some (.next ((if (x >>> i.toNat) &&& 1#64 = 1#64 then n + 1#64 else n), i + 1#64)) := by
    intro n i h
    have hi : i.toNat < 64 := by bv_omega
    simp [Mix.ones.round1, Prooc.shr_of_lt x hi, h]
    split <;> simp
  have stop : ∀ (n i : BitVec 64), ¬ i < 16#64 → Mix.ones.round1 17 me x n i = some (.done (n, i)) := by
    intro n i h
    simp [Mix.ones.round1, h]
  have hround : ∀ s : BitVec 64 × BitVec 64, s.2.toNat ≤ 16 →
      (∃ s', Mix.ones.round1 17 me x s.1 s.2 = some (.next s') ∧ s'.2.toNat ≤ 16 ∧
        16 - s'.2.toNat < 16 - s.2.toNat) ∨
      (∃ s', Mix.ones.round1 17 me x s.1 s.2 = some (.done s') ∧ True) := by
    rintro ⟨n, i⟩ hp
    dsimp only at hp
    by_cases h : i < 16#64
    · left
      refine ⟨((if (x >>> i.toNat) &&& 1#64 = 1#64 then n + 1#64 else n), i + 1#64), step n i h, ?_, ?_⟩
      · dsimp only
        bv_omega
      · dsimp only
        bv_omega
    · right
      exact ⟨(n, i), stop n i h, trivial⟩
  have main := Prooc.done_within (σ := BitVec 64 × BitVec 64) (ρ := Mix × BitVec 64)
    (fun s => Mix.ones.round1 17 me x s.1 s.2) (fun left s => Mix.ones.loop1 17 left me x s.1 s.2)
    (fun left s => by
      obtain ⟨n, i⟩ := s
      rw [Mix.ones.loop1]
      cases Mix.ones.round1 17 me x n i with
      | none => rfl
      | some r =>
        cases r with
        | next p => obtain ⟨n', i'⟩ := p; rfl
        | done p => rfl
        | ret p => rfl) (fun s => 16 - s.2.toNat) (fun s => s.2.toNat ≤ 16) (fun _ => True)
    hround 17 (0#64, 0#64) (by simp) (by simp)
  obtain ⟨⟨n, i⟩, hs, -⟩ := main
  refine ⟨17, ?_⟩
  simp only at hs
  unfold Mix.ones
  simp [hs]

theorem ones_same : ∀ (fuel : Nat) (me : Mix) (x : BitVec 64) (me' : Mix) (r : BitVec 64), Mix.ones fuel me x = some (me', r) → me' = me := by
  intro fuel me x me' r h
  -- a round never returns: only the loop's done or next
  have hround : ∀ n i r', Mix.ones.round1 fuel me x n i ≠ some (.ret r') := by
    intro n i r' h
    simp only [Mix.ones.round1] at h
    split at h
    · simp at h
    · cases hs : Prooc.shr x i.toNat with
      | none => simp [hs] at h
      | some v => simp [hs] at h; split at h <;> simp_all
  have hloop : ∀ left n i r', Mix.ones.loop1 fuel left me x n i ≠ some (.ret r') := by
    intro left
    induction left with
    | zero => intro n i r' h; simp [Mix.ones.loop1] at h
    | succ left ih =>
      intro n i r' h
      simp only [Mix.ones.loop1] at h
      cases hr : Mix.ones.round1 fuel me x n i with
      | none => simp [hr] at h
      | some st =>
        cases st with
        | ret s => exact hround n i s hr
        | done s => simp [hr] at h
        | next s =>
          obtain ⟨n2, i2⟩ := s
          simp only [hr] at h
          exact ih n2 i2 r' h
  simp only [Mix.ones] at h
  cases hl : Mix.ones.loop1 fuel fuel me x 0#64 0#64 with
  | none => simp [hl] at h
  | some st =>
    cases st with
    | ret s => exact absurd hl (hloop fuel 0#64 0#64 s)
    | done s => obtain ⟨n2, i2⟩ := s; simp [hl] at h; exact h.1.symm
    | next s => obtain ⟨n2, i2⟩ := s; simp [hl] at h; exact h.1.symm

theorem before_zero_ends : ∀ (me : Mix) (data : Prooc.Bytes), Mix.Inv me → ∃ (fuel : Nat), (Mix.before_zero fuel me data).isSome := by
  intro me data _
  -- Each round either stops or moves i one byte on, so the loop is done within size + 1 rounds.
  have key : ∀ (fuel left : Nat) (seen i : BitVec 64), data.bytes.size - i.toNat < left →
      (Mix.before_zero.loop1 fuel left me data seen i).isSome := by
    intro fuel left
    induction left with
    | zero => intro seen i h; omega
    | succ left ih =>
      intro seen i h
      have hlt : (i < Prooc.Bytes.size data) ↔ i.toNat < data.bytes.size := by
        simp [BitVec.lt_def, Prooc.Bytes.size_toNat]
      by_cases hi : i.toNat < data.bytes.size
      · have hs := data.small
        have hi' : i < Prooc.Bytes.size data := hlt.mpr hi
        have hr : data.read i.toNat = some (data.byte i.toNat) := Prooc.Bytes.read_of_lt data hi
        have hinc : (i + 1#64).toNat = i.toNat + 1 := by bv_omega
        have hn : data.bytes.size - (i + 1#64).toNat < left := by
          rw [hinc]; omega
        by_cases h1 : (data.byte i.toNat).setWidth 32 = 255#32
        · simpa [Mix.before_zero.loop1, Mix.before_zero.round1, hi', hr, h1] using ih seen (i + 1#64) hn
        by_cases h0 : (data.byte i.toNat).setWidth 32 = 0#32
        · simp [Mix.before_zero.loop1, Mix.before_zero.round1, hi', hr, h1, h0]
        · simpa [Mix.before_zero.loop1, Mix.before_zero.round1, hi', hr, h1, h0] using ih (seen + 1#64) (i + 1#64) hn
      · simp [Mix.before_zero.loop1, Mix.before_zero.round1, hlt, hi]
  refine ⟨data.bytes.size + 1, ?_⟩
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (key (data.bytes.size + 1) (data.bytes.size + 1) 0#64 0#64 (by simp))
  cases r with
  | next s => obtain ⟨seen, i⟩ := s; simp [Mix.before_zero, hr]
  | done s => obtain ⟨seen, i⟩ := s; simp [Mix.before_zero, hr]
  | ret x => obtain ⟨m, r'⟩ := x; simp [Mix.before_zero, hr]

theorem before_zero_same : ∀ (fuel : Nat) (me : Mix) (data : Prooc.Bytes) (me' : Mix) (r : BitVec 64), Mix.before_zero fuel me data = some (me', r) → me' = me := by
  intro fuel me data me' r h
  -- a round says `next` or `done`, never `ret`: so the loop never returns, and only `me` comes back
  have hr : ∀ seen i q, Mix.before_zero.round1 fuel me data seen i ≠ some (.ret q) := by
    intro seen i q h
    simp only [Mix.before_zero.round1] at h
    repeat' split at h
    all_goals (rcases hb : Prooc.Bytes.read data i.toNat with _ | b <;> simp [hb] at h)
    all_goals (repeat' split at h)
    all_goals simp_all
  have hl : ∀ left seen i q, Mix.before_zero.loop1 fuel left me data seen i ≠ some (.ret q) := by
    intro left
    induction left with
    | zero => intro seen i q; simp [Mix.before_zero.loop1]
    | succ left ih =>
      intro seen i q h
      unfold Mix.before_zero.loop1 at h
      generalize hx : Mix.before_zero.round1 fuel me data seen i = x at h
      rcases x with _ | s
      · simp at h
      · cases s with
        | next p => obtain ⟨s', i'⟩ := p; simp at h; exact ih s' i' q h
        | done p => simp at h
        | ret q' => exact hr seen i q' hx
  unfold Mix.before_zero at h
  rcases hx : Mix.before_zero.loop1 fuel fuel me data 0#64 0#64 with _ | s
  · simp [hx] at h
  · cases s with
    | next p => obtain ⟨s', i'⟩ := p; simp [hx] at h; exact h.1.symm
    | done p => obtain ⟨s', i'⟩ := p; simp [hx] at h; exact h.1.symm
    | ret q' => exact (hl _ _ _ _ hx).elim

theorem top_safe : ∀ (me : Mix) (x : BitVec 32), Mix.Inv me → (Mix.top me x).isSome := by
  intros; simp_all [Mix.Inv, Mix.raw, Mix.new, Mix.flip, Mix.nonzero, Mix.little, Mix.ones.round1, Mix.ones.loop1, Mix.ones, Mix.before_zero.round1, Mix.before_zero.loop1, Mix.before_zero, Mix.top, Mix.widened, Mix.negative, Mix.down, Mix.truth, Mix.after, Mix.sum, Mix.get, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem top_same : ∀ (me : Mix) (x : BitVec 32) (me' : Mix) (r : BitVec 32), Mix.top me x = some (me', r) → me' = me := by
  intros; simp_all [Mix.Inv, Mix.raw, Mix.new, Mix.flip, Mix.nonzero, Mix.little, Mix.ones.round1, Mix.ones.loop1, Mix.ones, Mix.before_zero.round1, Mix.before_zero.loop1, Mix.before_zero, Mix.top, Mix.widened, Mix.negative, Mix.down, Mix.truth, Mix.after, Mix.sum, Mix.get, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem widened_safe : ∀ (me : Mix) (x : BitVec 32), Mix.Inv me → (Mix.widened me x).isSome := by
  intros; simp_all [Mix.Inv, Mix.raw, Mix.new, Mix.flip, Mix.nonzero, Mix.little, Mix.ones.round1, Mix.ones.loop1, Mix.ones, Mix.before_zero.round1, Mix.before_zero.loop1, Mix.before_zero, Mix.top, Mix.widened, Mix.negative, Mix.down, Mix.truth, Mix.after, Mix.sum, Mix.get, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem widened_same : ∀ (me : Mix) (x : BitVec 32) (me' : Mix) (r : BitVec 64), Mix.widened me x = some (me', r) → me' = me := by
  intros; simp_all [Mix.Inv, Mix.raw, Mix.new, Mix.flip, Mix.nonzero, Mix.little, Mix.ones.round1, Mix.ones.loop1, Mix.ones, Mix.before_zero.round1, Mix.before_zero.loop1, Mix.before_zero, Mix.top, Mix.widened, Mix.negative, Mix.down, Mix.truth, Mix.after, Mix.sum, Mix.get, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem negative_safe : ∀ (me : Mix) (x : BitVec 32), Mix.Inv me → (Mix.negative me x).isSome := by
  intros; simp_all [Mix.Inv, Mix.raw, Mix.new, Mix.flip, Mix.nonzero, Mix.little, Mix.ones.round1, Mix.ones.loop1, Mix.ones, Mix.before_zero.round1, Mix.before_zero.loop1, Mix.before_zero, Mix.top, Mix.widened, Mix.negative, Mix.down, Mix.truth, Mix.after, Mix.sum, Mix.get, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem negative_same : ∀ (me : Mix) (x : BitVec 32) (me' : Mix) (r : BitVec 8), Mix.negative me x = some (me', r) → me' = me := by
  intros; simp_all [Mix.Inv, Mix.raw, Mix.new, Mix.flip, Mix.nonzero, Mix.little, Mix.ones.round1, Mix.ones.loop1, Mix.ones, Mix.before_zero.round1, Mix.before_zero.loop1, Mix.before_zero, Mix.top, Mix.widened, Mix.negative, Mix.down, Mix.truth, Mix.after, Mix.sum, Mix.get, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem down_safe : ∀ (me : Mix) (x : BitVec 32), Mix.Inv me → (Mix.down me x).isSome := by
  intros; simp_all [Mix.Inv, Mix.raw, Mix.new, Mix.flip, Mix.nonzero, Mix.little, Mix.ones.round1, Mix.ones.loop1, Mix.ones, Mix.before_zero.round1, Mix.before_zero.loop1, Mix.before_zero, Mix.top, Mix.widened, Mix.negative, Mix.down, Mix.truth, Mix.after, Mix.sum, Mix.get, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem down_same : ∀ (me : Mix) (x : BitVec 32) (me' : Mix) (r : BitVec 32), Mix.down me x = some (me', r) → me' = me := by
  intros; simp_all [Mix.Inv, Mix.raw, Mix.new, Mix.flip, Mix.nonzero, Mix.little, Mix.ones.round1, Mix.ones.loop1, Mix.ones, Mix.before_zero.round1, Mix.before_zero.loop1, Mix.before_zero, Mix.top, Mix.widened, Mix.negative, Mix.down, Mix.truth, Mix.after, Mix.sum, Mix.get, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem truth_safe : ∀ (me : Mix) (x : BitVec 32), Mix.Inv me → (Mix.truth me x).isSome := by
  intros; simp_all [Mix.Inv, Mix.raw, Mix.new, Mix.flip, Mix.nonzero, Mix.little, Mix.ones.round1, Mix.ones.loop1, Mix.ones, Mix.before_zero.round1, Mix.before_zero.loop1, Mix.before_zero, Mix.top, Mix.widened, Mix.negative, Mix.down, Mix.truth, Mix.after, Mix.sum, Mix.get, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem truth_same : ∀ (me : Mix) (x : BitVec 32) (me' : Mix) (r : BitVec 32), Mix.truth me x = some (me', r) → me' = me := by
  intros; simp_all [Mix.Inv, Mix.raw, Mix.new, Mix.flip, Mix.nonzero, Mix.little, Mix.ones.round1, Mix.ones.loop1, Mix.ones, Mix.before_zero.round1, Mix.before_zero.loop1, Mix.before_zero, Mix.top, Mix.widened, Mix.negative, Mix.down, Mix.truth, Mix.after, Mix.sum, Mix.get, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem after_safe : ∀ (me : Mix) (x : BitVec 32), Mix.Inv me → (Mix.after me x).isSome := by
  intros; simp_all [Mix.Inv, Mix.raw, Mix.new, Mix.flip, Mix.nonzero, Mix.little, Mix.ones.round1, Mix.ones.loop1, Mix.ones, Mix.before_zero.round1, Mix.before_zero.loop1, Mix.before_zero, Mix.top, Mix.widened, Mix.negative, Mix.down, Mix.truth, Mix.after, Mix.sum, Mix.get, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem after_same : ∀ (me : Mix) (x : BitVec 32) (me' : Mix) (r : BitVec 32), Mix.after me x = some (me', r) → me' = me := by
  intros; simp_all [Mix.Inv, Mix.raw, Mix.new, Mix.flip, Mix.nonzero, Mix.little, Mix.ones.round1, Mix.ones.loop1, Mix.ones, Mix.before_zero.round1, Mix.before_zero.loop1, Mix.before_zero, Mix.top, Mix.widened, Mix.negative, Mix.down, Mix.truth, Mix.after, Mix.sum, Mix.get, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem sum_safe : ∀ (me : Mix) (x : BitVec 32) (y : BitVec 32), Mix.Inv me → (Mix.sum me x y).isSome := by
  intros; simp_all [Mix.Inv, Mix.raw, Mix.new, Mix.flip, Mix.nonzero, Mix.little, Mix.ones.round1, Mix.ones.loop1, Mix.ones, Mix.before_zero.round1, Mix.before_zero.loop1, Mix.before_zero, Mix.top, Mix.widened, Mix.negative, Mix.down, Mix.truth, Mix.after, Mix.sum, Mix.get, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem sum_same : ∀ (me : Mix) (x : BitVec 32) (y : BitVec 32) (me' : Mix) (r : BitVec 32), Mix.sum me x y = some (me', r) → me' = me := by
  intros; simp_all [Mix.Inv, Mix.raw, Mix.new, Mix.flip, Mix.nonzero, Mix.little, Mix.ones.round1, Mix.ones.loop1, Mix.ones, Mix.before_zero.round1, Mix.before_zero.loop1, Mix.before_zero, Mix.top, Mix.widened, Mix.negative, Mix.down, Mix.truth, Mix.after, Mix.sum, Mix.get, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem get_safe : ∀ (me : Mix), Mix.Inv me → (Mix.get me).isSome := by
  intros; simp_all [Mix.Inv, Mix.raw, Mix.new, Mix.flip, Mix.nonzero, Mix.little, Mix.ones.round1, Mix.ones.loop1, Mix.ones, Mix.before_zero.round1, Mix.before_zero.loop1, Mix.before_zero, Mix.top, Mix.widened, Mix.negative, Mix.down, Mix.truth, Mix.after, Mix.sum, Mix.get, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem get_same : ∀ (me : Mix) (me' : Mix) (r : BitVec 64), Mix.get me = some (me', r) → me' = me := by
  intros; simp_all [Mix.Inv, Mix.raw, Mix.new, Mix.flip, Mix.nonzero, Mix.little, Mix.ones.round1, Mix.ones.loop1, Mix.ones, Mix.before_zero.round1, Mix.before_zero.loop1, Mix.before_zero, Mix.top, Mix.widened, Mix.negative, Mix.down, Mix.truth, Mix.after, Mix.sum, Mix.get, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

/-- Everything owed. -/
theorem owed : Mix.Owed :=
  { new_safe, new_inv, flip_safe, flip_inv, nonzero_safe, nonzero_same, little_safe, little_same, ones_ends, ones_same, before_zero_ends, before_zero_same, top_safe, top_same, widened_safe, widened_same, negative_safe, negative_same, down_safe, down_same, truth_safe, truth_same, after_safe, after_same, sum_safe, sum_same, get_safe, get_same }

end Proof
end Mix
