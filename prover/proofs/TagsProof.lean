import TagsOwed

/-! The proofs about Tags: a DRAFT by draft.py. Nothing here is trusted, and nothing here says
what is owed: that is `Tags.Owed`, generated from the class. Each statement was tried by the
automatic proofs; a statement they did not close is `sorry`, marked LEFT, which the audit refuses. -/

set_option maxHeartbeats 400000

namespace Tags
namespace Proof

theorem new_safe : Tags.new.isSome := by
  intros; simp_all [Pass.raw, Pass.new, Open.raw, Open.new, Hold.raw, Hold.new, Close.raw, Close.new, Pass.opens, Pass.holds, Pass.closes, Pass.ch, Open.opens, Open.holds, Open.closes, Open.ch, Hold.holds, Hold.ch, Hold.opens, Hold.closes, Close.closes, Close.opens, Close.holds, Close.ch, Deed.opens, Deed.holds, Deed.closes, Deed.ch, Outside.raw, Outside.new, Inside.raw, Inside.new, Outside.rule, Inside.rule, Mode.rule, Tags.Inv, Tags.raw, Tags.new, Tags.take.block1, Tags.take.block2, Tags.take, Tags.size, Tags.«at», Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem new_inv : ∀ (me : Tags), Tags.new = some me → Tags.Inv me := by
  intros; simp_all [Pass.raw, Pass.new, Open.raw, Open.new, Hold.raw, Hold.new, Close.raw, Close.new, Pass.opens, Pass.holds, Pass.closes, Pass.ch, Open.opens, Open.holds, Open.closes, Open.ch, Hold.holds, Hold.ch, Hold.opens, Hold.closes, Close.closes, Close.opens, Close.holds, Close.ch, Deed.opens, Deed.holds, Deed.closes, Deed.ch, Outside.raw, Outside.new, Inside.raw, Inside.new, Outside.rule, Inside.rule, Mode.rule, Tags.Inv, Tags.raw, Tags.new, Tags.take.block1, Tags.take.block2, Tags.take, Tags.size, Tags.«at», Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem take_safe : ∀ (me : Tags) (c : BitVec 32), Tags.Inv me → (Tags.take me c).isSome := by
  intro me c h
  clear h
  -- A nonempty tag (by its 64-bit length) has an element to drop: the drop of `take`'s block is guarded.
  have hpos : ∀ l : List (BitVec 32), BitVec.ofNat 64 l.length > 0#64 → 1 ≤ l.length := by
    intro l hl
    rcases Nat.eq_zero_or_pos l.length with h0 | h0
    · rw [h0] at hl
      exact absurd hl (by decide)
    · omega
  -- Each step that can fail is `some` on every value: the rule of each mode, and each method of a deed.
  have hM : ∀ m : Mode, ∃ d, Mode.rule m c = some d := by
    intro m
    cases m with
    | Outside s =>
      simp only [Mode.rule, Outside.rule]
      split <;> exact ⟨_, rfl⟩
    | Inside s =>
      simp only [Mode.rule, Inside.rule]
      repeat' split
      all_goals exact ⟨_, rfl⟩
  have hO : ∀ d : Deed, ∃ x, Deed.opens d = some x := by
    intro d; cases d <;> exact ⟨_, rfl⟩
  have hH : ∀ d : Deed, ∃ x, Deed.holds d = some x := by
    intro d; cases d <;> exact ⟨_, rfl⟩
  have hC : ∀ d : Deed, ∃ x, Deed.closes d = some x := by
    intro d; cases d <;> exact ⟨_, rfl⟩
  have hCh : ∀ d : Deed, ∃ x, Deed.ch d = some x := by
    intro d; cases d <;> exact ⟨_, rfl⟩
  -- The head of a tag whose 64-bit length is nonzero (the guard `take` tests) is an element.
  have hhead : ∀ l : List (BitVec 32), 0 < l.length % 18446744073709551616 → ∃ x, l[0]? = some x := by
    intro l hl
    cases l with
    | nil => simp at hl
    | cons x xs => exact ⟨x, rfl⟩
  obtain ⟨mode, tag, last⟩ := me
  obtain ⟨d, hd⟩ := hM mode
  obtain ⟨xo, ho⟩ := hO d
  obtain ⟨xh, hh⟩ := hH d
  obtain ⟨xc, hc⟩ := hC d
  obtain ⟨xv, hv⟩ := hCh d
  unfold Tags.take
  dsimp only
  simp only [hd, ho, hh, hc, hv, Option.bind]
  repeat' split
  all_goals simp_all [Tags.take.block1, Tags.take.block2, Prooc.dropFrom, Inside.new, Inside.raw, Outside.new, Outside.raw, Open.new, Open.raw, Close.new, Close.raw, Pass.new, Pass.raw, Hold.new, Hold.raw]
  all_goals (repeat' split)
  all_goals (try simp_all [Tags.take.block1, Tags.take.block2, Prooc.dropFrom, Inside.new, Inside.raw, Outside.new, Outside.raw, Open.new, Open.raw, Close.new, Close.raw, Pass.new, Pass.raw, Hold.new, Hold.raw])
  all_goals (try (obtain ⟨x, hx⟩ := hhead _ ‹0 < _›; simp [hx]))
  all_goals (try omega)
  all_goals (try simp_all)
  all_goals (try (repeat' split))
  all_goals (try simp_all)
  all_goals (try rfl)

theorem take_inv : ∀ (me : Tags) (c : BitVec 32) (me' : Tags) (r : Unit), Tags.Inv me → Tags.take me c = some (me', r) → Tags.Inv me' := by
  intro me c me' r hinv htake
  simp only [Tags.Inv] at hinv ⊢
  obtain ⟨mode, tag, last⟩ := me
  obtain ⟨hlen, hlast, htag, hlastv⟩ := hinv
  cases mode <;> by_cases h93 : c = 93#32 <;> by_cases h91 : c = 91#32 <;>
    by_cases h32 : BitVec.slt c 32#32 = true <;>
    simp only [Tags.take, Tags.take.block1, Tags.take.block2] at htake <;>
    simp [Pass.raw, Pass.new, Open.raw, Open.new, Hold.raw, Hold.new, Close.raw, Close.new, Pass.opens, Pass.holds, Pass.closes, Pass.ch, Open.opens, Open.holds, Open.closes, Open.ch, Hold.holds, Hold.ch, Hold.opens, Hold.closes, Close.closes, Close.opens, Close.holds, Close.ch, Deed.opens, Deed.holds, Deed.closes, Deed.ch, Outside.raw, Outside.new, Inside.raw, Inside.new, Outside.rule, Inside.rule, Mode.rule, Prooc.dropFrom, BitVec.lt_def, BitVec.le_def, h93, h91, h32] at htake <;> (try simp only [Option.bind] at htake) <;> (repeat' split at *) <;> (try simp at *) <;> (try split at *) <;> (try simp at *) <;> (try split at *) <;> (try simp at *) <;> (try subst htake) <;> subst_vars <;> simp_all [List.mem_of_mem_tail, List.length_tail] <;> grind

theorem size_safe : ∀ (me : Tags), Tags.Inv me → (Tags.size me).isSome := by
  intros; simp_all [Pass.raw, Pass.new, Open.raw, Open.new, Hold.raw, Hold.new, Close.raw, Close.new, Pass.opens, Pass.holds, Pass.closes, Pass.ch, Open.opens, Open.holds, Open.closes, Open.ch, Hold.holds, Hold.ch, Hold.opens, Hold.closes, Close.closes, Close.opens, Close.holds, Close.ch, Deed.opens, Deed.holds, Deed.closes, Deed.ch, Outside.raw, Outside.new, Inside.raw, Inside.new, Outside.rule, Inside.rule, Mode.rule, Tags.Inv, Tags.raw, Tags.new, Tags.take.block1, Tags.take.block2, Tags.take, Tags.size, Tags.«at», Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem size_same : ∀ (me : Tags) (me' : Tags) (r : BitVec 64), Tags.size me = some (me', r) → me' = me := by
  intros; simp_all [Pass.raw, Pass.new, Open.raw, Open.new, Hold.raw, Hold.new, Close.raw, Close.new, Pass.opens, Pass.holds, Pass.closes, Pass.ch, Open.opens, Open.holds, Open.closes, Open.ch, Hold.holds, Hold.ch, Hold.opens, Hold.closes, Close.closes, Close.opens, Close.holds, Close.ch, Deed.opens, Deed.holds, Deed.closes, Deed.ch, Outside.raw, Outside.new, Inside.raw, Inside.new, Outside.rule, Inside.rule, Mode.rule, Tags.Inv, Tags.raw, Tags.new, Tags.take.block1, Tags.take.block2, Tags.take, Tags.size, Tags.«at», Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem at_safe : ∀ (me : Tags) (i : BitVec 64), Tags.Inv me → (Tags.«at» me i).isSome := by
  intros; simp_all [Pass.raw, Pass.new, Open.raw, Open.new, Hold.raw, Hold.new, Close.raw, Close.new, Pass.opens, Pass.holds, Pass.closes, Pass.ch, Open.opens, Open.holds, Open.closes, Open.ch, Hold.holds, Hold.ch, Hold.opens, Hold.closes, Close.closes, Close.opens, Close.holds, Close.ch, Deed.opens, Deed.holds, Deed.closes, Deed.ch, Outside.raw, Outside.new, Inside.raw, Inside.new, Outside.rule, Inside.rule, Mode.rule, Tags.Inv, Tags.raw, Tags.new, Tags.take.block1, Tags.take.block2, Tags.take, Tags.size, Tags.«at», Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem at_same : ∀ (me : Tags) (i : BitVec 64) (me' : Tags) (r : BitVec 32), Tags.«at» me i = some (me', r) → me' = me := by
  intros; simp_all [Pass.raw, Pass.new, Open.raw, Open.new, Hold.raw, Hold.new, Close.raw, Close.new, Pass.opens, Pass.holds, Pass.closes, Pass.ch, Open.opens, Open.holds, Open.closes, Open.ch, Hold.holds, Hold.ch, Hold.opens, Hold.closes, Close.closes, Close.opens, Close.holds, Close.ch, Deed.opens, Deed.holds, Deed.closes, Deed.ch, Outside.raw, Outside.new, Inside.raw, Inside.new, Outside.rule, Inside.rule, Mode.rule, Tags.Inv, Tags.raw, Tags.new, Tags.take.block1, Tags.take.block2, Tags.take, Tags.size, Tags.«at», Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

/-- Everything owed. -/
theorem owed : Tags.Owed :=
  { new_safe, new_inv, take_safe, take_inv, size_safe, size_same, at_safe, at_same }

end Proof
end Tags
