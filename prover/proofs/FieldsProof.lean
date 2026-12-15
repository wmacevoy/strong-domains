import FieldsOwed

/-! The proofs about Fields: a DRAFT by draft.py. Nothing here is trusted, and nothing here says
what is owed: that is `Fields.Owed`, generated from the class. Each statement was tried by the
automatic proofs; a statement they did not close is `sorry`, marked LEFT, which the audit refuses. -/

set_option maxHeartbeats 400000

namespace Fields
namespace Proof

theorem new_safe : Fields.new.isSome := by
  intros; simp_all [Fields.Inv, Fields.raw, Fields.new, Fields.has, Fields.size, Fields.put, Fields.put_fragment, Fields.write, Fields.reads, Fields.word, Fields.fragment, Fields.read, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem new_inv : ∀ (me : Fields), Fields.new = some me → Fields.Inv me := by
  intros; simp_all [Fields.Inv, Fields.raw, Fields.new, Fields.has, Fields.size, Fields.put, Fields.put_fragment, Fields.write, Fields.reads, Fields.word, Fields.fragment, Fields.read, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem has_safe : ∀ (me : Fields) (p : Network.Term), Fields.Inv me → (Fields.has me p).isSome := by
  intros; simp_all [Fields.Inv, Fields.raw, Fields.new, Fields.has, Fields.size, Fields.put, Fields.put_fragment, Fields.write, Fields.reads, Fields.word, Fields.fragment, Fields.read, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem has_same : ∀ (me : Fields) (p : Network.Term) (me' : Fields) (r : BitVec 8), Fields.has me p = some (me', r) → me' = me := by
  intros; simp_all [Fields.Inv, Fields.raw, Fields.new, Fields.has, Fields.size, Fields.put, Fields.put_fragment, Fields.write, Fields.reads, Fields.word, Fields.fragment, Fields.read, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem size_safe : ∀ (me : Fields) (p : Network.Term), Fields.Inv me → (Fields.size me p).isSome := by
  intros; simp_all [Fields.Inv, Fields.raw, Fields.new, Fields.has, Fields.size, Fields.put, Fields.put_fragment, Fields.write, Fields.reads, Fields.word, Fields.fragment, Fields.read, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem size_same : ∀ (me : Fields) (p : Network.Term) (me' : Fields) (r : BitVec 64), Fields.size me p = some (me', r) → me' = me := by
  intros; simp_all [Fields.Inv, Fields.raw, Fields.new, Fields.has, Fields.size, Fields.put, Fields.put_fragment, Fields.write, Fields.reads, Fields.word, Fields.fragment, Fields.read, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem put_safe : ∀ (me : Fields) (out : Prooc.Bytes) (i : BitVec 64) (v : BitVec 64), Fields.Inv me → (Fields.put me out i v).isSome := by
  intros; (try simp (disch := omega) [Fields.Inv, Fields.raw, Fields.new, Fields.has, Fields.size, Fields.put, Fields.put_fragment, Fields.write, Fields.reads, Fields.word, Fields.fragment, Fields.read, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.Bytes.read_of_lt] at *) <;> (try split) <;> (try split at *) <;> (try simp (disch := omega) [Fields.Inv, Fields.raw, Fields.new, Fields.has, Fields.size, Fields.put, Fields.put_fragment, Fields.write, Fields.reads, Fields.word, Fields.fragment, Fields.read, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.Bytes.read_of_lt] at *) <;> (try split) <;> (try split at *) <;> (try simp (disch := omega) [Fields.Inv, Fields.raw, Fields.new, Fields.has, Fields.size, Fields.put, Fields.put_fragment, Fields.write, Fields.reads, Fields.word, Fields.fragment, Fields.read, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.Bytes.read_of_lt] at *) <;> (try split) <;> (try split at *) <;> (try simp_all [Fields.Inv, Fields.raw, Fields.new, Fields.has, Fields.size, Fields.put, Fields.put_fragment, Fields.write, Fields.reads, Fields.word, Fields.fragment, Fields.read, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def]) <;> grind [Prooc.Bytes.size_toNat]

theorem put_same : ∀ (me : Fields) (out : Prooc.Bytes) (i : BitVec 64) (v : BitVec 64) (me' : Fields) (r : Unit × Prooc.Bytes), Fields.put me out i v = some (me', r) → me' = me := by
  intros; simp_all [Fields.Inv, Fields.raw, Fields.new, Fields.has, Fields.size, Fields.put, Fields.put_fragment, Fields.write, Fields.reads, Fields.word, Fields.fragment, Fields.read, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem put_fragment_safe : ∀ (me : Fields) (out : Prooc.Bytes) (k : BitVec 64), Fields.Inv me → (Fields.put_fragment me out k).isSome := by
  intro me out k _
  unfold Fields.put_fragment
  dsimp only
  repeat' split
  all_goals (try simp_all [Prooc.Bytes.size_eq, Prooc.Bytes.write])
  all_goals (try omega)

theorem put_fragment_same : ∀ (me : Fields) (out : Prooc.Bytes) (k : BitVec 64) (me' : Fields) (r : Unit × Prooc.Bytes), Fields.put_fragment me out k = some (me', r) → me' = me := by
  intros; simp_all [Fields.Inv, Fields.raw, Fields.new, Fields.has, Fields.size, Fields.put, Fields.put_fragment, Fields.write, Fields.reads, Fields.word, Fields.fragment, Fields.read, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem write_safe : ∀ (me : Fields) (p : Network.Term) (out : Prooc.Bytes), Fields.Inv me → (Fields.write me p out).isSome := by
  intro me p out h
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (has_safe me p h)
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (size_safe me p h)
  unfold Fields.write
  dsimp only
  rw [ha, hb]
  simp only [bind, Option.bind]
  split
  · rename_i heq
    revert heq
    repeat' split
    all_goals (try cases ‹Bool›)
    all_goals simp_all
  · obtain ⟨⟨me1, u1, out1⟩, h1⟩ := Option.isSome_iff_exists.mp (put_safe me out 0#64 (Network.Ops.number (Network.Ops.first p)) h)
    rw [h1]
    simp only [bind, Option.bind]
    obtain ⟨⟨me2, u2, out2⟩, h2⟩ := Option.isSome_iff_exists.mp (put_safe me out1 8#64 (Network.Ops.number (Network.Ops.first (Network.Ops.second p))) h)
    rw [h2]
    simp only [bind, Option.bind]
    obtain ⟨⟨me3, u3, out3⟩, h3⟩ := Option.isSome_iff_exists.mp (put_fragment_safe me out2 (Network.Ops.secret_number (Network.Ops.second (Network.Ops.second p))) h)
    rw [h3]
    simp only [bind, Option.bind]
    split <;> rfl

theorem write_same : ∀ (me : Fields) (p : Network.Term) (out : Prooc.Bytes) (me' : Fields) (r : Unit × Prooc.Bytes), Fields.write me p out = some (me', r) → me' = me := by
  intro me p out me' r h
  unfold Fields.write at h
  simp at h
  repeat' (first | (simp only [Option.bind_eq_some_iff] at h) | (obtain ⟨_, _, h⟩ := h) | (split at h))
  all_goals simp_all

theorem reads_safe : ∀ (me : Fields) («in» : Prooc.Bytes), Fields.Inv me → (Fields.reads me «in»).isSome := by
  intros; simp_all [Fields.Inv, Fields.raw, Fields.new, Fields.has, Fields.size, Fields.put, Fields.put_fragment, Fields.write, Fields.reads, Fields.word, Fields.fragment, Fields.read, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem reads_same : ∀ (me : Fields) («in» : Prooc.Bytes) (me' : Fields) (r : BitVec 8), Fields.reads me «in» = some (me', r) → me' = me := by
  intros; simp_all [Fields.Inv, Fields.raw, Fields.new, Fields.has, Fields.size, Fields.put, Fields.put_fragment, Fields.write, Fields.reads, Fields.word, Fields.fragment, Fields.read, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem word_safe : ∀ (me : Fields) («in» : Prooc.Bytes) (i : BitVec 64), Fields.Inv me → (Fields.word me «in» i).isSome := by
  intros; (try simp (disch := omega) [Fields.Inv, Fields.raw, Fields.new, Fields.has, Fields.size, Fields.put, Fields.put_fragment, Fields.write, Fields.reads, Fields.word, Fields.fragment, Fields.read, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.Bytes.read_of_lt] at *) <;> (try split) <;> (try split at *) <;> (try simp (disch := omega) [Fields.Inv, Fields.raw, Fields.new, Fields.has, Fields.size, Fields.put, Fields.put_fragment, Fields.write, Fields.reads, Fields.word, Fields.fragment, Fields.read, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.Bytes.read_of_lt] at *) <;> (try split) <;> (try split at *) <;> (try simp (disch := omega) [Fields.Inv, Fields.raw, Fields.new, Fields.has, Fields.size, Fields.put, Fields.put_fragment, Fields.write, Fields.reads, Fields.word, Fields.fragment, Fields.read, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.Bytes.read_of_lt] at *) <;> (try split) <;> (try split at *) <;> (try simp_all [Fields.Inv, Fields.raw, Fields.new, Fields.has, Fields.size, Fields.put, Fields.put_fragment, Fields.write, Fields.reads, Fields.word, Fields.fragment, Fields.read, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def]) <;> grind [Prooc.Bytes.size_toNat]

theorem word_same : ∀ (me : Fields) («in» : Prooc.Bytes) (i : BitVec 64) (me' : Fields) (r : BitVec 64), Fields.word me «in» i = some (me', r) → me' = me := by
  intros; (try simp (disch := omega) [Fields.Inv, Fields.raw, Fields.new, Fields.has, Fields.size, Fields.put, Fields.put_fragment, Fields.write, Fields.reads, Fields.word, Fields.fragment, Fields.read, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn, Prooc.Bytes.read_of_lt] at *) <;> (try split) <;> (try split at *) <;> (try simp (disch := omega) [Fields.Inv, Fields.raw, Fields.new, Fields.has, Fields.size, Fields.put, Fields.put_fragment, Fields.write, Fields.reads, Fields.word, Fields.fragment, Fields.read, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn, Prooc.Bytes.read_of_lt] at *) <;> (try split) <;> (try split at *) <;> (try simp (disch := omega) [Fields.Inv, Fields.raw, Fields.new, Fields.has, Fields.size, Fields.put, Fields.put_fragment, Fields.write, Fields.reads, Fields.word, Fields.fragment, Fields.read, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn, Prooc.Bytes.read_of_lt] at *) <;> (try split) <;> (try split at *) <;> (try simp_all [Fields.Inv, Fields.raw, Fields.new, Fields.has, Fields.size, Fields.put, Fields.put_fragment, Fields.write, Fields.reads, Fields.word, Fields.fragment, Fields.read, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn]) <;> grind [Prooc.Bytes.size_toNat]

theorem fragment_safe : ∀ (me : Fields) («in» : Prooc.Bytes), Fields.Inv me → (Fields.fragment me «in»).isSome := by
  intros; (try simp (disch := omega) [Fields.Inv, Fields.raw, Fields.new, Fields.has, Fields.size, Fields.put, Fields.put_fragment, Fields.write, Fields.reads, Fields.word, Fields.fragment, Fields.read, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.Bytes.read_of_lt] at *) <;> (try split) <;> (try split at *) <;> (try simp (disch := omega) [Fields.Inv, Fields.raw, Fields.new, Fields.has, Fields.size, Fields.put, Fields.put_fragment, Fields.write, Fields.reads, Fields.word, Fields.fragment, Fields.read, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.Bytes.read_of_lt] at *) <;> (try split) <;> (try split at *) <;> (try simp (disch := omega) [Fields.Inv, Fields.raw, Fields.new, Fields.has, Fields.size, Fields.put, Fields.put_fragment, Fields.write, Fields.reads, Fields.word, Fields.fragment, Fields.read, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.Bytes.read_of_lt] at *) <;> (try split) <;> (try split at *) <;> (try simp_all [Fields.Inv, Fields.raw, Fields.new, Fields.has, Fields.size, Fields.put, Fields.put_fragment, Fields.write, Fields.reads, Fields.word, Fields.fragment, Fields.read, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def]) <;> grind [Prooc.Bytes.size_toNat]

theorem fragment_same : ∀ (me : Fields) («in» : Prooc.Bytes) (me' : Fields) (r : BitVec 64), Fields.fragment me «in» = some (me', r) → me' = me := by
  intro me «in» me' r h
  unfold Fields.fragment at h
  simp only [bind, Option.bind, pure, Option.some.injEq, Prod.mk.injEq] at h
  repeat' (first | (split at h) | (dsimp only at h))
  all_goals grind

theorem read_safe : ∀ (me : Fields) («in» : Prooc.Bytes), Fields.Inv me → (Fields.read me «in»).isSome := by
  intro me «in» h
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (reads_safe me «in» h)
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (word_safe me «in» 0#64 h)
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (word_safe me «in» 8#64 h)
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp (fragment_safe me «in» h)
  unfold Fields.read
  simp only [ha, hb, hc, hd, Option.bind_some, bind, pure]
  split <;> rfl

theorem read_same : ∀ (me : Fields) («in» : Prooc.Bytes) (me' : Fields) (r : Network.Term), Fields.read me «in» = some (me', r) → me' = me := by
  intro me «in» me' r h
  unfold Fields.read at h
  cases hc : Fields.reads me «in» with
  | none => simp [hc] at h
  | some p =>
    obtain ⟨m2, b⟩ := p
    simp [hc] at h
    split at h
    · simp_all
    · rcases hA : me.word «in» 0#64 with _ | _ <;>
        rcases hB : me.word «in» 8#64 with _ | _ <;>
        rcases hC : me.fragment «in» with _ | _ <;> simp_all

/-- Everything owed. -/
theorem owed : Fields.Owed :=
  { new_safe, new_inv, has_safe, has_same, size_safe, size_same, put_safe, put_same, put_fragment_safe, put_fragment_same, write_safe, write_same, reads_safe, reads_same, word_safe, word_same, fragment_safe, fragment_same, read_safe, read_same }

end Proof
end Fields
