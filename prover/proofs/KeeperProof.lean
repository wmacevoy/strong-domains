import KeeperOwed

/-! The proofs about Keeper: a DRAFT by draft.py. Nothing here is trusted, and nothing here says
what is owed: that is `Keeper.Owed`, generated from the class. Each statement was tried by the
automatic proofs; a statement they did not close is `sorry`, marked LEFT, which the audit refuses. -/

set_option maxHeartbeats 400000

namespace Keeper
namespace Proof

section
variable {Mark_S : Type} [Mark.ABI Mark_S] [laws_Mark : Mark.Laws Mark_S]
include laws_Mark

theorem new_safe : (Keeper.new (Mark_S := Mark_S)).isSome := by
  intros; simp_all [Keeper.Inv, Keeper.raw, Keeper.new, Keeper.keep, Keeper.kept_count, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem new_inv : ∀ (me : Keeper), Keeper.new (Mark_S := Mark_S) = some me → Keeper.Inv (Mark_S := Mark_S) me := by
  intros; simp_all [Keeper.Inv, Keeper.raw, Keeper.new, Keeper.keep, Keeper.kept_count, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem keep_safe : ∀ (me : Keeper) (p : Prooc.Bytes), Keeper.Inv (Mark_S := Mark_S) me → (Keeper.keep (Mark_S := Mark_S) me p).isSome := by
  intro me p _
  have hs : ∀ s : Prooc.Bytes, ∃ o, Mark.ABI.new_s (S := Mark_S) s = some o := fun s =>
    Option.isSome_iff_exists.mp (laws_Mark.new_s_safe s)
  have hsn : ∀ s : Prooc.Bytes, Mark.ABI.new_s (S := Mark_S) s ≠ none := fun s h => by
    obtain ⟨o, ho⟩ := hs s
    rw [h] at ho
    cases ho
  have hsz : p.bytes.size < 9223372036854775808 := p.small
  have hm : ∀ n : Nat, 8 ≤ n → n < 9223372036854775808 → (n + 18446744073709551608) % 18446744073709551616 = n - 8 := fun n h1 h2 => by omega
  have hm2 : ∀ n : Nat, 8 ≤ n → n < 9223372036854775808 → (18446744073709551608 + n) % 18446744073709551616 = n - 8 := fun n h1 h2 => by omega
  by_cases h8 : 8 ≤ p.bytes.size
  · simp_all [Keeper.keep, Prooc.copyOwn, Prooc.copiedOwn, Prooc.Bytes.sub, Prooc.Bytes.size_toNat, BitVec.lt_def, BitVec.le_def, hm _ h8 hsz, hm2 _ h8 hsz] <;> (try unfold Option.bind) <;> (try split) <;> (try split at *) <;> grind
  · simp_all [Keeper.keep, Prooc.Bytes.size_toNat, BitVec.lt_def]

theorem keep_inv : ∀ (me : Keeper) (p : Prooc.Bytes) (me' : Keeper) (r : Prooc.Outcome (Unit)), Keeper.Inv (Mark_S := Mark_S) me → Keeper.keep (Mark_S := Mark_S) me p = some (me', r) → Keeper.Inv (Mark_S := Mark_S) me' := by
  intro me p me' r hI hk
  obtain ⟨kept, count⟩ := me
  have hcopy : ∀ (v s : Vector (BitVec 8) 12), Prooc.copiedOwn v 0 s 0 12 = s := by
    intro v s
    apply Vector.ext
    intro i hi
    simp [Prooc.copiedOwn]
  have hb0 : ∀ (q : Prooc.Bytes) (x : Mark_S), Mark.ABI.new_s q = some (Prooc.Outcome.gave x) →
      (Mark.ABI.data x)[0].setWidth 32 = 0#32 :=
    fun q x h => ((Mark.Laws.Inv_is x).mp (Mark.Laws.new_s_inv q x h)).1.1.1
  have hb1 : ∀ (q : Prooc.Bytes) (x : Mark_S), Mark.ABI.new_s q = some (Prooc.Outcome.gave x) →
      (Mark.ABI.data x)[1].setWidth 32 = 0#32 :=
    fun q x h => ((Mark.Laws.Inv_is x).mp (Mark.Laws.new_s_inv q x h)).1.1.2
  have hb2 : ∀ (q : Prooc.Bytes) (x : Mark_S), Mark.ABI.new_s q = some (Prooc.Outcome.gave x) →
      (Mark.ABI.data x)[2].setWidth 32 = 0#32 :=
    fun q x h => ((Mark.Laws.Inv_is x).mp (Mark.Laws.new_s_inv q x h)).1.2
  have hb3 : ∀ (q : Prooc.Bytes) (x : Mark_S), Mark.ABI.new_s q = some (Prooc.Outcome.gave x) →
      (Mark.ABI.data x)[3].setWidth 32 = 0#32 :=
    fun q x h => ((Mark.Laws.Inv_is x).mp (Mark.Laws.new_s_inv q x h)).2
  simp only [Keeper.keep, bind, Option.bind, pure, Pure.pure] at hk
  repeat' (first | (dsimp only at hk) | (split at hk))
  all_goals try (simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hk)
  all_goals try (simp at hk)
  all_goals first
    | (obtain ⟨rfl, -⟩ := hk; exact hI)
    | (obtain ⟨rfl, -⟩ := hk; simp only [Keeper.Inv]; grind [Prooc.copyOwn])

theorem kept_count_safe : ∀ (me : Keeper), Keeper.Inv (Mark_S := Mark_S) me → (Keeper.kept_count (Mark_S := Mark_S) me).isSome := by
  intros; simp_all [Keeper.Inv, Keeper.raw, Keeper.new, Keeper.keep, Keeper.kept_count, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem kept_count_same : ∀ (me : Keeper) (me' : Keeper) (r : BitVec 64), Keeper.kept_count (Mark_S := Mark_S) me = some (me', r) → me' = me := by
  intros; simp_all [Keeper.Inv, Keeper.raw, Keeper.new, Keeper.keep, Keeper.kept_count, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

end

/-- Everything owed, of every implementation of what it uses that keeps its laws. -/
theorem owed : Keeper.Owed :=
  fun Mark_S _ _ => { new_safe := new_safe (Mark_S := Mark_S), new_inv := new_inv (Mark_S := Mark_S), keep_safe := keep_safe (Mark_S := Mark_S), keep_inv := keep_inv (Mark_S := Mark_S), kept_count_safe := kept_count_safe (Mark_S := Mark_S), kept_count_same := kept_count_same (Mark_S := Mark_S) }

end Proof
end Keeper
