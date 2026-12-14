import spreadOwed

/-! The proofs about spread: a DRAFT by draft.py. Nothing here is trusted, and nothing here says
what is owed: that is `spread.Owed`, generated from the class. Each statement was tried by the
automatic proofs; a statement they did not close is `sorry`, marked LEFT, which the audit refuses. -/

set_option maxHeartbeats 400000

namespace spread
namespace Proof

section
variable {MinMax_S : Type} [MinMax.ABI MinMax_S] [laws_MinMax : MinMax.Laws MinMax_S]
include laws_MinMax

theorem new_safe : (spread.new (MinMax_S := MinMax_S)).isSome := by
  intros; simp_all [spread.Inv, spread.raw, spread.new, spread.call, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem new_inv : ∀ (me : spread), spread.new (MinMax_S := MinMax_S) = some me → spread.Inv (MinMax_S := MinMax_S) me := by
  intros; simp_all [spread.Inv, spread.raw, spread.new, spread.call, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem call_safe : ∀ (me : spread) (seen : MinMax_S), spread.Inv (MinMax_S := MinMax_S) me → (MinMax.ABI.Inv (S := MinMax_S)) seen → (spread.call (MinMax_S := MinMax_S) me seen).isSome := by
  intro me seen _ hseen
  obtain ⟨⟨s1, r1⟩, h1⟩ := Option.isSome_iff_exists.mp (laws_MinMax.any_safe seen hseen)
  obtain ⟨⟨s2, o2⟩, h2⟩ := Option.isSome_iff_exists.mp (laws_MinMax.greatest_safe seen hseen)
  obtain ⟨⟨s3, o3⟩, h3⟩ := Option.isSome_iff_exists.mp (laws_MinMax.least_safe seen hseen)
  rcases o2 with g2 | t2 <;> rcases o3 with g3 | t3 <;> by_cases hr : r1 = 0#8 <;>
    simp [spread.call, h1, h2, h3, hr]

theorem call_never_throws : ∀ (me : spread) (seen : MinMax_S) (me' : spread) (r : Prooc.Outcome (BitVec 32)), spread.Inv (MinMax_S := MinMax_S) me → (MinMax.ABI.Inv (S := MinMax_S)) seen → spread.call (MinMax_S := MinMax_S) me seen = some (me', r) → r ≠ Prooc.Outcome.thrown := by
  intro me seen me' r _ hinv hcall
  have hlaw := (laws_MinMax.least_at_most_greatest).1 seen hinv
  unfold spread.call at hcall
  cases hany : MinMax.ABI.any (S := MinMax_S) seen with
  | none => simp [hany] at hcall
  | some p =>
    obtain ⟨s1, b⟩ := p
    have hs := laws_MinMax.any_same seen s1 b hany
    subst hs
    by_cases hb : b = 0#8
    · simp [hany, hb] at hcall
      obtain ⟨-, rfl⟩ := hcall
      simp
    · obtain ⟨⟨r4, hr4, hor⟩, -⟩ := hlaw
      simp only [hany, Option.some.injEq, Prod.mk.injEq] at hr4
      obtain ⟨-, rfl⟩ := hr4
      rcases hor with h | ⟨r2, r3, hl, hg, -⟩
      · exact absurd (by simpa using h) hb
      · simp [hany, hl, hg, hb] at hcall
        obtain ⟨-, rfl⟩ := hcall
        simp

end

/-- Everything owed, of every implementation of what it uses that keeps its laws. -/
theorem owed : spread.Owed :=
  fun MinMax_S _ _ => { new_safe := new_safe (MinMax_S := MinMax_S), new_inv := new_inv (MinMax_S := MinMax_S), call_safe := call_safe (MinMax_S := MinMax_S), call_never_throws := call_never_throws (MinMax_S := MinMax_S) }

end Proof
end spread
