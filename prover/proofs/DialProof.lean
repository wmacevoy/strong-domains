import DialOwed

/-! The proofs about Dial: a DRAFT by draft.py. Nothing here is trusted, and nothing here says
what is owed: that is `Dial.Owed`, generated from the class. Each statement was tried by the
automatic proofs; a statement they did not close is `sorry`, marked LEFT, which the audit refuses. -/

set_option maxHeartbeats 400000

namespace Dial
namespace Proof

section
variable {Percent_S : Type} [Percent.ABI Percent_S] [laws_Percent : Percent.Laws Percent_S]
include laws_Percent

theorem new_safe : (Dial.new (Percent_S := Percent_S)).isSome := by
  intros; simp_all [Dial.Inv, Dial.raw, Dial.new, Dial.mark, Dial.times, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem new_inv : ∀ (me : Dial), Dial.new (Percent_S := Percent_S) = some me → Dial.Inv (Percent_S := Percent_S) me := by
  intros; simp_all [Dial.Inv, Dial.raw, Dial.new, Dial.mark, Dial.times, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem mark_safe : ∀ (me : Dial) (p : Percent_S), Dial.Inv (Percent_S := Percent_S) me → (Percent.ABI.Inv (S := Percent_S)) p → (Dial.mark (Percent_S := Percent_S) me p).isSome := by
  intro me p hme hp
  obtain ⟨seen, last⟩ := me
  obtain ⟨⟨r, hr, hle⟩, -⟩ := (Percent.Laws.a_percent_is_at_most_100 (S := Percent_S)).1 p hp
  have hlt : r.toNat < 101 := by bv_omega
  have hg : Prooc.get seen r.toNat = some seen[r.toNat] := Prooc.get_of_lt _ hlt
  have hs : ∀ x : BitVec 32, Prooc.set seen r.toNat x = some (seen.set r.toNat x hlt) :=
    fun x => Prooc.set_of_lt _ _ hlt
  simp [Dial.mark, hr, hg, hs]

theorem mark_inv : ∀ (me : Dial) (p : Percent_S) (me' : Dial) (r : Unit), Dial.Inv (Percent_S := Percent_S) me → (Percent.ABI.Inv (S := Percent_S)) p → Dial.mark (Percent_S := Percent_S) me p = some (me', r) → Dial.Inv (Percent_S := Percent_S) me' := by
  intro me p me' r hme hp h
  obtain ⟨⟨r2, hn, hr⟩, -⟩ := (Percent.Laws.a_percent_is_at_most_100 (S := Percent_S)).1 p hp
  have hlt : r2.toNat < 101 := by bv_omega
  simp [Dial.mark, hn, hlt, Prooc.set_of_lt, Prooc.get_of_lt] at h
  simp only [Dial.Inv] at hme ⊢
  first | grind | (simp_all <;> bv_omega)

theorem times_safe : ∀ (me : Dial) (p : Percent_S), Dial.Inv (Percent_S := Percent_S) me → (Percent.ABI.Inv (S := Percent_S)) p → (Dial.times (Percent_S := Percent_S) me p).isSome := by
  intro me p _ hp
  obtain ⟨⟨r2, hn, hle⟩, _⟩ := (Percent.Laws.a_percent_is_at_most_100 (S := Percent_S)).1 p hp
  have hlt : r2.toNat < 101 := by bv_omega
  have hget : (Prooc.get me.seen r2.toNat).isSome := by
    rw [Prooc.get_of_lt _ hlt]; rfl
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hget
  unfold Dial.times
  dsimp only
  rw [hn]
  simp [hx]

theorem times_same : ∀ (me : Dial) (p : Percent_S) (me' : Dial) (r : BitVec 32), Dial.times (Percent_S := Percent_S) me p = some (me', r) → me' = me := by
  intro me p me' r h
  obtain ⟨seen, last⟩ := me
  unfold Dial.times at h
  cases hn : Percent.ABI.number (S := Percent_S) p with
  | none => simp [hn] at h
  | some q =>
    cases hg : Prooc.get seen q.2.toNat with
    | none => simp [hn, hg] at h
    | some v => simp [hn, hg] at h; simp_all

end

/-- Everything owed, of every implementation of what it uses that keeps its laws. -/
theorem owed : Dial.Owed :=
  fun Percent_S _ _ => { new_safe := new_safe (Percent_S := Percent_S), new_inv := new_inv (Percent_S := Percent_S), mark_safe := mark_safe (Percent_S := Percent_S), mark_inv := mark_inv (Percent_S := Percent_S), times_safe := times_safe (Percent_S := Percent_S), times_same := times_same (Percent_S := Percent_S) }

end Proof
end Dial
