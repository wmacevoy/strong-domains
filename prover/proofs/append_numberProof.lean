import append_numberOwed

/-! The proofs about append_number: a DRAFT by draft.py. Nothing here is trusted, and nothing here says
what is owed: that is `append_number.Owed`, generated from the class. Each statement was tried by the
automatic proofs; a statement they did not close is `sorry`, marked LEFT, which the audit refuses. -/

set_option maxHeartbeats 400000

namespace append_number
namespace Proof

section
variable {decimal_digits_S : Type} [decimal_digits.ABI decimal_digits_S] [laws_decimal_digits : decimal_digits.Laws decimal_digits_S]
include laws_decimal_digits

theorem new_safe : (append_number.new (decimal_digits_S := decimal_digits_S)).isSome := by
  intros; simp_all [append_number.Inv, append_number.raw, append_number.new, append_number.call.round1, append_number.call.loop1, append_number.call, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind

theorem new_inv : ∀ (me : append_number), append_number.new (decimal_digits_S := decimal_digits_S) = some me → append_number.Inv (decimal_digits_S := decimal_digits_S) me := by
  intros; simp_all [append_number.Inv, append_number.raw, append_number.new, append_number.call.round1, append_number.call.loop1, append_number.call, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.copied, Prooc.filled, Prooc.copiedOwn] <;> (try split) <;> (try split at *) <;> grind

theorem call_ends : ∀ (me : append_number) (n : BitVec 32) (to : Prooc.Bytes) («at» : BitVec 64), append_number.Inv (decimal_digits_S := decimal_digits_S) me → ∃ (fuel : Nat), (append_number.call (decimal_digits_S := decimal_digits_S) fuel me n to «at»).isSome := by
  intro me n to «at» _
  refine ⟨to.bytes.size + 1, ?_⟩
  have hsmall := to.small
  have hsz := Prooc.Bytes.size_toNat to
  have hraw : decimal_digits.ABI.Inv (S := decimal_digits_S) (decimal_digits.ABI.raw (S := decimal_digits_S)) :=
    laws_decimal_digits.new_inv _ laws_decimal_digits.new_raw
  obtain ⟨⟨s, digits⟩, hd⟩ := Option.isSome_iff_exists.mp (laws_decimal_digits.call_safe _ n hraw)
  have hloop : ∀ (k L : Nat) (i : BitVec 64) (t : Prooc.Bytes) (r : BitVec 32),
      «at».toNat + digits.toNat ≤ to.bytes.size → i.toNat + k = digits.toNat → k < L →
      t.bytes.size = to.bytes.size →
      (append_number.call.loop1 (decimal_digits_S := decimal_digits_S) (to.bytes.size + 1) L me n t «at» digits r i).isSome := by
    intro k
    induction k with
    | zero =>
      intro L i t r hAD hi hL ht
      obtain ⟨L, rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
      have hge : ¬ (i < digits) := by bv_omega
      simp [append_number.call.loop1, append_number.call.round1, hge]
    | succ k ih =>
      intro L i t r hAD hi hL ht
      obtain ⟨L, rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
      have hlt : i < digits := by bv_omega
      -- a name for the index, so that simp cannot rewrite it before the write is matched
      obtain ⟨j, hj⟩ : ∃ j, ((«at» + digits) - 1#64 - i).toNat = j := ⟨_, rfl⟩
      have hidx : j < t.bytes.size := by rw [← hj]; bv_omega
      obtain ⟨t', ht'⟩ := Option.isSome_iff_exists.mp
        (show (Prooc.Bytes.write t j ((48#32 + (r % 10#32)).setWidth 8)).isSome by
          simp only [Prooc.Bytes.write, dif_pos hidx, Option.isSome_some])
      have hk := ih L (i + 1) t' (r / 10#32) hAD (by bv_omega) (by omega)
        (by rw [Prooc.Bytes.write_size ht']; exact ht)
      unfold append_number.call.loop1 append_number.call.round1
      dsimp only
      rw [hj, ht']
      simpa [hlt] using hk
  simp [append_number.call, hd]
  split
  · simp
  · split
    · simp
    · have hAD : «at».toNat + digits.toNat ≤ to.bytes.size := by bv_omega
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp
        (hloop digits.toNat (to.bytes.size + 1) 0#64 to n hAD (by simp) (by omega) rfl)
      cases x <;> simp [hx]

end

/-- Everything owed, of every implementation of what it uses that keeps its laws. -/
theorem owed : append_number.Owed :=
  fun decimal_digits_S _ _ => { new_safe := new_safe (decimal_digits_S := decimal_digits_S), new_inv := new_inv (decimal_digits_S := decimal_digits_S), call_ends := call_ends (decimal_digits_S := decimal_digits_S) }

end Proof
end append_number
