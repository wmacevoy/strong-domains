import append_numberOwed
import decimal_digitsProof

/-! The proofs about append_number. Nothing here is trusted, and nothing here says what is owed:
that is `append_number.Owed`, generated from the function, and `owed`, at the end, is a proof of it.
A window lent for writing is carried by the loop: its size does not change, so a write that fell
within it before the loop falls within it at every round. -/

namespace append_number
namespace Proof

/-- The loop writes one digit a round, from the last, and is done within a round for every digit
not yet written, and one more: each write falls in the window, since `at` and the digits fit in it
(tested before the loop) and a write keeps the window's size. -/
theorem loop1_done (fuel left : Nat) (me : append_number) (n : BitVec 32) (a digits : BitVec 64)
    (sz : Nat) (hsz : sz < 2 ^ 63) (hfit : a.toNat + digits.toNat ≤ sz) :
    ∀ (to : Prooc.Bytes) (rest : BitVec 32) (i : BitVec 64), to.bytes.size = sz → i ≤ digits →
      digits.toNat - i.toNat < left →
      Prooc.DoneWith (call.loop1 fuel left me n to a digits rest i) (fun _ => True) := by
  induction left with
  | zero => intros; omega
  | succ left ih =>
    intro to rest i hto hi hl
    unfold call.loop1
    by_cases h : i < digits
    · have hlt : (a + digits - 1#64 - i).toNat < to.bytes.size := by
        rw [hto]; bv_omega
      simp only [call.round1, h, Prooc.Bytes.write, hlt]
      simp
      exact ih _ _ _ (by simp [hto]) (by bv_omega) (by bv_omega)
    · simp [call.round1, h, Prooc.DoneWith]

theorem new_safe : append_number.new.isSome := by
  simp [append_number.new]

theorem new_inv : ∀ (me : append_number), append_number.new = some me → append_number.Inv me := by
  intro me _; simp [Inv]

theorem call_ends : ∀ (me : append_number) (n : BitVec 32) (to : Prooc.Bytes) («at» : BitVec 64),
    append_number.Inv me → ∃ (fuel : Nat), (append_number.call fuel me n to «at»).isSome := by
  intro me n to a _
  have hs := to.small
  have hlen := Prooc.Bytes.size_toNat to
  obtain ⟨⟨d, r⟩, hd⟩ := Option.isSome_iff_exists.mp (decimal_digits.Proof.call_safe decimal_digits.raw n trivial)
  refine ⟨r.toNat + 1, ?_⟩
  by_cases h1 : a > Prooc.Bytes.size to
  · simp [append_number.call, hd, h1]
  by_cases h2 : r > Prooc.Bytes.size to - a
  · simp [append_number.call, hd, h1, h2]
  obtain ⟨s, hs', _⟩ := loop1_done (r.toNat + 1) (r.toNat + 1) me n a r to.bytes.size hs (by bv_omega)
    to n 0#64 rfl (by bv_omega) (by simp)
  simp [append_number.call, hd, h1, h2, hs']

/-- Everything owed. -/
theorem owed : append_number.Owed :=
  { new_safe, new_inv, call_ends }

end Proof
end append_number
