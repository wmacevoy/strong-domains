import HeadClaimsOwed

/-! The proof of what Head.claims.cpp claims, as gen/HeadClaimsOwed.lean states it: the two claims
of a codec. Trusted for nothing: checked against that statement and audited. Each is bit by bit:
which byte of the count each bit is, and back. -/

set_option linter.unusedSimpArgs false

namespace HeadClaims
namespace Proof

/-- Eight bytes of a count, read back: the count. -/
theorem back (n : BitVec 64) :
    ((((((((((n >>> 56).setWidth 8).setWidth 64 <<< 56) ||| (((n >>> 48).setWidth 8).setWidth 64 <<< 48)) |||
      (((n >>> 40).setWidth 8).setWidth 64 <<< 40)) ||| (((n >>> 32).setWidth 8).setWidth 64 <<< 32)) |||
      (((n >>> 24).setWidth 8).setWidth 64 <<< 24)) ||| (((n >>> 16).setWidth 8).setWidth 64 <<< 16)) |||
      (((n >>> 8).setWidth 8).setWidth 64 <<< 8)) ||| (n.setWidth 8).setWidth 64) = n := by
  ext i hi
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i
  all_goals first | omega | simp [BitVec.getElem_or, BitVec.getElem_shiftLeft, BitVec.getElem_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_or]

/-- Eight bytes read as a count, written again: the same eight bytes. -/
theorem only (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    let N := (((((((b0.setWidth 64 <<< 56) ||| (b1.setWidth 64 <<< 48)) ||| (b2.setWidth 64 <<< 40)) |||
      (b3.setWidth 64 <<< 32)) ||| (b4.setWidth 64 <<< 24)) ||| (b5.setWidth 64 <<< 16)) |||
      (b6.setWidth 64 <<< 8)) ||| b7.setWidth 64
    (N >>> 56).setWidth 8 = b0 ∧ (N >>> 48).setWidth 8 = b1 ∧ (N >>> 40).setWidth 8 = b2 ∧
    (N >>> 32).setWidth 8 = b3 ∧ (N >>> 24).setWidth 8 = b4 ∧ (N >>> 16).setWidth 8 = b5 ∧
    (N >>> 8).setWidth 8 = b6 ∧ N.setWidth 8 = b7 := by
  intro N
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext i hi <;> rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;> first | omega | simp [N, BitVec.getElem_or, BitVec.getElem_shiftLeft, BitVec.getElem_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_or]

/-- A head whose eight bytes are a window's eight is the same as it. -/
theorem same_of (g : Head) (w : Prooc.Bytes)
    (h0 : g.b0 = Prooc.Bytes.byte w 0) (h1 : g.b1 = Prooc.Bytes.byte w 1)
    (h2 : g.b2 = Prooc.Bytes.byte w 2) (h3 : g.b3 = Prooc.Bytes.byte w 3)
    (h4 : g.b4 = Prooc.Bytes.byte w 4) (h5 : g.b5 = Prooc.Bytes.byte w 5)
    (h6 : g.b6 = Prooc.Bytes.byte w 6) (h7 : g.b7 = Prooc.Bytes.byte w 7) :
    Head.same g w = some (g, 1#64) := by
  simp only [Head.same, ← h0, ← h1, ← h2, ← h3, ← h4, ← h5, ← h6, ← h7, and_self]
  rfl

/-- Everything owed. -/
theorem owed : HeadClaims.Owed where
  a_count_written_is_read_back_loop1 n := by
    refine ⟨_, rfl, _, rfl, ⟨_, rfl, ?_⟩, trivial⟩
    exact back n
  eight_bytes_are_the_head_of_their_count_loop1 b _ := by
    obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := only (Prooc.Bytes.byte b 0) (Prooc.Bytes.byte b 1)
      (Prooc.Bytes.byte b 2) (Prooc.Bytes.byte b 3) (Prooc.Bytes.byte b 4) (Prooc.Bytes.byte b 5)
      (Prooc.Bytes.byte b 6) (Prooc.Bytes.byte b 7)
    exact ⟨_, rfl, _, rfl, _, rfl, _, rfl, _, rfl,
      ⟨1#64, same_of _ _ e0 e1 e2 e3 e4 e5 e6 e7, rfl⟩, trivial⟩

end Proof
end HeadClaims
