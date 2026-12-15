import Sample
import Instance
open Network

/-! Red case: a fault in the bytes, which the claims of terms cannot see and the person reading an
adopter's cipher lines had to catch: a sender that writes its count in the head and seals under the
next count. Over terms it is the toy's sender; its bytes are not, and the wrapper's contract
(`Frames.Is`) refuses it, for a wrapper that keeps the laws (`Frames.Toy`). -/

noncomputable def misframing (F : Frames.Spec) : Frames.End Nat where
  start := some 0
  receive _ _ _ := none
  act c i := if c < 2 ^ 64 then some (c + 1, [F.head c ++ F.enc (c + 1) (F.pb (.secret (i + 1)))]) else none

theorem misframing_is_not : ¬ Frames.Is Frames.Toy.spec sender (misframing Frames.Toy.spec) := by
  intro h
  obtain ⟨fs, hq, hout, he⟩ := h.act 0 0 1
    [Frames.Toy.spec.head 0 ++ Frames.Toy.spec.enc 1 (Frames.Toy.spec.pb (.secret 1))]
    (by simp [misframing])
  cases fs with
  | nil => simp [sender] at he
  | cons q rest =>
    cases rest with
    | cons _ _ => simp [sender, Frames.sealed, Frames.K, K] at he
    | nil =>
      simp [sender, Frames.sealed, Frames.K, K] at he
      obtain ⟨h0, h1⟩ := he
      simp only [Frames.Spec.frame, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hout
      rw [← h0, ← h1] at hout
      have hx := List.append_cancel_left hout
      simp [Frames.Toy.spec, Frames.Toy.enc] at hx
