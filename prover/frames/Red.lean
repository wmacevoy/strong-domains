import Toy
import Instance
open Network

/-! Red case: a fault in the bytes, which the claims of terms cannot see: a frame codec that writes its
count in the head and seals under the next count. Over terms it is the toy's sender; its bytes are not,
and the wrapper's contract (`Frames.Is`) refuses it, for a frame codec that keeps the laws
(`Frames.Toy.spec`). -/

noncomputable def misframing (L : Frames.Layers) : Frames.End Nat where
  start := some 0
  receive _ _ _ := none
  act c i := if c < 2 ^ 64 then some (c + 1, [L.head c ++ L.enc (c + 1) ((L.pe (.secret (i + 1))).getD [])]) else none

theorem misframing_is_not : ¬ Frames.Is Frames.Toy.spec sender (misframing Frames.Toy.layers) := by
  intro h
  have hact : (misframing Frames.Toy.layers).act 0 0
      = some (1, [Frames.Toy.head 0 ++ Frames.Toy.enc 1 (Frames.Toy.pb (.secret 1))]) := by
    simp [misframing, Frames.Toy.layers]
  obtain ⟨fs, hq, hf, -⟩ := h.act 0 0 1 _ hact
  -- a frame the codec writes, of nonce n, has the nonce's head, then the nonce's own byte: the
  -- misframed bytes have the head of 0 and the byte of 1, which no frame has
  have key : ∀ n p, n < 2 ^ 64 →
      Frames.Toy.spec.frame n p = some (Frames.Toy.head 0 ++ Frames.Toy.enc 1 (Frames.Toy.pb (.secret 1))) →
      False := by
    intro n p hn hp
    simp [Frames.Toy.spec, Frames.Layers.spec, Frames.Toy.layers] at hp
    have hlen : (Frames.Toy.head n).length = (Frames.Toy.head 0).length := by simp [Frames.Toy.head]
    obtain ⟨h1, h2⟩ := List.append_inj hp hlen
    have hn0 : n = 0 := by
      have hb := Frames.Toy.back n hn
      rw [h1, Frames.Toy.back 0 (by decide)] at hb
      exact (Option.some.inj hb).symm
    subst hn0
    simp [Frames.Toy.enc] at h2
  rcases fs with _ | ⟨⟨n, p⟩, _ | ⟨⟨m, q⟩, qs⟩⟩
  · simp [Frames.Spec.frames] at hf
  · have hn : n < 2 ^ 64 := hq (n, p) (by simp)
    cases hp : Frames.Toy.spec.frame n p with
    | none => simp [Frames.Spec.frames, hp] at hf
    | some x =>
      have hx : x = Frames.Toy.head 0 ++ Frames.Toy.enc 1 (Frames.Toy.pb (.secret 1)) := by
        simpa [Frames.Spec.frames, hp] using hf
      exact key n p hn (by rw [hp, hx])
  · cases hp : Frames.Toy.spec.frame n p with
    | none => rw [Frames.Spec.frames, hp] at hf; simp at hf
    | some x =>
      cases hb : Frames.Spec.frames Frames.Toy.spec ((m, q) :: qs) with
      | none => rw [Frames.Spec.frames, hp, hb] at hf; simp at hf
      | some b =>
        cases b with
        | nil =>
          rw [Frames.Spec.frames] at hb
          cases hm : Frames.Toy.spec.frame m q <;> cases hr : Frames.Toy.spec.frames qs <;> simp [hm, hr] at hb
        | cons y ys => rw [Frames.Spec.frames, hp, hb] at hf; simp at hf
