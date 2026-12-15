import Frames
import Toy
open Network

/-! The sample: network-spike's two ends (Toy.lean), written over the wrapper, so that what they
hand the network is bytes. The sender seals what its user gives it with its count as the nonce
(`Frames.frame`, frames.h's `seal`), and stops at 2^64 rather than wrap; the receiver opens what it
is handed (`Frames.opn`, frames.h's `open`) and keeps the payload if the nonce is not behind the
next it expects. Neither touches a byte of a frame: the wrapper writes and reads them all.

Each is its end of terms over the wrapper (`Frames.Is`), so Toy's claims, proved over terms, hold of
every run of the bytes (`Frames.reach`), for every wrapper that keeps the laws. -/

noncomputable def bsender (F : Frames.Spec) : Frames.End Nat where
  start := some 0
  receive _ _ _ := none
  act c i := if c < 2 ^ 64 then some (c + 1, [F.frame c (.secret (i + 1))]) else none

noncomputable def breceiver (F : Frames.Spec) : Frames.End Rx where
  start := some ⟨0, []⟩
  receive r _ f := match F.opn f with
    | some (n, p) => if r.next ≤ n then some (⟨n + 1, (n, p) :: r.got⟩, []) else none
    | none => none
  act _ _ := none

theorem bsender_is {F : Frames.Spec} (_hl : Frames.Laws F) : Frames.Is F sender (bsender F) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro s x f s' out h
    simp [bsender] at h
  · intro s i s' out h
    simp only [bsender] at h
    split at h
    · rename_i hc
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨[(s, .secret (i + 1))], ?_, rfl, ?_⟩
      · intro q hq
        simp only [List.mem_singleton] at hq
        subst hq
        exact hc
      · simp [sender, Frames.sealed, Frames.K, K]
    · simp at h

theorem breceiver_is {F : Frames.Spec} (_hl : Frames.Laws F) : Frames.Is F receiver (breceiver F) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro r x f r' out h
    cases ho : F.opn f with
    | none => simp [breceiver, ho] at h
    | some np =>
      obtain ⟨n, p⟩ := np
      by_cases hle : r.next ≤ n
      · simp only [breceiver, ho, hle, ite_true, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨[], by simp, by simp, ?_⟩
        simp [receiver, Frames.read_of_opn ho, Frames.sealed, Frames.K, hle]
      · simp [breceiver, ho, hle] at h
  · intro s i s' out h
    simp [breceiver] at h

/-! The claims, of the bytes. -/

theorem bytes_key_secret {F : Frames.Spec} (hl : Frames.Laws F)
    (h : Frames.Reach F (bsender F) (breceiver F) w) : ¬ Knows w.seen K :=
  key_secret (Frames.reach hl (bsender_is hl) (breceiver_is hl) h)

theorem bytes_plaintext_secret {F : Frames.Spec} (hl : Frames.Laws F)
    (h : Frames.Reach F (bsender F) (breceiver F) w) (i : Nat) : ¬ Knows w.seen (.secret (i + 1)) :=
  plaintext_secret (Frames.reach hl (bsender_is hl) (breceiver_is hl) h) i

theorem bytes_only_sealed {F : Frames.Spec} (hl : Frames.Laws F)
    (h : Frames.Reach F (bsender F) (breceiver F) w) : ∀ n p, (n, p) ∈ w.b.got → sent n p ∈ w.seen :=
  only_sealed (Frames.reach hl (bsender_is hl) (breceiver_is hl) h)

theorem bytes_once {F : Frames.Spec} (hl : Frames.Laws F)
    (h : Frames.Reach F (bsender F) (breceiver F) w) : w.b.got.Pairwise (fun x y => y.1 < x.1) :=
  once (Frames.reach hl (bsender_is hl) (breceiver_is hl) h)

theorem bytes_no_nonce_twice {F : Frames.Spec} (hl : Frames.Laws F)
    (h : Frames.Reach F (bsender F) (breceiver F) w) :
    ∀ c p q, sent c p ∈ w.seen → sent c q ∈ w.seen → p = q :=
  no_nonce_twice (Frames.reach hl (bsender_is hl) (breceiver_is hl) h)

/-- And it runs, in bytes: the sender's frame, handed on, is kept. -/
theorem bytes_runs {F : Frames.Spec} (hl : Frames.Laws F) :
    ∃ w, Frames.Reach F (bsender F) (breceiver F) w ∧ w.b.got ≠ [] := by
  have h1 : Frames.Reach F (bsender F) (breceiver F)
      { a := 1, b := ⟨0, []⟩, seen := [F.read (F.frame 0 (.secret 1))], given_a := [given 0] } := by
    have hact : (bsender F).act 0 0 = some (1, [F.frame 0 (.secret 1)]) := by
      simp [bsender]
    exact Frames.Reach.a_acts (.start rfl rfl) hact
  have hknow : Knows [F.read (F.frame 0 (.secret 1))] (F.read (F.frame 0 (.secret 1))) :=
    .sent (by simp)
  have hrecv : (breceiver F).receive ⟨0, []⟩ 0 (F.frame 0 (.secret 1))
      = some (⟨1, [(0, .secret 1)]⟩, []) := by
    simp [breceiver, Frames.opn_frame hl (by decide : (0:Nat) < 2 ^ 64)]
  exact ⟨_, .to_b h1 hknow hrecv, by simp⟩
