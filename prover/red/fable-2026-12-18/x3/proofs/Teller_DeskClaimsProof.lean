import Teller_DeskClaimsOwed
import NetworkFacts

/-! The proof of what claims/Teller_Desk.claims.cpp claims of the exchange (by the reviewer, for the
reproduction). -/

namespace Teller_DeskClaims
namespace Proof

theorem tellerRecv (s : Teller) (x : Nat) (t : Network.Term) (s' : Teller) (out : List Network.Term)
    (h : Teller_Desk.teller.receive s x t = some (s', out)) : out = [.pub 0] := by
  simp [Teller_Desk.teller, Teller.receive, Network.Ops.pub] at h
  exact h.2.symm

theorem tellerAct (s : Teller) (i : Nat) (s' : Teller) (out : List Network.Term)
    (h : Teller_Desk.teller.act s i = some (s', out)) : out = [.pub 0] := by
  simp [Teller_Desk.teller, Teller.act, Network.Ops.pub] at h
  exact h.2.symm

theorem deskAct (s : Desk) (i : Nat) (s' : Desk) (out : List Network.Term)
    (h : Teller_Desk.desk.act s i = some (s', out)) : out = [.pub 0] ∧ s' = s := by
  simp [Teller_Desk.desk, Desk.act, Network.Ops.pub] at h
  exact ⟨h.2.symm, h.1.symm⟩

theorem deskRecv (s : Desk) (x : Nat) (t : Network.Term) (s' : Desk) (out : List Network.Term)
    (h : Teller_Desk.desk.receive s x t = some (s', out)) : out = [.pub 0] ∧ s'.last < 100#64 := by
  simp only [Teller_Desk.desk, Desk.receive, Desk.receive_pre] at h
  by_cases hp : BitVec.ofNat 64 x < 100#64
  · have hn : ¬ (BitVec.ofNat 64 x ≥ 100#64) := by bv_omega
    simp [hp, hn, Network.Ops.pub] at h
    obtain ⟨h1, h2⟩ := h
    subst h1
    exact ⟨h2.symm, hp⟩
  · simp [hp] at h

theorem inv : ∀ w, Network.Reach Teller_Desk.teller Teller_Desk.desk w →
    (∀ s ∈ w.seen, s = Network.Term.pub 0) ∧ w.b.last < 100#64 := by
  intro w h
  induction h with
  | start sa sb =>
    simp [Teller_Desk.desk, Desk.new, Desk.raw] at sb
    subst sb
    simp
  | to_a _ _ r ih =>
    have e := tellerRecv _ _ _ _ _ r
    subst e
    refine ⟨?_, ih.2⟩
    intro s hs
    simp at hs
    rcases hs with hs | hs
    · exact hs
    · exact ih.1 s hs
  | to_b _ _ r ih =>
    obtain ⟨e, hl⟩ := deskRecv _ _ _ _ _ r
    subst e
    refine ⟨?_, hl⟩
    intro s hs
    simp at hs
    rcases hs with hs | hs
    · exact hs
    · exact ih.1 s hs
  | a_acts _ r ih =>
    have e := tellerAct _ _ _ _ r
    subst e
    refine ⟨?_, ih.2⟩
    intro s hs
    simp at hs
    rcases hs with hs | hs
    · exact hs
    · exact ih.1 s hs
  | b_acts _ r ih =>
    obtain ⟨e, hl⟩ := deskAct _ _ _ _ r
    subst e
    subst hl
    refine ⟨?_, ih.2⟩
    intro s hs
    simp at hs
    rcases hs with hs | hs
    · exact hs
    · exact ih.1 s hs

theorem sent : Network.Sent Teller_Desk.teller Teller_Desk.desk 0 := by
  intro w h
  have hi := (inv w h).1
  refine ⟨?_, ?_⟩
  · intro s hs
    rw [hi s hs]
    simp [Network.Covered]
  · intro n p q s s' hs hs' hp hq
    rw [hi s hs] at hp
    cases hp

theorem accepts : Network.Accepts Teller_Desk.teller Teller_Desk.desk := by
  refine Network.accepts_a_to_b (a := { sent := 0#64 }) (b := { last := 0#64 }) (i := 0)
    (a' := { sent := 1#64 }) (out := [.pub 0]) (t := .pub 0) (x := 1) (b' := { last := 1#64 }) (o := [.pub 0])
    ?_ ?_ ?_ ?_ ?_ ?_
  · simp [Teller_Desk.teller, Teller.new, Teller.raw]
  · simp [Teller_Desk.desk, Desk.new, Desk.raw]
  · simp [Teller_Desk.teller, Teller.act, Network.Ops.pub]
  · simp
  · simp [Teller_Desk.desk, Desk.receive, Desk.receive_pre, Network.Ops.pub]
  · simp

theorem the_address_noted_is_small :
    ∀ «w» : Network.World Teller Desk, Network.Reach Teller_Desk.teller Teller_Desk.desk «w» →
      Network.Holds (((Desk.«noted» «w».b).map (·.2)) >>= fun «·1» => some ((«·1» < (100#64)))) := by
  intro w h
  have hl := (inv w h).2
  simp [Desk.noted, Network.Holds, Network.After]
  exact hl

theorem the_key_is_kept :
    ∀ «w» : Network.World Teller Desk, Network.Reach Teller_Desk.teller Teller_Desk.desk «w» →
      ¬ (Network.Knows «w».seen Network.Ops.key) := by
  intro w h
  exact Network.Sent.unknown sent h ⟨0, rfl⟩

/-- Everything owed. -/
theorem owed : Teller_DeskClaims.Owed where
  «an honest run accepts» := accepts
  «the_address_noted_is_small» := the_address_noted_is_small
  «the_key_is_kept» := the_key_is_kept

end Proof
end Teller_DeskClaims
