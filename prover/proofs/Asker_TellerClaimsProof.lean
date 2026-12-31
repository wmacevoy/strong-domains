import Asker_TellerClaimsOwed
import BayClaimsProof
import AskerProof
import TellerProof
import NetworkFacts

/-! The proof of what claims/Asker_Teller.claims.cpp claims of the exchange, of every state of a keg that
keeps Kegs's laws: each end's state is over one, and of a keg nothing is known here but those laws
(through what is claimed and proved of a bay, a member of the ends' own domain). Nothing here is
trusted, and nothing here says what is owed: that is `Asker_TellerClaims.Owed`. -/

set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Asker_TellerClaims
namespace Proof

section
variable {Keg_S : Type} [Keg.ABI Keg_S] [laws_Keg : Keg.Laws Keg_S]
include laws_Keg

/-- A teller made: it keeps its invariant, and has told nothing. -/
theorem teller_new : ∃ b, Teller.new (Keg_S := Keg_S) = some b ∧ Teller.Inv (Keg_S := Keg_S) b ∧ b.told_ = 0#64 := by
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (Teller.Proof.new_safe (Keg_S := Keg_S))
  refine ⟨b, hb, Teller.Proof.new_inv b hb, ?_⟩
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (Bay.Proof.new_safe (Keg_S := Keg_S))
  simp [Teller.new, Teller.raw, hy] at hb
  subst hb
  rfl

/-- A teller handed anything: it is as it was, or it was asked, and then it has told that its bay is
full, and says so. That a bay refilled is full is claimed and proved of a bay (BayClaims), of Kegs's
law of a keg filled: nothing here is of a keg's model. -/
theorem teller_receives (t : Teller Keg_S) (ht : Teller.Inv (Keg_S := Keg_S) t) (got : Network.Term) :
    ∃ t' r, Teller.receive (Keg_S := Keg_S) t got = some (t', r) ∧ Teller.Inv (Keg_S := Keg_S) t' ∧
      ((t' = t ∧ ¬ (((Network.Ops.is_pub (Network.Ops.first got)) = true ∧ (Network.Ops.is_pub (Network.Ops.second got)) = true) ∧ (Network.Ops.number (Network.Ops.first got)) = 1#64)) ∨
       ((((Network.Ops.is_pub (Network.Ops.first got)) = true ∧ (Network.Ops.is_pub (Network.Ops.second got)) = true) ∧ (Network.Ops.number (Network.Ops.first got)) = 1#64) ∧ t'.told_ = 2000#64 ∧
        r = Network.Ops.pair (Network.Ops.pub 2#64) (Network.Ops.pub 2000#64))) := by
  obtain ⟨b2, hb2, ⟨l, hl, rfl⟩, -⟩ := (BayClaims.Proof.refilled_is_full (Keg_S := Keg_S)).1 t.bay ht.1
  have hbi := Bay.Proof.refill_inv t.bay b2 () ht.1 hb2
  by_cases c1 : ((Network.Ops.is_pub (Network.Ops.first got)) = true ∧ (Network.Ops.is_pub (Network.Ops.second got)) = true)
  · by_cases c2 : (Network.Ops.number (Network.Ops.first got)) = 1#64
    · refine ⟨{ t with bay := b2, told_ := 2000#64 }, _, ?_, ⟨hbi, trivial⟩, .inr ⟨⟨c1, c2⟩, rfl, rfl⟩⟩
      simp [Teller.receive, c1, c2, hb2, hl]
    · exact ⟨t, (Network.Ops.pair (Network.Ops.pub 0#64) (Network.Ops.pub 0#64)), by simp [Teller.receive, c1, c2], ht, .inl ⟨rfl, fun h => c2 h.2⟩⟩
  · exact ⟨t, (Network.Ops.pair (Network.Ops.pub 0#64) (Network.Ops.pub 0#64)), by simp [Teller.receive, c1], ht, .inl ⟨rfl, fun h => c1 h.1⟩⟩

/-- An asker that acts: it asks. -/
theorem asker_acts (a : Asker Keg_S) (ha : Asker.Inv (Keg_S := Keg_S) a) (g : Network.Term) :
    ∃ a' n, Asker.act (Keg_S := Keg_S) a g = some (a', Network.Ops.pair (Network.Ops.pub 1#64) (Network.Ops.pub n)) := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (Bay.Proof.refill_safe a.bay ha.1)
  have hvi := Bay.Proof.refill_inv a.bay v.1 v.2 ha.1 hv
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp (Bay.Proof.level_safe v.1 hvi)
  exact ⟨{ a with bay := v.1 }, l.2.setWidth 64, by simp [Asker.act, hv, hl]⟩

/-- What is asked is a question. -/
theorem question (n : BitVec 64) : (((Network.Ops.is_pub (Network.Ops.first (Network.Ops.pair (Network.Ops.pub 1#64) (Network.Ops.pub n)))) = true ∧ (Network.Ops.is_pub (Network.Ops.second (Network.Ops.pair (Network.Ops.pub 1#64) (Network.Ops.pub n)))) = true) ∧ (Network.Ops.number (Network.Ops.first (Network.Ops.pair (Network.Ops.pub 1#64) (Network.Ops.pub n)))) = 1#64) := by
  simp [Network.Ops.first, Network.Ops.second, Network.Ops.is_pub, Network.Ops.number, Network.Ops.pair, Network.Ops.pub]

/-- In every run, the teller keeps its invariant, and has told nothing or that its bay is full. -/
theorem teller_told : ∀ w : Network.World (Asker Keg_S) (Teller Keg_S),
    Network.Reach (Asker_Teller.asker (Keg_S := Keg_S)) (Asker_Teller.teller (Keg_S := Keg_S)) w →
      Teller.Inv (Keg_S := Keg_S) w.b ∧ (w.b.told_ = 0#64 ∨ w.b.told_ = 2000#64) := by
  intro w h
  induction h with
  | start sa sb =>
    obtain ⟨b, hb, hi, h0⟩ := teller_new (Keg_S := Keg_S)
    simp [Asker_Teller.teller, hb] at sb
    subst sb
    exact ⟨hi, .inl h0⟩
  | to_a _ _ _ ih => exact ih
  | @to_b w t x b' out _ _ hr ih =>
    obtain ⟨t', r, hrt, hi, hc⟩ := teller_receives w.b ih.1 t
    simp [Asker_Teller.teller, hrt] at hr
    obtain ⟨rfl, -⟩ := hr
    refine ⟨hi, ?_⟩
    rcases hc with ⟨rfl, -⟩ | ⟨-, h2, -⟩
    · exact ih.2
    · exact .inr h2
  | a_acts _ _ ih => exact ih
  | @b_acts w i b' out _ ha ih =>
    simp [Asker_Teller.teller, Teller.act] at ha
    obtain ⟨rfl, -⟩ := ha
    exact ih

theorem accepts : Network.Accepts (Asker_Teller.asker (Keg_S := Keg_S)) (Asker_Teller.teller (Keg_S := Keg_S)) := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (Asker.Proof.new_safe (Keg_S := Keg_S))
  obtain ⟨a', n, hact⟩ := asker_acts a (Asker.Proof.new_inv a ha) (Network.given 0)
  obtain ⟨b, hb, hi, h0⟩ := teller_new (Keg_S := Keg_S)
  obtain ⟨b', r, hrt, -, hc⟩ := teller_receives b hi (Network.Ops.pair (Network.Ops.pub 1#64) (Network.Ops.pub n))
  rcases hc with ⟨-, hn⟩ | ⟨-, h2, -⟩
  · exact absurd (question (Keg_S := Keg_S) n) hn
  · have h1 : (Asker_Teller.asker (Keg_S := Keg_S)).act a 0 = some (a', [Network.Ops.pair (Network.Ops.pub 1#64) (Network.Ops.pub n)]) := by
      simp [Asker_Teller.asker, hact]
    have h3 : (Asker_Teller.teller (Keg_S := Keg_S)).receive b 0 (Network.Ops.pair (Network.Ops.pub 1#64) (Network.Ops.pub n)) = some (b', [r]) := by
      simp [Asker_Teller.teller, hrt]
    refine Network.accepts_a_to_b (x := 0) ha hb h1 List.mem_cons_self h3 ?_
    intro h; rw [h, h0] at h2; exact absurd h2 (by decide)

theorem the_teller_tells_nothing_or_full : 
    ∀ «w» : Network.World (Asker Keg_S) (Teller Keg_S), Network.Reach (Asker_Teller.asker (Keg_S := Keg_S)) (Asker_Teller.teller (Keg_S := Keg_S)) «w» →
      Network.Holds ((((Teller.«told» (Keg_S := Keg_S) «w».b).map (·.2)) >>= fun «·1» => some ((«·1» = (0#64)))) >>= fun «·3» => ((((Teller.«told» (Keg_S := Keg_S) «w».b).map (·.2)) >>= fun «·2» => some ((«·2» = (2000#64)))) >>= fun «·4» => some ((«·3» ∨ «·4»)))) := by
  intro w h
  have := (teller_told w h).2
  simp [Network.Holds, Network.After, Teller.told]
  exact this

theorem what_is_asked_is_answered : 
    Network.After (Asker.new (Keg_S := Keg_S)) fun «a» =>
      Network.After (Teller.new (Keg_S := Keg_S)) fun «t» =>
      Network.After (Asker.«act» (Keg_S := Keg_S) «a» (Network.Ops.pub (7#64))) fun («a», «m») =>
      Network.After (Teller.«receive» (Keg_S := Keg_S) «t» «m») fun («t», «r») =>
      Network.Holds ((((Teller.«told» (Keg_S := Keg_S) «t»).map (·.2)) >>= fun «·1» => some ((«·1» = (2000#64)))) >>= fun «·2» => some (((«r» = (Network.Ops.pair (Network.Ops.pub (2#64)) (Network.Ops.pub (2000#64)))) ∧ «·2»))) := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (Asker.Proof.new_safe (Keg_S := Keg_S))
  obtain ⟨a', n, hact⟩ := asker_acts a (Asker.Proof.new_inv a ha) (Network.Ops.pub (7#64))
  obtain ⟨b, hb, hi, -⟩ := teller_new (Keg_S := Keg_S)
  obtain ⟨b', r, hrt, -, hc⟩ := teller_receives b hi (Network.Ops.pair (Network.Ops.pub 1#64) (Network.Ops.pub n))
  rcases hc with ⟨-, hn⟩ | ⟨-, h2, hr⟩
  · exact absurd (question (Keg_S := Keg_S) n) hn
  · simp [Network.After, Network.Holds, ha, hb, hact, hrt, Teller.told, h2, hr]

end

/-- Everything owed, of every implementation of what the ends use that keeps its laws. -/
theorem owed : Asker_TellerClaims.Owed :=
  fun Keg_S _ _ => { «an honest run accepts» := accepts (Keg_S := Keg_S), «the_teller_tells_nothing_or_full» := the_teller_tells_nothing_or_full (Keg_S := Keg_S), «what_is_asked_is_answered» := what_is_asked_is_answered (Keg_S := Keg_S) }

end Proof
end Asker_TellerClaims
