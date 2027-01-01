import Asker_TellerClaimsOwed
import NetworkFacts
import BayClaimsProof
import AskerProof
import TellerProof

/-! The proof of what claims/Asker_Teller.claims.cpp claims of the exchange, of every state of a keg that
keeps Kegs's laws: each end's state is over one, and of a keg nothing is known here but those laws
(through what is claimed and proved of a bay, a member of the ends' own domain). Nothing here is
trusted, and nothing here says what is owed: that is `Asker_TellerClaims.Owed`. Each end has a keg's state of its own (`Keg_A`, `Keg_B`): the two are two programs, and nothing here relates
their kegs but what they send. A lemma of one end is of any state (`Keg_S`). -/

set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Asker_TellerClaims
namespace Proof

/-- A head of one byte is the number it is (the codec, Slip). -/
theorem decode_one (b : BitVec 8) : Asker_Teller.codec.decode [b] = some b.toNat := by
  have := b.isLt
  simp [Asker_Teller.codec, Asker_Teller.decode, Slip.new, Slip.raw, Slip.load, Slip.number, Prooc.Bytes.byte, bind, Option.bind]
  omega

/-- What a wire end writes of a term `pair (pub k) y`, k under 256, is that term, read through the codec. -/
theorem written (k : BitVec 64) (y : Network.Term) (hk : k.toNat < 256) :
    Asker_Teller.codec.term ([k.setWidth 8], y) = Network.Ops.pair (Network.Ops.pub k) y := by
  simp [Network.Codec.term, decode_one, Network.Ops.pair, Network.Ops.pub]
  omega

/-- A datagram of a one-byte head is, read through the codec, its number beside its body. -/
theorem read_one (b : BitVec 8) (y : Network.Term) :
    Asker_Teller.codec.term ([b], y) = Network.Ops.pair (Network.Ops.pub (b.setWidth 64)) y := by
  have := b.isLt
  simp [Network.Codec.term, decode_one, Network.Ops.pair, Network.Ops.pub]
  omega

theorem length_one {l : List (BitVec 8)} (h : l.length = 1) : ∃ b, l = [b] := by
  match l, h with
  | [b], _ => exact ⟨b, rfl⟩

/-- The head and the body of what a wire end sends: of a term `pair (pub k) y`, k and y. -/
theorem head_of (k : BitVec 64) (y : Network.Term) :
    Network.Ops.number (Network.Ops.first (Network.Ops.pair (Network.Ops.pub k) y)) = k ∧
    Network.Ops.second (Network.Ops.pair (Network.Ops.pub k) y) = y := by
  simp [Network.Ops.number, Network.Ops.first, Network.Ops.second, Network.Ops.pair, Network.Ops.pub]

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

/-- Asker's `write_head`, lent the blank window: the end as it was, and the one byte written. -/
theorem asker_head (s : Asker Keg_S) (n : BitVec 64) :
    ∃ o, Asker.write_head (Keg_S := Keg_S) s n Asker_Teller.blank = some (s, ((), o)) ∧ o.bytes.toList = [n.setWidth 8] := by
  simp [Asker.write_head, Asker_Teller.blank, Prooc.Bytes.size, Prooc.Bytes.write]

/-- Teller's `write_head`, lent the blank window: the end as it was, and the one byte written. -/
theorem teller_head (s : Teller Keg_S) (n : BitVec 64) :
    ∃ o, Teller.write_head (Keg_S := Keg_S) s n Asker_Teller.blank = some (s, ((), o)) ∧ o.bytes.toList = [n.setWidth 8] := by
  simp [Teller.write_head, Asker_Teller.blank, Prooc.Bytes.size, Prooc.Bytes.write]

/-- Asker, as a wire end, handed a datagram of a one-byte head: what it does handed that datagram's term, and
what that sends written as a datagram (forward: of what `receive` gives). -/
theorem asker_takes (s s' : Asker Keg_S) (x : Nat) (b : BitVec 8) (y t : Network.Term)
    (h : Asker.receive (Keg_S := Keg_S) s (Network.Ops.pair (Network.Ops.pub (b.setWidth 64)) y) = some (s', t)) :
    (Asker_Teller.wireAsker (Keg_S := Keg_S)).receive s x ([b], y) = some (s', [([(Network.Ops.number (Network.Ops.first t)).setWidth 8], Network.Ops.second t)]) := by
  obtain ⟨o, ho, hb⟩ := asker_head s' (Network.Ops.number (Network.Ops.first t))
  simp [Asker_Teller.wireAsker, Asker.take, Prooc.Bytes.byte, h, ho, hb]

/-- And back: what it gave, handed such a datagram, `receive` gave. -/
theorem asker_took (s s' : Asker Keg_S) (x : Nat) (b : BitVec 8) (y : Network.Term) (out : List Network.Datagram)
    (h : (Asker_Teller.wireAsker (Keg_S := Keg_S)).receive s x ([b], y) = some (s', out)) :
    ∃ t, Asker.receive (Keg_S := Keg_S) s (Network.Ops.pair (Network.Ops.pub (b.setWidth 64)) y) = some (s', t) ∧
      out = [([(Network.Ops.number (Network.Ops.first t)).setWidth 8], Network.Ops.second t)] := by
  cases hr : Asker.receive (Keg_S := Keg_S) s (Network.Ops.pair (Network.Ops.pub (b.setWidth 64)) y) with
  | none => simp [Asker_Teller.wireAsker, Asker.take, Prooc.Bytes.byte, hr] at h
  | some v =>
    rw [asker_takes s v.1 x b y v.2 hr] at h
    simp at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨v.2, rfl, rfl⟩

/-- Asker, as a wire end, acting: what `act` sends, written as a datagram. -/
theorem asker_sends (s s' : Asker Keg_S) (i : Nat) (t : Network.Term)
    (h : Asker.act (Keg_S := Keg_S) s (Network.given i) = some (s', t)) :
    (Asker_Teller.wireAsker (Keg_S := Keg_S)).act s i = some (s', [([(Network.Ops.number (Network.Ops.first t)).setWidth 8], Network.Ops.second t)]) := by
  obtain ⟨o, ho, hb⟩ := asker_head s' (Network.Ops.number (Network.Ops.first t))
  simp [Asker_Teller.wireAsker, Asker.send, h, ho, hb]

theorem asker_sent (s s' : Asker Keg_S) (i : Nat) (out : List Network.Datagram)
    (h : (Asker_Teller.wireAsker (Keg_S := Keg_S)).act s i = some (s', out)) :
    ∃ t, Asker.act (Keg_S := Keg_S) s (Network.given i) = some (s', t) ∧
      out = [([(Network.Ops.number (Network.Ops.first t)).setWidth 8], Network.Ops.second t)] := by
  cases hr : Asker.act (Keg_S := Keg_S) s (Network.given i) with
  | none => simp [Asker_Teller.wireAsker, Asker.send, hr] at h
  | some v =>
    rw [asker_sends s v.1 i v.2 hr] at h
    simp at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨v.2, rfl, rfl⟩

/-- Teller, as a wire end, handed a datagram of a one-byte head: what it does handed that datagram's term, and
what that sends written as a datagram (forward: of what `receive` gives). -/
theorem teller_takes (s s' : Teller Keg_S) (x : Nat) (b : BitVec 8) (y t : Network.Term)
    (h : Teller.receive (Keg_S := Keg_S) s (Network.Ops.pair (Network.Ops.pub (b.setWidth 64)) y) = some (s', t)) :
    (Asker_Teller.wireTeller (Keg_S := Keg_S)).receive s x ([b], y) = some (s', [([(Network.Ops.number (Network.Ops.first t)).setWidth 8], Network.Ops.second t)]) := by
  obtain ⟨o, ho, hb⟩ := teller_head s' (Network.Ops.number (Network.Ops.first t))
  simp [Asker_Teller.wireTeller, Teller.take, Prooc.Bytes.byte, h, ho, hb]

/-- And back: what it gave, handed such a datagram, `receive` gave. -/
theorem teller_took (s s' : Teller Keg_S) (x : Nat) (b : BitVec 8) (y : Network.Term) (out : List Network.Datagram)
    (h : (Asker_Teller.wireTeller (Keg_S := Keg_S)).receive s x ([b], y) = some (s', out)) :
    ∃ t, Teller.receive (Keg_S := Keg_S) s (Network.Ops.pair (Network.Ops.pub (b.setWidth 64)) y) = some (s', t) ∧
      out = [([(Network.Ops.number (Network.Ops.first t)).setWidth 8], Network.Ops.second t)] := by
  cases hr : Teller.receive (Keg_S := Keg_S) s (Network.Ops.pair (Network.Ops.pub (b.setWidth 64)) y) with
  | none => simp [Asker_Teller.wireTeller, Teller.take, Prooc.Bytes.byte, hr] at h
  | some v =>
    rw [teller_takes s v.1 x b y v.2 hr] at h
    simp at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨v.2, rfl, rfl⟩

/-- Teller, as a wire end, acting: what `act` sends, written as a datagram. -/
theorem teller_sends (s s' : Teller Keg_S) (i : Nat) (t : Network.Term)
    (h : Teller.act (Keg_S := Keg_S) s (Network.given i) = some (s', t)) :
    (Asker_Teller.wireTeller (Keg_S := Keg_S)).act s i = some (s', [([(Network.Ops.number (Network.Ops.first t)).setWidth 8], Network.Ops.second t)]) := by
  obtain ⟨o, ho, hb⟩ := teller_head s' (Network.Ops.number (Network.Ops.first t))
  simp [Asker_Teller.wireTeller, Teller.send, h, ho, hb]

theorem teller_sent (s s' : Teller Keg_S) (i : Nat) (out : List Network.Datagram)
    (h : (Asker_Teller.wireTeller (Keg_S := Keg_S)).act s i = some (s', out)) :
    ∃ t, Teller.act (Keg_S := Keg_S) s (Network.given i) = some (s', t) ∧
      out = [([(Network.Ops.number (Network.Ops.first t)).setWidth 8], Network.Ops.second t)] := by
  cases hr : Teller.act (Keg_S := Keg_S) s (Network.given i) with
  | none => simp [Asker_Teller.wireTeller, Teller.send, hr] at h
  | some v =>
    rw [teller_sends s v.1 i v.2 hr] at h
    simp at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨v.2, rfl, rfl⟩

/-- What an end sends is a number under 256 beside a body: so its head, one byte, is the whole number. -/
theorem asker_answers (s s' : Asker Keg_S) (got t : Network.Term) (h : Asker.receive (Keg_S := Keg_S) s got = some (s', t)) :
    ∃ k y, t = Network.Ops.pair (Network.Ops.pub k) y ∧ k.toNat < 256 := by
  by_cases c1 : ((Network.Ops.is_pub (Network.Ops.first got)) = true ∧ (Network.Ops.is_pub (Network.Ops.second got)) = true)
  · by_cases c2 : (Network.Ops.number (Network.Ops.first got)) = 2#64
    · simp [Asker.receive, c1, c2] at h
      exact ⟨0#64, _, h.2.symm, by decide⟩
    · simp [Asker.receive, c1, c2] at h
      exact ⟨0#64, _, h.2.symm, by decide⟩
  · simp [Asker.receive, c1] at h
    exact ⟨0#64, _, h.2.symm, by decide⟩

theorem asker_asks (s s' : Asker Keg_S) (g t : Network.Term) (h : Asker.act (Keg_S := Keg_S) s g = some (s', t)) :
    ∃ k y, t = Network.Ops.pair (Network.Ops.pub k) y ∧ k.toNat < 256 := by
  cases hr : Bay.refill (Keg_S := Keg_S) s.bay with
  | none => simp [Asker.act, hr] at h
  | some v =>
    cases hl : Bay.level (Keg_S := Keg_S) v.1 with
    | none => simp [Asker.act, hr, hl] at h
    | some l =>
      simp [Asker.act, hr, hl] at h
      exact ⟨1#64, _, h.2.symm, by decide⟩

theorem teller_answers (s s' : Teller Keg_S) (got t : Network.Term) (h : Teller.receive (Keg_S := Keg_S) s got = some (s', t)) :
    ∃ k y, t = Network.Ops.pair (Network.Ops.pub k) y ∧ k.toNat < 256 := by
  by_cases c1 : ((Network.Ops.is_pub (Network.Ops.first got)) = true ∧ (Network.Ops.is_pub (Network.Ops.second got)) = true)
  · by_cases c2 : (Network.Ops.number (Network.Ops.first got)) = 1#64
    · cases hr : Bay.refill (Keg_S := Keg_S) s.bay with
      | none => simp [Teller.receive, c1, c2, hr] at h
      | some v =>
        cases hl : Bay.level (Keg_S := Keg_S) v.1 with
        | none => simp [Teller.receive, c1, c2, hr, hl] at h
        | some l =>
          simp [Teller.receive, c1, c2, hr, hl] at h
          exact ⟨2#64, _, h.2.symm, by decide⟩
    · simp [Teller.receive, c1, c2] at h
      exact ⟨0#64, _, h.2.symm, by decide⟩
  · simp [Teller.receive, c1] at h
    exact ⟨0#64, _, h.2.symm, by decide⟩

theorem teller_idles (s s' : Teller Keg_S) (g t : Network.Term) (h : Teller.act (Keg_S := Keg_S) s g = some (s', t)) :
    ∃ k y, t = Network.Ops.pair (Network.Ops.pub k) y ∧ k.toNat < 256 := by
  simp [Teller.act] at h
  exact ⟨0#64, _, h.2.symm, by decide⟩

end

section
variable {Keg_A : Type} [Keg.ABI Keg_A] [laws_Keg_A : Keg.Laws Keg_A]
variable {Keg_B : Type} [Keg.ABI Keg_B] [laws_Keg_B : Keg.Laws Keg_B]
include laws_Keg_A laws_Keg_B

/-- In every run, the teller keeps its invariant, and has told nothing or that its bay is full. -/
theorem teller_told : ∀ w : Network.World (Asker Keg_A) (Teller Keg_B),
    Network.Reach (Asker_Teller.asker (Keg_S := Keg_A)) (Asker_Teller.teller (Keg_S := Keg_B)) w →
      Teller.Inv (Keg_S := Keg_B) w.b ∧ (w.b.told_ = 0#64 ∨ w.b.told_ = 2000#64) := by
  intro w h
  induction h with
  | start sa sb =>
    obtain ⟨b, hb, hi, h0⟩ := teller_new (Keg_S := Keg_B)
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

theorem accepts : Network.Accepts (Asker_Teller.asker (Keg_S := Keg_A)) (Asker_Teller.teller (Keg_S := Keg_B)) := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (Asker.Proof.new_safe (Keg_S := Keg_A))
  obtain ⟨a', n, hact⟩ := asker_acts a (Asker.Proof.new_inv a ha) (Network.given 0)
  obtain ⟨b, hb, hi, h0⟩ := teller_new (Keg_S := Keg_B)
  obtain ⟨b', r, hrt, -, hc⟩ := teller_receives b hi (Network.Ops.pair (Network.Ops.pub 1#64) (Network.Ops.pub n))
  rcases hc with ⟨-, hn⟩ | ⟨-, h2, -⟩
  · exact absurd (question (Keg_S := Keg_A) n) hn
  · have h1 : (Asker_Teller.asker (Keg_S := Keg_A)).act a 0 = some (a', [Network.Ops.pair (Network.Ops.pub 1#64) (Network.Ops.pub n)]) := by
      simp [Asker_Teller.asker, hact]
    have h3 : (Asker_Teller.teller (Keg_S := Keg_B)).receive b 0 (Network.Ops.pair (Network.Ops.pub 1#64) (Network.Ops.pub n)) = some (b', [r]) := by
      simp [Asker_Teller.teller, hrt]
    refine Network.accepts_a_to_b (x := 0) ha hb h1 List.mem_cons_self h3 ?_
    intro h; rw [h, h0] at h2; exact absurd h2 (by decide)

theorem wireAsker_start : (Asker_Teller.wireAsker (Keg_S := Keg_A)).start = (Asker_Teller.asker (Keg_S := Keg_A)).start := by
  rfl

theorem wireAsker_receive : ∀ s x d s' out, (Asker_Teller.wireAsker (Keg_S := Keg_A)).receive s x d = some (s', out) → Asker_Teller.codec.decode d.1 ≠ none → (Asker_Teller.asker (Keg_S := Keg_A)).receive s x (Asker_Teller.codec.term d) = some (s', out.map Asker_Teller.codec.term) := by
  intro s x d s' out h hd
  obtain ⟨l, y⟩ := d
  have hl : l.length = 1 := by
    apply Classical.byContradiction
    intro c
    simp [Asker_Teller.codec, Asker_Teller.decode, c] at hd
  obtain ⟨b, rfl⟩ := length_one hl
  obtain ⟨t, ht, rfl⟩ := asker_took s s' x b y out h
  obtain ⟨k, y', rfl, hk⟩ := asker_answers s s' _ t ht
  simp [Asker_Teller.asker, read_one, ht, (head_of k y').1, (head_of k y').2, written k y' hk]

theorem wireAsker_garbage : ∀ s x d s' out, (Asker_Teller.wireAsker (Keg_S := Keg_A)).receive s x d = some (s', out) → Asker_Teller.codec.decode d.1 = none → s' = s ∧ out = [] := by
  first | (intros; simp only [Asker.Inv, Asker.raw, Asker.new, Asker.act, Asker.receive, Asker.write_head, Asker.take, Asker.send, Asker.last, Bay.Inv, Bay.raw, Bay.new, Bay.level, Bay.refill, Teller.Inv, Teller.raw, Teller.new, Teller.receive, Teller.act, Teller.write_head, Teller.take, Teller.send, Teller.told, Teller.level, Slip.Inv, Slip.raw, Slip.new, Slip.load, Slip.number, Asker_Teller.asker, Asker_Teller.teller, Asker_Teller.decode, Asker_Teller.codec, Asker_Teller.blank, Asker_Teller.wireAsker, Asker_Teller.wireTeller, Network.Ops.pub, Network.Ops.key, Network.Ops.pair, Network.Ops.first, Network.Ops.second, Network.Ops.is_pub, Network.Ops.number, Network.Ops.«seal», Network.Ops.opens, Network.Ops.opened, Network.Ops.opened_in, Network.given, Network.Codec.term, Network.Codec.handed, Network.Holds, Network.After, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, bind, Option.bind, pure, Option.map] at *; repeat (first | split at * | split); all_goals (try simp_all [Asker.Inv, Asker.raw, Asker.new, Asker.act, Asker.receive, Asker.write_head, Asker.take, Asker.send, Asker.last, Bay.Inv, Bay.raw, Bay.new, Bay.level, Bay.refill, Teller.Inv, Teller.raw, Teller.new, Teller.receive, Teller.act, Teller.write_head, Teller.take, Teller.send, Teller.told, Teller.level, Slip.Inv, Slip.raw, Slip.new, Slip.load, Slip.number, Asker_Teller.asker, Asker_Teller.teller, Asker_Teller.decode, Asker_Teller.codec, Asker_Teller.blank, Asker_Teller.wireAsker, Asker_Teller.wireTeller, Network.Ops.pub, Network.Ops.key, Network.Ops.pair, Network.Ops.first, Network.Ops.second, Network.Ops.is_pub, Network.Ops.number, Network.Ops.«seal», Network.Ops.opens, Network.Ops.opened, Network.Ops.opened_in, Network.given, Network.Codec.term, Network.Codec.handed, Network.Holds, Network.After, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def]); all_goals grind) | (intros; simp_all [Asker.Inv, Asker.raw, Asker.new, Asker.act, Asker.receive, Asker.write_head, Asker.take, Asker.send, Asker.last, Bay.Inv, Bay.raw, Bay.new, Bay.level, Bay.refill, Teller.Inv, Teller.raw, Teller.new, Teller.receive, Teller.act, Teller.write_head, Teller.take, Teller.send, Teller.told, Teller.level, Slip.Inv, Slip.raw, Slip.new, Slip.load, Slip.number, Asker_Teller.asker, Asker_Teller.teller, Asker_Teller.decode, Asker_Teller.codec, Asker_Teller.blank, Asker_Teller.wireAsker, Asker_Teller.wireTeller, Network.Ops.pub, Network.Ops.key, Network.Ops.pair, Network.Ops.first, Network.Ops.second, Network.Ops.is_pub, Network.Ops.number, Network.Ops.«seal», Network.Ops.opens, Network.Ops.opened, Network.Ops.opened_in, Network.given, Network.Codec.term, Network.Codec.handed, Network.Holds, Network.After, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind)

theorem wireAsker_act : ∀ s i s' out, (Asker_Teller.wireAsker (Keg_S := Keg_A)).act s i = some (s', out) → (Asker_Teller.asker (Keg_S := Keg_A)).act s i = some (s', out.map Asker_Teller.codec.term) := by
  intro s i s' out h
  obtain ⟨t, ht, rfl⟩ := asker_sent s s' i out h
  obtain ⟨k, y', rfl, hk⟩ := asker_asks s s' _ t ht
  simp [Asker_Teller.asker, ht, (head_of k y').1, (head_of k y').2, written k y' hk]

theorem wireTeller_start : (Asker_Teller.wireTeller (Keg_S := Keg_B)).start = (Asker_Teller.teller (Keg_S := Keg_B)).start := by
  rfl

theorem wireTeller_receive : ∀ s x d s' out, (Asker_Teller.wireTeller (Keg_S := Keg_B)).receive s x d = some (s', out) → Asker_Teller.codec.decode d.1 ≠ none → (Asker_Teller.teller (Keg_S := Keg_B)).receive s x (Asker_Teller.codec.term d) = some (s', out.map Asker_Teller.codec.term) := by
  intro s x d s' out h hd
  obtain ⟨l, y⟩ := d
  have hl : l.length = 1 := by
    apply Classical.byContradiction
    intro c
    simp [Asker_Teller.codec, Asker_Teller.decode, c] at hd
  obtain ⟨b, rfl⟩ := length_one hl
  obtain ⟨t, ht, rfl⟩ := teller_took s s' x b y out h
  obtain ⟨k, y', rfl, hk⟩ := teller_answers s s' _ t ht
  simp [Asker_Teller.teller, read_one, ht, (head_of k y').1, (head_of k y').2, written k y' hk]

theorem wireTeller_garbage : ∀ s x d s' out, (Asker_Teller.wireTeller (Keg_S := Keg_B)).receive s x d = some (s', out) → Asker_Teller.codec.decode d.1 = none → s' = s ∧ out = [] := by
  first | (intros; simp only [Asker.Inv, Asker.raw, Asker.new, Asker.act, Asker.receive, Asker.write_head, Asker.take, Asker.send, Asker.last, Bay.Inv, Bay.raw, Bay.new, Bay.level, Bay.refill, Teller.Inv, Teller.raw, Teller.new, Teller.receive, Teller.act, Teller.write_head, Teller.take, Teller.send, Teller.told, Teller.level, Slip.Inv, Slip.raw, Slip.new, Slip.load, Slip.number, Asker_Teller.asker, Asker_Teller.teller, Asker_Teller.decode, Asker_Teller.codec, Asker_Teller.blank, Asker_Teller.wireAsker, Asker_Teller.wireTeller, Network.Ops.pub, Network.Ops.key, Network.Ops.pair, Network.Ops.first, Network.Ops.second, Network.Ops.is_pub, Network.Ops.number, Network.Ops.«seal», Network.Ops.opens, Network.Ops.opened, Network.Ops.opened_in, Network.given, Network.Codec.term, Network.Codec.handed, Network.Holds, Network.After, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, bind, Option.bind, pure, Option.map] at *; repeat (first | split at * | split); all_goals (try simp_all [Asker.Inv, Asker.raw, Asker.new, Asker.act, Asker.receive, Asker.write_head, Asker.take, Asker.send, Asker.last, Bay.Inv, Bay.raw, Bay.new, Bay.level, Bay.refill, Teller.Inv, Teller.raw, Teller.new, Teller.receive, Teller.act, Teller.write_head, Teller.take, Teller.send, Teller.told, Teller.level, Slip.Inv, Slip.raw, Slip.new, Slip.load, Slip.number, Asker_Teller.asker, Asker_Teller.teller, Asker_Teller.decode, Asker_Teller.codec, Asker_Teller.blank, Asker_Teller.wireAsker, Asker_Teller.wireTeller, Network.Ops.pub, Network.Ops.key, Network.Ops.pair, Network.Ops.first, Network.Ops.second, Network.Ops.is_pub, Network.Ops.number, Network.Ops.«seal», Network.Ops.opens, Network.Ops.opened, Network.Ops.opened_in, Network.given, Network.Codec.term, Network.Codec.handed, Network.Holds, Network.After, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def]); all_goals grind) | (intros; simp_all [Asker.Inv, Asker.raw, Asker.new, Asker.act, Asker.receive, Asker.write_head, Asker.take, Asker.send, Asker.last, Bay.Inv, Bay.raw, Bay.new, Bay.level, Bay.refill, Teller.Inv, Teller.raw, Teller.new, Teller.receive, Teller.act, Teller.write_head, Teller.take, Teller.send, Teller.told, Teller.level, Slip.Inv, Slip.raw, Slip.new, Slip.load, Slip.number, Asker_Teller.asker, Asker_Teller.teller, Asker_Teller.decode, Asker_Teller.codec, Asker_Teller.blank, Asker_Teller.wireAsker, Asker_Teller.wireTeller, Network.Ops.pub, Network.Ops.key, Network.Ops.pair, Network.Ops.first, Network.Ops.second, Network.Ops.is_pub, Network.Ops.number, Network.Ops.«seal», Network.Ops.opens, Network.Ops.opened, Network.Ops.opened_in, Network.given, Network.Codec.term, Network.Codec.handed, Network.Holds, Network.After, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind)

theorem wireTeller_act : ∀ s i s' out, (Asker_Teller.wireTeller (Keg_S := Keg_B)).act s i = some (s', out) → (Asker_Teller.teller (Keg_S := Keg_B)).act s i = some (s', out.map Asker_Teller.codec.term) := by
  intro s i s' out h
  obtain ⟨t, ht, rfl⟩ := teller_sent s s' i out h
  obtain ⟨k, y', rfl, hk⟩ := teller_idles s s' _ t ht
  simp [Asker_Teller.teller, ht, (head_of k y').1, (head_of k y').2, written k y' hk]

theorem datagrams_accept : Network.Codec.Accepts Asker_Teller.codec (Asker_Teller.wireAsker (Keg_S := Keg_A)) (Asker_Teller.wireTeller (Keg_S := Keg_B)) := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (Asker.Proof.new_safe (Keg_S := Keg_A))
  obtain ⟨a', n, hact⟩ := asker_acts a (Asker.Proof.new_inv a ha) (Network.given 0)
  obtain ⟨b, hb, hi, h0⟩ := teller_new (Keg_S := Keg_B)
  obtain ⟨b', r, hrt, -, hc⟩ := teller_receives b hi (Network.Ops.pair (Network.Ops.pub 1#64) (Network.Ops.pub n))
  rcases hc with ⟨-, hn⟩ | ⟨-, h2, -⟩
  · exact absurd (question (Keg_S := Keg_A) n) hn
  · have h1 := asker_sends a a' 0 _ hact
    rw [(head_of 1#64 (Network.Ops.pub n)).1, (head_of 1#64 (Network.Ops.pub n)).2] at h1
    have h3 := teller_takes b b' 0 (BitVec.setWidth 8 1#64) (Network.Ops.pub n) r hrt
    refine Network.Codec.accepts_a_to_b (x := 0) ha hb h1 List.mem_cons_self h3 ?_
    intro h; rw [h, h0] at h2; exact absurd h2 (by decide)

theorem the_teller_tells_nothing_or_full : 
    ∀ «w» : Network.World (Asker Keg_A) (Teller Keg_B), Network.Reach (Asker_Teller.asker (Keg_S := Keg_A)) (Asker_Teller.teller (Keg_S := Keg_B)) «w» →
      Network.Holds ((((Teller.«told» (Keg_S := Keg_B) «w».b).map (·.2)) >>= fun «·1» => some ((«·1» = (0#64)))) >>= fun «·3» => ((((Teller.«told» (Keg_S := Keg_B) «w».b).map (·.2)) >>= fun «·2» => some ((«·2» = (2000#64)))) >>= fun «·4» => some ((«·3» ∨ «·4»)))) := by
  intro w h
  have := (teller_told w h).2
  simp [Network.Holds, Network.After, Teller.told]
  exact this

theorem what_is_asked_is_answered : 
    Network.After (Asker.new (Keg_S := Keg_A)) fun «a» =>
      Network.After (Teller.new (Keg_S := Keg_B)) fun «t» =>
      Network.After (Asker.«act» (Keg_S := Keg_A) «a» (Network.Ops.pub (7#64))) fun («a», «m») =>
      Network.After (Teller.«receive» (Keg_S := Keg_B) «t» «m») fun («t», «r») =>
      Network.Holds ((((Teller.«told» (Keg_S := Keg_B) «t»).map (·.2)) >>= fun «·1» => some ((«·1» = (2000#64)))) >>= fun «·2» => some (((«r» = (Network.Ops.pair (Network.Ops.pub (2#64)) (Network.Ops.pub (2000#64)))) ∧ «·2»))) := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (Asker.Proof.new_safe (Keg_S := Keg_A))
  obtain ⟨a', n, hact⟩ := asker_acts a (Asker.Proof.new_inv a ha) (Network.Ops.pub (7#64))
  obtain ⟨b, hb, hi, -⟩ := teller_new (Keg_S := Keg_B)
  obtain ⟨b', r, hrt, -, hc⟩ := teller_receives b hi (Network.Ops.pair (Network.Ops.pub 1#64) (Network.Ops.pub n))
  rcases hc with ⟨-, hn⟩ | ⟨-, h2, hr⟩
  · exact absurd (question (Keg_S := Keg_A) n) hn
  · simp [Network.After, Network.Holds, ha, hb, hact, hrt, Teller.told, h2, hr]

end

/-- Everything owed, of every implementation of what the ends use that keeps its laws. -/
theorem owed : Asker_TellerClaims.Owed :=
  fun Keg_A _ _ Keg_B _ _ => { «an honest run accepts» := accepts (Keg_A := Keg_A) (Keg_B := Keg_B), «Asker reads datagrams through the codec» := ⟨wireAsker_start (Keg_A := Keg_A) (Keg_B := Keg_B), wireAsker_receive (Keg_A := Keg_A) (Keg_B := Keg_B), wireAsker_garbage (Keg_A := Keg_A) (Keg_B := Keg_B), wireAsker_act (Keg_A := Keg_A) (Keg_B := Keg_B)⟩, «Teller reads datagrams through the codec» := ⟨wireTeller_start (Keg_A := Keg_A) (Keg_B := Keg_B), wireTeller_receive (Keg_A := Keg_A) (Keg_B := Keg_B), wireTeller_garbage (Keg_A := Keg_A) (Keg_B := Keg_B), wireTeller_act (Keg_A := Keg_A) (Keg_B := Keg_B)⟩, «an honest run of datagrams accepts» := datagrams_accept (Keg_A := Keg_A) (Keg_B := Keg_B), «the_teller_tells_nothing_or_full» := the_teller_tells_nothing_or_full (Keg_A := Keg_A) (Keg_B := Keg_B), «what_is_asked_is_answered» := what_is_asked_is_answered (Keg_A := Keg_A) (Keg_B := Keg_B) }

end Proof
end Asker_TellerClaims
