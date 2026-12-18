import Sealer_SinkClaimsOwed
import NetworkFacts

/-! The proof of what claims/Sealer_Sink.claims.cpp claims of the exchange: a DRAFT by draft.py. Nothing
here is trusted, and nothing here says what is owed: that is `Sealer_SinkClaims.Owed`. Each statement was tried
by the automatic proofs; a statement they did not close is `sorry`, marked LEFT, which the audit refuses. -/

set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Sealer_SinkClaims
namespace Proof

theorem partFrame {k n p : Network.Term} {m j : Nat}
    (h : Network.Part (.seal k n p) (.pair (.pub m) (.seal (.secret 0) (.pub m) (.secret j)))) :
    n = .pub m ∧ p = .secret j := by
  cases h with
  | first h => cases h
  | second h =>
    cases h with
    | self => exact ⟨rfl, rfl⟩
    | key h => cases h
    | nonce h => cases h
    | plain h => cases h

/-- What a run keeps: the sealer holds the key, its count is at most 255, and every term sent is
`pub 0` or a frame of a nonce below the count. -/
def Kept (w : Network.World Sealer Sink) : Prop :=
  w.a.cipher = .secret 0 ∧ w.a.count.toNat ≤ 255 ∧
  (∀ s ∈ w.seen, s = Network.Term.pub 0 ∨ ∃ m j, m < w.a.count.toNat ∧
    s = .pair (.pub m) (.seal (.secret 0) (.pub m) (.secret j))) ∧
  Network.SealedOnce w.seen (.secret 0)

theorem oncePub {seen : List Network.Term} (h : Network.SealedOnce seen (.secret 0)) :
    Network.SealedOnce (Network.Term.pub 0 :: seen) (.secret 0) := by
  intro n p q s s' hs hs' hp hq
  simp at hs hs'
  rcases hs with rfl | hs
  · cases hp
  · rcases hs' with rfl | hs'
    · cases hq
    · exact h n p q s s' hs hs' hp hq

theorem keptPub {a : Sealer} {b b' : Sink} {seen ha hb ga gb ha' hb' ga' gb' : List Network.Term}
    (h : Kept { a := a, b := b, seen := seen, handed_a := ha, handed_b := hb, given_a := ga, given_b := gb }) :
    Kept { a := a, b := b', seen := Network.Term.pub 0 :: seen, handed_a := ha', handed_b := hb', given_a := ga', given_b := gb' } := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, ?_, oncePub h4⟩
  intro s hs
  simp at hs
  rcases hs with rfl | hs
  · exact Or.inl rfl
  · exact h3 s hs

theorem kept : ∀ w, Network.Reach Sealer_Sink.sealer Sealer_Sink.sink w → Kept w := by
  intro w h
  induction h with
  | start sa sb =>
    simp [Sealer_Sink.sealer, Sealer.new, Sealer.raw, Network.Ops.key] at sa
    subst sa
    refine ⟨rfl, by simp, ?_, ?_⟩
    · intro s hs; simp at hs
    · intro n p q s s' hs; simp at hs
  | @to_a w t x a' out _ _ r ih =>
    simp [Sealer_Sink.sealer, Sealer.receive, Network.Ops.pub] at r
    obtain ⟨rfl, rfl⟩ := r
    exact keptPub ih
  | @to_b w t x b' out _ _ r ih =>
    simp [Sealer_Sink.sink, Sink.receive, Network.Ops.pub] at r
    obtain ⟨rfl, rfl⟩ := r
    exact keptPub ih
  | @b_acts w i b' out _ r ih =>
    simp [Sealer_Sink.sink, Sink.act, Network.Ops.pub] at r
    obtain ⟨rfl, rfl⟩ := r
    exact keptPub ih
  | @a_acts w i a' out _ r ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    simp only [Sealer_Sink.sealer, Sealer.act, Sealer.act_pre] at r
    by_cases hp : w.a.count < 255#64
    · simp [hp, h1, Network.Ops.pub, Network.Ops.pair, Network.Ops.«seal», Network.given] at r
      obtain ⟨rfl, rfl⟩ := r
      have hlt : w.a.count.toNat < 255 := by
        simpa [BitVec.lt_def] using hp
      have hc : ((w.a.count + 1#64) % 256#64).toNat = w.a.count.toNat + 1 := by
        simp only [BitVec.toNat_umod, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
        omega
      refine ⟨rfl, ?_, ?_, ?_⟩
      · show ((w.a.count + 1#64) % 256#64).toNat ≤ 255
        rw [hc]; omega
      · intro s hs
        simp at hs
        rcases hs with rfl | hs
        · refine Or.inr ⟨w.a.count.toNat, i + 1, ?_, rfl⟩
          show w.a.count.toNat < ((w.a.count + 1#64) % 256#64).toNat
          rw [hc]; omega
        · rcases h3 s hs with e | ⟨m, j, hm, e⟩
          · exact Or.inl e
          · refine Or.inr ⟨m, j, ?_, e⟩
            show m < ((w.a.count + 1#64) % 256#64).toNat
            rw [hc]; omega
      · intro n p q s s' hs hs' hpp hq
        simp at hs hs'
        rcases hs with rfl | hs
        · obtain ⟨e1, e2⟩ := partFrame hpp
          rcases hs' with rfl | hs'
          · obtain ⟨e3, e4⟩ := partFrame hq
            rw [e2, e4]
          · rcases h3 s' hs' with e | ⟨m, j, hm, e⟩
            · rw [e] at hq; cases hq
            · rw [e] at hq
              obtain ⟨e3, e4⟩ := partFrame hq
              rw [e1] at e3
              injection e3 with e5
              omega
        · rcases hs' with rfl | hs'
          · obtain ⟨e3, e4⟩ := partFrame hq
            rcases h3 s hs with e | ⟨m, j, hm, e⟩
            · rw [e] at hpp; cases hpp
            · rw [e] at hpp
              obtain ⟨e1, e2⟩ := partFrame hpp
              rw [e3] at e1
              injection e1 with e5
              omega
          · exact h4 n p q s s' hs hs' hpp hq
    · simp [hp] at r

theorem sent : Network.Sent Sealer_Sink.sealer Sealer_Sink.sink 0 := by
  intro w h
  obtain ⟨h1, h2, h3, h4⟩ := kept w h
  refine ⟨?_, h4⟩
  intro s hs
  rcases h3 s hs with e | ⟨m, j, hm, e⟩
  · rw [e]; simp [Network.Covered]
  · rw [e]; simp [Network.Covered]

theorem accepts : Network.Accepts Sealer_Sink.sealer Sealer_Sink.sink := by
  first | (refine Network.accepts_a_to_b (i := 0) (x := 0) rfl rfl rfl List.mem_cons_self rfl ?_; intro h; simp [Network.Ops.pub, Network.Ops.key, Network.Ops.pair, Network.Ops.first, Network.Ops.second, Network.Ops.is_pub, Network.Ops.number, Network.Ops.«seal», Network.Ops.opens, Network.Ops.opened, Network.Ops.opened_in, Network.given, Network.Codec.term, Network.Codec.handed, Network.Holds, Network.After, Sealer_Sink.sealer, Sealer_Sink.sink, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.Bytes.byte] at h) | (refine Network.accepts_b_to_a (i := 0) (x := 0) rfl rfl rfl List.mem_cons_self rfl ?_; intro h; simp [Network.Ops.pub, Network.Ops.key, Network.Ops.pair, Network.Ops.first, Network.Ops.second, Network.Ops.is_pub, Network.Ops.number, Network.Ops.«seal», Network.Ops.opens, Network.Ops.opened, Network.Ops.opened_in, Network.given, Network.Codec.term, Network.Codec.handed, Network.Holds, Network.After, Sealer_Sink.sealer, Sealer_Sink.sink, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.Bytes.byte] at h)

theorem no_nonce_twice : 
    ∀ «w» : Network.World Sealer Sink, Network.Reach Sealer_Sink.sealer Sealer_Sink.sink «w» →
      (Network.SealedOnce «w».seen Network.Ops.key) := by
  first | (intro w h; have hu := fun t => Network.Sent.unknown sent h (t := t); have ga := Network.Reach.given_a h; have gb := Network.Reach.given_b h; have hc := (sent w h).1; have ho := (sent w h).2; simp only [Network.Ops.key] at *; grind) | (first | (intros; simp only [Sealer.Inv, Sealer.raw, Sealer.new, Sealer.act_pre, Sealer.act, Sealer.receive, Sink.Inv, Sink.raw, Sink.new, Sink.receive, Sink.act, Sealer_Sink.sealer, Sealer_Sink.sink, Network.Ops.pub, Network.Ops.key, Network.Ops.pair, Network.Ops.first, Network.Ops.second, Network.Ops.is_pub, Network.Ops.number, Network.Ops.«seal», Network.Ops.opens, Network.Ops.opened, Network.Ops.opened_in, Network.given, Network.Codec.term, Network.Codec.handed, Network.Holds, Network.After, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, bind, Option.bind, pure, Option.map] at *; repeat (first | split at * | split); all_goals (try simp_all [Sealer.Inv, Sealer.raw, Sealer.new, Sealer.act_pre, Sealer.act, Sealer.receive, Sink.Inv, Sink.raw, Sink.new, Sink.receive, Sink.act, Sealer_Sink.sealer, Sealer_Sink.sink, Network.Ops.pub, Network.Ops.key, Network.Ops.pair, Network.Ops.first, Network.Ops.second, Network.Ops.is_pub, Network.Ops.number, Network.Ops.«seal», Network.Ops.opens, Network.Ops.opened, Network.Ops.opened_in, Network.given, Network.Codec.term, Network.Codec.handed, Network.Holds, Network.After, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def]); all_goals grind) | (intros; simp_all [Sealer.Inv, Sealer.raw, Sealer.new, Sealer.act_pre, Sealer.act, Sealer.receive, Sink.Inv, Sink.raw, Sink.new, Sink.receive, Sink.act, Sealer_Sink.sealer, Sealer_Sink.sink, Network.Ops.pub, Network.Ops.key, Network.Ops.pair, Network.Ops.first, Network.Ops.second, Network.Ops.is_pub, Network.Ops.number, Network.Ops.«seal», Network.Ops.opens, Network.Ops.opened, Network.Ops.opened_in, Network.given, Network.Codec.term, Network.Codec.handed, Network.Holds, Network.After, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind))

theorem secrets_are_kept : 
    ∀ «w» : Network.World Sealer Sink, Network.Reach Sealer_Sink.sealer Sealer_Sink.sink «w» →
      ¬ (Network.Knows «w».seen Network.Ops.key) ∧
      ∀ «t» ∈ «w».given_a,
      ¬ (Network.Knows «w».seen «t») := by
  first | (intro w h; have hu := fun t => Network.Sent.unknown sent h (t := t); have ga := Network.Reach.given_a h; have gb := Network.Reach.given_b h; have hc := (sent w h).1; have ho := (sent w h).2; simp only [Network.Ops.key] at *; grind) | (first | (intros; simp only [Sealer.Inv, Sealer.raw, Sealer.new, Sealer.act_pre, Sealer.act, Sealer.receive, Sink.Inv, Sink.raw, Sink.new, Sink.receive, Sink.act, Sealer_Sink.sealer, Sealer_Sink.sink, Network.Ops.pub, Network.Ops.key, Network.Ops.pair, Network.Ops.first, Network.Ops.second, Network.Ops.is_pub, Network.Ops.number, Network.Ops.«seal», Network.Ops.opens, Network.Ops.opened, Network.Ops.opened_in, Network.given, Network.Codec.term, Network.Codec.handed, Network.Holds, Network.After, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, bind, Option.bind, pure, Option.map] at *; repeat (first | split at * | split); all_goals (try simp_all [Sealer.Inv, Sealer.raw, Sealer.new, Sealer.act_pre, Sealer.act, Sealer.receive, Sink.Inv, Sink.raw, Sink.new, Sink.receive, Sink.act, Sealer_Sink.sealer, Sealer_Sink.sink, Network.Ops.pub, Network.Ops.key, Network.Ops.pair, Network.Ops.first, Network.Ops.second, Network.Ops.is_pub, Network.Ops.number, Network.Ops.«seal», Network.Ops.opens, Network.Ops.opened, Network.Ops.opened_in, Network.given, Network.Codec.term, Network.Codec.handed, Network.Holds, Network.After, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def]); all_goals grind) | (intros; simp_all [Sealer.Inv, Sealer.raw, Sealer.new, Sealer.act_pre, Sealer.act, Sealer.receive, Sink.Inv, Sink.raw, Sink.new, Sink.receive, Sink.act, Sealer_Sink.sealer, Sealer_Sink.sink, Network.Ops.pub, Network.Ops.key, Network.Ops.pair, Network.Ops.first, Network.Ops.second, Network.Ops.is_pub, Network.Ops.number, Network.Ops.«seal», Network.Ops.opens, Network.Ops.opened, Network.Ops.opened_in, Network.given, Network.Codec.term, Network.Codec.handed, Network.Holds, Network.After, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind))

/-- Everything owed. -/
theorem owed : Sealer_SinkClaims.Owed where
  «an honest run accepts» := accepts
  «no_nonce_twice» := no_nonce_twice
  «secrets_are_kept» := secrets_are_kept

end Proof
end Sealer_SinkClaims
