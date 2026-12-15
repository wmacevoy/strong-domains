import Alice_BobClaimsOwed
import NetworkFacts

/-! The proof of what claims/Alice_Bob.claims.cpp claims of the exchange: a DRAFT by draft.py. Nothing
here is trusted, and nothing here says what is owed: that is `Alice_BobClaims.Owed`. Each statement was tried
by the automatic proofs; a statement they did not close is `sorry`, marked LEFT, which the audit refuses. -/

set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Alice_BobClaims
namespace Proof

/-- What every run sends: each term covered (no secret but under the key), and no nonce twice under
the key. Once this is proved, every claim that the network knows no secret follows by
`Network.Sent.unknown` (NetworkFacts.lean); a proof of it reasons about what the ends send, by
induction over `Network.Reach`, and never about `Network.Knows`. -/
theorem sent : Network.Sent Alice_Bob.alice Alice_Bob.bob 0 := by
  have leaf : ∀ {t : Network.Term} {n : Nat}, Network.Part t (.pub n) → t = .pub n := by
    intro t n h; cases h; rfl
  have leafS : ∀ {t : Network.Term} {n : Nat}, Network.Part t (.secret n) → t = .secret n := by
    intro t n h; cases h; rfl
  have partPair : ∀ {t a b : Network.Term}, Network.Part t (.pair a b) →
      t = .pair a b ∨ Network.Part t a ∨ Network.Part t b := by
    intro t a b h
    cases h with
    | self => exact Or.inl rfl
    | first h => exact Or.inr (Or.inl h)
    | second h => exact Or.inr (Or.inr h)
  have partSeal : ∀ {t k n p : Network.Term}, Network.Part t (.seal k n p) →
      t = .seal k n p ∨ Network.Part t k ∨ Network.Part t n ∨ Network.Part t p := by
    intro t k n p h
    cases h with
    | self => exact Or.inl rfl
    | key h => exact Or.inr (Or.inl h)
    | nonce h => exact Or.inr (Or.inr (Or.inl h))
    | plain h => exact Or.inr (Or.inr (Or.inr h))
  -- a seal under the key is the one seal of an Alice term, and of a Bob term
  have partA : ∀ (c i : Nat) {k n p : Network.Term},
      Network.Part (.seal k n p)
        (.pair (.pub (2 * c)) (.seal (.secret 0) (.pub (2 * c)) (.secret (i + 1)))) →
      k = .secret 0 ∧ n = .pub (2 * c) ∧ p = .secret (i + 1) := by
    intro c i k n p h
    rcases partPair h with h | h | h
    · cases h
    · cases leaf h
    · rcases partSeal h with h' | h' | h' | h'
      · exact Network.Term.seal.inj h'
      · cases leafS h'
      · cases leaf h'
      · cases leafS h'
  have partB : ∀ (m k : Nat) {kk n p : Network.Term},
      Network.Part (.seal kk n p) (.pair (.pub m) (.seal (.secret 0) (.pub m) (.pub k))) →
      kk = .secret 0 ∧ n = .pub m ∧ p = .pub k := by
    intro m k kk n p h
    rcases partPair h with h | h | h
    · cases h
    · cases leaf h
    · rcases partSeal h with h' | h' | h' | h'
      · exact Network.Term.seal.inj h'
      · cases leafS h'
      · cases leaf h'
      · cases leaf h'
  -- what each end's step gives, unfolded from the generated models (each as a wrapper of the End)
  have hAr : ∀ (s : Alice) (x : Nat) (t : Network.Term) (s' : Alice) (out : List Network.Term),
      Alice_Bob.alice.receive s x t = some (s', out) → s' = s ∧ out = [.pub 0] := by
    intro s x t s' out h
    simp [Alice_Bob.alice, Alice.receive, Network.Ops.pub] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  have hBr : ∀ (s : Bob) (x : Nat) (t : Network.Term) (s' : Bob) (out : List Network.Term),
      Alice_Bob.bob.receive s x t = some (s', out) →
      ∃ o, Bob.receive s t = some (s', o) ∧ out = [o] := by
    intro s x t s' out h
    cases hr : Bob.receive s t with
    | none => simp [Alice_Bob.bob, hr] at h
    | some p =>
      obtain ⟨s'', o⟩ := p
      simp [Alice_Bob.bob, hr] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨o, rfl, rfl⟩
  have hAa : ∀ (s : Alice) (i : Nat) (s' : Alice) (out : List Network.Term),
      Alice_Bob.alice.act s i = some (s', out) →
      ∃ o, Alice.act s (Network.given i) = some (s', o) ∧ out = [o] := by
    intro s i s' out h
    cases hr : Alice.act s (Network.given i) with
    | none => simp [Alice_Bob.alice, hr] at h
    | some p =>
      obtain ⟨s'', o⟩ := p
      simp [Alice_Bob.alice, hr] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨o, rfl, rfl⟩
  have hBa : ∀ (s : Bob) (i : Nat) (s' : Bob) (out : List Network.Term),
      Alice_Bob.bob.act s i = some (s', out) → s' = s ∧ out = [.pub 0] := by
    intro s i s' out h
    simp [Alice_Bob.bob, Bob.act, Network.Ops.pub] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  -- Alice's act: nothing (at the count's top) or one seal under the next even nonce
  have hAct : ∀ (s : Alice) (i : Nat) (s' : Alice) (o : Network.Term), s.cipher = .secret 0 →
      Alice.act s (Network.given i) = some (s', o) →
      s'.cipher = .secret 0 ∧ ((s' = s ∧ o = .pub 0) ∨
        (s.count.toNat < 9223372036854775807 ∧ s'.count.toNat = s.count.toNat + 1 ∧
          o = .pair (.pub (2 * s.count.toNat))
            (.seal (.secret 0) (.pub (2 * s.count.toNat)) (.secret (i + 1))))) := by
    intro s i s' o hc h
    unfold Alice.act at h
    by_cases hm : s.count ≥ 9223372036854775807#64
    · simp [hm] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hc, Or.inl ⟨rfl, rfl⟩⟩
    · have hlt : s.count.toNat < 9223372036854775807 := by bv_omega
      have hn : (2#64 * s.count).toNat = 2 * s.count.toNat := by bv_omega
      have hc1 : (s.count + 1#64).toNat = s.count.toNat + 1 := by bv_omega
      simp [hm, hn, hc1, hc, Network.given, Network.Ops.pub, Network.Ops.pair,
        Network.Ops.«seal»] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨by simp [hc], Or.inr ⟨hlt, by simp [hc1], by simp [hc, hn]⟩⟩
  -- a BitVec's remainder by 2 is its Nat remainder (bv_omega does not see this on its own)
  have hpar : ∀ x : BitVec 64, x % 2#64 = 0#64 → x.toNat % 2 = 0 := by
    intro x hx
    have := congrArg BitVec.toNat hx
    simpa [BitVec.toNat_umod] using this
  -- Bob's receive: nothing, or (the nonce fresh and even) an ack under the next odd nonce
  have hB : ∀ (s : Bob) (t : Network.Term) (s' : Bob) (o : Network.Term), s.cipher = .secret 0 →
      Bob.receive s t = some (s', o) →
      s'.cipher = .secret 0 ∧ ((s' = s ∧ o = .pub 0) ∨
        ∃ n h : Nat, n % 2 = 0 ∧ s.next.toNat ≤ n ∧ s'.next.toNat = n + 1 ∧
          o = .pair (.pub (n + 1)) (.seal (.secret 0) (.pub (n + 1)) (.pub h))) := by
    intro s t s' o hc h
    unfold Bob.receive at h
    -- the nonce test is a `Bool.rec` on a `decide`, which `split` does not see: name its value first
    generalize hd : decide (Network.Ops.is_pub (Network.Ops.first t) = true) = d at h
    cases d <;> (try dsimp only at h) <;> repeat' split at h
    all_goals first
      | (simp at h
         obtain ⟨rfl, rfl⟩ := h
         exact ⟨hc, Or.inl ⟨rfl, rfl⟩⟩)
      | (simp at h
         obtain ⟨hs', rfl⟩ := h
         have hs1 : (Network.Ops.number (Network.Ops.first t) + 1#64).toNat =
             (Network.Ops.number (Network.Ops.first t)).toNat + 1 := by bv_omega
         refine ⟨?_, Or.inr ⟨(Network.Ops.number (Network.Ops.first t)).toNat,
           s'.heard.toNat, ?_, ?_, ?_, ?_⟩⟩
         · rw [← hs']; simp [hc]
         · have hp := hpar _ (And.left (And.left ‹(_ ∧ _) ∧ _›))
           exact hp
         · bv_omega
         · rw [← hs']; simp [hs1]
         · rw [← hs']; simp [hc, hs1, Network.Ops.pub, Network.Ops.pair, Network.Ops.«seal»])
  -- the invariant of a run: what the Alice terms and the Bob terms sent so far look like
  -- (P A B S: A is Alice's count, B is Bob's next, S is what was sent)
  have ext0 : ∀ (A B : Nat) (seen : List Network.Term),
      (∀ s ∈ seen, s = .pub 0 ∨
        (∃ c i, c < A ∧ s = .pair (.pub (2 * c)) (.seal (.secret 0) (.pub (2 * c)) (.secret (i + 1)))) ∨
        (∃ m h, m % 2 = 1 ∧ m ≤ B ∧ s = .pair (.pub m) (.seal (.secret 0) (.pub m) (.pub h)))) ∧
      (∀ s ∈ seen, ∀ s' ∈ seen, ∀ c i i', s = .pair (.pub (2 * c)) (.seal (.secret 0) (.pub (2 * c)) (.secret (i + 1))) →
        s' = .pair (.pub (2 * c)) (.seal (.secret 0) (.pub (2 * c)) (.secret (i' + 1))) → i = i') ∧
      (∀ s ∈ seen, ∀ s' ∈ seen, ∀ m h h', s = .pair (.pub m) (.seal (.secret 0) (.pub m) (.pub h)) →
        s' = .pair (.pub m) (.seal (.secret 0) (.pub m) (.pub h')) → h = h') →
      (∀ s ∈ (.pub 0 :: seen), s = .pub 0 ∨
        (∃ c i, c < A ∧ s = .pair (.pub (2 * c)) (.seal (.secret 0) (.pub (2 * c)) (.secret (i + 1)))) ∨
        (∃ m h, m % 2 = 1 ∧ m ≤ B ∧ s = .pair (.pub m) (.seal (.secret 0) (.pub m) (.pub h)))) ∧
      (∀ s ∈ (.pub 0 :: seen), ∀ s' ∈ (.pub 0 :: seen), ∀ c i i', s = .pair (.pub (2 * c)) (.seal (.secret 0) (.pub (2 * c)) (.secret (i + 1))) →
        s' = .pair (.pub (2 * c)) (.seal (.secret 0) (.pub (2 * c)) (.secret (i' + 1))) → i = i') ∧
      (∀ s ∈ (.pub 0 :: seen), ∀ s' ∈ (.pub 0 :: seen), ∀ m h h', s = .pair (.pub m) (.seal (.secret 0) (.pub m) (.pub h)) →
        s' = .pair (.pub m) (.seal (.secret 0) (.pub m) (.pub h')) → h = h') := by
    rintro A B seen ⟨I1, I2, I3⟩
    refine ⟨fun s hs => ?_, fun s hs s' hs' c i i' h1 h2 => ?_, fun s hs s' hs' m k k' h1 h2 => ?_⟩
    · rcases List.mem_cons.mp hs with rfl | hs
      · exact Or.inl rfl
      · exact I1 s hs
    · rcases List.mem_cons.mp hs with rfl | hs <;> rcases List.mem_cons.mp hs' with rfl | hs'
      · cases h1
      · cases h1
      · cases h2
      · exact I2 s hs s' hs' c i i' h1 h2
    · rcases List.mem_cons.mp hs with rfl | hs <;> rcases List.mem_cons.mp hs' with rfl | hs'
      · cases h1
      · cases h1
      · cases h2
      · exact I3 s hs s' hs' m k k' h1 h2
  -- one more Alice term, under the count that was the top before it
  have extA : ∀ (A B : Nat) (seen : List Network.Term) (i : Nat),
      (∀ s ∈ seen, s = .pub 0 ∨
        (∃ c i, c < A ∧ s = .pair (.pub (2 * c)) (.seal (.secret 0) (.pub (2 * c)) (.secret (i + 1)))) ∨
        (∃ m h, m % 2 = 1 ∧ m ≤ B ∧ s = .pair (.pub m) (.seal (.secret 0) (.pub m) (.pub h)))) ∧
      (∀ s ∈ seen, ∀ s' ∈ seen, ∀ c i i', s = .pair (.pub (2 * c)) (.seal (.secret 0) (.pub (2 * c)) (.secret (i + 1))) →
        s' = .pair (.pub (2 * c)) (.seal (.secret 0) (.pub (2 * c)) (.secret (i' + 1))) → i = i') ∧
      (∀ s ∈ seen, ∀ s' ∈ seen, ∀ m h h', s = .pair (.pub m) (.seal (.secret 0) (.pub m) (.pub h)) →
        s' = .pair (.pub m) (.seal (.secret 0) (.pub m) (.pub h')) → h = h') →
      (∀ s ∈ (.pair (.pub (2 * A)) (.seal (.secret 0) (.pub (2 * A)) (.secret (i + 1))) :: seen),
        s = .pub 0 ∨
        (∃ c j, c < A + 1 ∧ s = .pair (.pub (2 * c)) (.seal (.secret 0) (.pub (2 * c)) (.secret (j + 1)))) ∨
        (∃ m h, m % 2 = 1 ∧ m ≤ B ∧ s = .pair (.pub m) (.seal (.secret 0) (.pub m) (.pub h)))) ∧
      (∀ s ∈ (.pair (.pub (2 * A)) (.seal (.secret 0) (.pub (2 * A)) (.secret (i + 1))) :: seen),
        ∀ s' ∈ (.pair (.pub (2 * A)) (.seal (.secret 0) (.pub (2 * A)) (.secret (i + 1))) :: seen),
        ∀ c j j', s = .pair (.pub (2 * c)) (.seal (.secret 0) (.pub (2 * c)) (.secret (j + 1))) →
        s' = .pair (.pub (2 * c)) (.seal (.secret 0) (.pub (2 * c)) (.secret (j' + 1))) → j = j') ∧
      (∀ s ∈ (.pair (.pub (2 * A)) (.seal (.secret 0) (.pub (2 * A)) (.secret (i + 1))) :: seen),
        ∀ s' ∈ (.pair (.pub (2 * A)) (.seal (.secret 0) (.pub (2 * A)) (.secret (i + 1))) :: seen),
        ∀ m h h', s = .pair (.pub m) (.seal (.secret 0) (.pub m) (.pub h)) →
        s' = .pair (.pub m) (.seal (.secret 0) (.pub m) (.pub h')) → h = h') := by
    rintro A B seen i ⟨I1, I2, I3⟩
    refine ⟨fun s hs => ?_, fun s hs s' hs' c j j' h1 h2 => ?_, fun s hs s' hs' m k k' h1 h2 => ?_⟩
    · rcases List.mem_cons.mp hs with rfl | hs
      · exact Or.inr (Or.inl ⟨A, i, by omega, rfl⟩)
      · rcases I1 s hs with e | ⟨cc, jj, hc, e⟩ | ⟨mm, kk, hm, hm', e⟩
        · exact Or.inl e
        · exact Or.inr (Or.inl ⟨cc, jj, by omega, e⟩)
        · exact Or.inr (Or.inr ⟨mm, kk, hm, hm', e⟩)
    · rcases List.mem_cons.mp hs with rfl | hs <;> rcases List.mem_cons.mp hs' with rfl | hs'
      · simp at h1 h2 <;> omega
      · rcases I1 s' hs' with e | ⟨cc, jj, hc, e⟩ | ⟨mm, kk, hm, hm', e⟩ <;> subst e <;>
          simp at h1 h2 <;> omega
      · rcases I1 s hs with e | ⟨cc, jj, hc, e⟩ | ⟨mm, kk, hm, hm', e⟩ <;> subst e <;>
          simp at h1 h2 <;> omega
      · exact I2 s hs s' hs' c j j' h1 h2
    · rcases List.mem_cons.mp hs with rfl | hs <;> rcases List.mem_cons.mp hs' with rfl | hs'
      · simp at h1
      · simp at h1
      · simp at h2
      · exact I3 s hs s' hs' m k k' h1 h2
  -- one more Bob term, under the next odd nonce, which is above every nonce Bob has sent
  have extB : ∀ (A B : Nat) (seen : List Network.Term) (n k : Nat),
      (∀ s ∈ seen, s = .pub 0 ∨
        (∃ c i, c < A ∧ s = .pair (.pub (2 * c)) (.seal (.secret 0) (.pub (2 * c)) (.secret (i + 1)))) ∨
        (∃ m h, m % 2 = 1 ∧ m ≤ B ∧ s = .pair (.pub m) (.seal (.secret 0) (.pub m) (.pub h)))) ∧
      (∀ s ∈ seen, ∀ s' ∈ seen, ∀ c i i', s = .pair (.pub (2 * c)) (.seal (.secret 0) (.pub (2 * c)) (.secret (i + 1))) →
        s' = .pair (.pub (2 * c)) (.seal (.secret 0) (.pub (2 * c)) (.secret (i' + 1))) → i = i') ∧
      (∀ s ∈ seen, ∀ s' ∈ seen, ∀ m h h', s = .pair (.pub m) (.seal (.secret 0) (.pub m) (.pub h)) →
        s' = .pair (.pub m) (.seal (.secret 0) (.pub m) (.pub h')) → h = h') →
      n % 2 = 0 → B ≤ n →
      (∀ s ∈ (.pair (.pub (n + 1)) (.seal (.secret 0) (.pub (n + 1)) (.pub k)) :: seen), s = .pub 0 ∨
        (∃ c i, c < A ∧ s = .pair (.pub (2 * c)) (.seal (.secret 0) (.pub (2 * c)) (.secret (i + 1)))) ∨
        (∃ m h, m % 2 = 1 ∧ m ≤ n + 1 ∧ s = .pair (.pub m) (.seal (.secret 0) (.pub m) (.pub h)))) ∧
      (∀ s ∈ (.pair (.pub (n + 1)) (.seal (.secret 0) (.pub (n + 1)) (.pub k)) :: seen),
        ∀ s' ∈ (.pair (.pub (n + 1)) (.seal (.secret 0) (.pub (n + 1)) (.pub k)) :: seen),
        ∀ c i i', s = .pair (.pub (2 * c)) (.seal (.secret 0) (.pub (2 * c)) (.secret (i + 1))) →
        s' = .pair (.pub (2 * c)) (.seal (.secret 0) (.pub (2 * c)) (.secret (i' + 1))) → i = i') ∧
      (∀ s ∈ (.pair (.pub (n + 1)) (.seal (.secret 0) (.pub (n + 1)) (.pub k)) :: seen),
        ∀ s' ∈ (.pair (.pub (n + 1)) (.seal (.secret 0) (.pub (n + 1)) (.pub k)) :: seen),
        ∀ m h h', s = .pair (.pub m) (.seal (.secret 0) (.pub m) (.pub h)) →
        s' = .pair (.pub m) (.seal (.secret 0) (.pub m) (.pub h')) → h = h') := by
    rintro A B seen n k ⟨I1, I2, I3⟩ hn hB
    refine ⟨fun s hs => ?_, fun s hs s' hs' c j j' h1 h2 => ?_, fun s hs s' hs' m mk mk' h1 h2 => ?_⟩
    · rcases List.mem_cons.mp hs with rfl | hs
      · exact Or.inr (Or.inr ⟨n + 1, k, by omega, by omega, rfl⟩)
      · rcases I1 s hs with e | ⟨cc, jj, hc, e⟩ | ⟨mm, kk, hm, hm', e⟩
        · exact Or.inl e
        · exact Or.inr (Or.inl ⟨cc, jj, hc, e⟩)
        · exact Or.inr (Or.inr ⟨mm, kk, hm, by omega, e⟩)
    · rcases List.mem_cons.mp hs with rfl | hs <;> rcases List.mem_cons.mp hs' with rfl | hs'
      · simp at h1
      · simp at h1
      · simp at h2
      · exact I2 s hs s' hs' c j j' h1 h2
    · rcases List.mem_cons.mp hs with rfl | hs <;> rcases List.mem_cons.mp hs' with rfl | hs'
      · simp at h1 h2 <;> omega
      · rcases I1 s' hs' with e | ⟨cc, jj, hc, e⟩ | ⟨mm, kk, hm, hm', e⟩ <;> subst e <;>
          simp at h1 h2 <;> omega
      · rcases I1 s hs with e | ⟨cc, jj, hc, e⟩ | ⟨mm, kk, hm, hm', e⟩ <;> subst e <;>
          simp at h1 h2 <;> omega
      · exact I3 s hs s' hs' m mk mk' h1 h2
  -- the invariant of every world a run reaches
  have inv : ∀ w : Network.World Alice Bob, Network.Reach Alice_Bob.alice Alice_Bob.bob w →
      ((∀ s ∈ w.seen, s = .pub 0 ∨
        (∃ c i, c < w.a.count.toNat ∧ s = .pair (.pub (2 * c)) (.seal (.secret 0) (.pub (2 * c)) (.secret (i + 1)))) ∨
        (∃ m h, m % 2 = 1 ∧ m ≤ w.b.next.toNat ∧ s = .pair (.pub m) (.seal (.secret 0) (.pub m) (.pub h)))) ∧
      (∀ s ∈ w.seen, ∀ s' ∈ w.seen, ∀ c i i', s = .pair (.pub (2 * c)) (.seal (.secret 0) (.pub (2 * c)) (.secret (i + 1))) →
        s' = .pair (.pub (2 * c)) (.seal (.secret 0) (.pub (2 * c)) (.secret (i' + 1))) → i = i') ∧
      (∀ s ∈ w.seen, ∀ s' ∈ w.seen, ∀ m h h', s = .pair (.pub m) (.seal (.secret 0) (.pub m) (.pub h)) →
        s' = .pair (.pub m) (.seal (.secret 0) (.pub m) (.pub h')) → h = h')) ∧
      w.a.cipher = .secret 0 ∧ w.b.cipher = .secret 0 := by
    intro w hw
    induction hw with
    | start sa sb =>
      simp [Alice_Bob.alice, Alice.new, Alice.raw, Network.Ops.key] at sa
      simp [Alice_Bob.bob, Bob.new, Bob.raw, Network.Ops.key] at sb
      subst sa
      subst sb
      simp
    | @to_a w' t x a' out hr hk hrecv ih =>
      obtain ⟨hP, Ia, Ib⟩ := ih
      obtain ⟨rfl, rfl⟩ := hAr _ _ _ _ _ hrecv
      exact ⟨ext0 _ _ _ hP, Ia, Ib⟩
    | @to_b w' t x b' out hr hk hrecv ih =>
      obtain ⟨hP, Ia, Ib⟩ := ih
      obtain ⟨o, ho, rfl⟩ := hBr _ _ _ _ _ hrecv
      obtain ⟨Ib', hcase⟩ := hB _ _ _ _ Ib ho
      rcases hcase with ⟨rfl, rfl⟩ | ⟨n, k, hn, hle, hnext, rfl⟩
      · exact ⟨ext0 _ _ _ hP, Ia, Ib'⟩
      · have hP' := extB _ _ _ n k hP hn hle
        try dsimp only
        rw [hnext]
        exact ⟨hP', Ia, Ib'⟩
    | @a_acts w' i a' out hr hact ih =>
      obtain ⟨hP, Ia, Ib⟩ := ih
      obtain ⟨o, ho, rfl⟩ := hAa _ _ _ _ hact
      obtain ⟨Ia', hcase⟩ := hAct _ _ _ _ Ia ho
      rcases hcase with ⟨rfl, rfl⟩ | ⟨hlt, hcnt, rfl⟩
      · exact ⟨ext0 _ _ _ hP, Ia, Ib⟩
      · have hP' := extA _ _ _ i hP
        try dsimp only
        rw [hcnt]
        exact ⟨hP', Ia', Ib⟩
    | @b_acts w' i b' out hr hact ih =>
      obtain ⟨hP, Ia, Ib⟩ := ih
      obtain ⟨rfl, rfl⟩ := hBa _ _ _ _ hact
      exact ⟨ext0 _ _ _ hP, Ia, Ib⟩
  unfold Network.Sent
  intro w hw
  obtain ⟨⟨I1, I2, I3⟩, Ia, Ib⟩ := inv w hw
  constructor
  · intro s hs
    rcases I1 s hs with rfl | ⟨c, i, _, rfl⟩ | ⟨m, h, _, _, rfl⟩ <;> simp [Network.Covered]
  · unfold Network.SealedOnce
    intro n p q s s' hs hs' hp hq
    rcases I1 s hs with rfl | ⟨c, i, _, rfl⟩ | ⟨m, h, hm, _, rfl⟩
    · cases leaf hp
    · obtain ⟨-, hn, hp'⟩ := partA c i hp
      rcases I1 s' hs' with rfl | ⟨c', i', _, rfl⟩ | ⟨m', h', hm', _, rfl⟩
      · cases leaf hq
      · obtain ⟨-, hn', hq'⟩ := partA c' i' hq
        have hc : c = c' := by
          have := Network.Term.pub.inj (hn.symm.trans hn')
          omega
        subst hc
        have hi := I2 _ hs _ hs' c i i' rfl rfl
        subst hi
        rw [hp', hq']
      · obtain ⟨-, hn', hq'⟩ := partB m' h' hq
        exfalso
        have := Network.Term.pub.inj (hn.symm.trans hn')
        omega
    · obtain ⟨-, hn, hp'⟩ := partB m h hp
      rcases I1 s' hs' with rfl | ⟨c', i', _, rfl⟩ | ⟨m', h', hm', _, rfl⟩
      · cases leaf hq
      · obtain ⟨-, hn', hq'⟩ := partA c' i' hq
        exfalso
        have := Network.Term.pub.inj (hn.symm.trans hn')
        omega
      · obtain ⟨-, hn', hq'⟩ := partB m' h' hq
        have hm2 : m = m' := Network.Term.pub.inj (hn.symm.trans hn')
        subst hm2
        have hh := I3 _ hs _ hs' m h h' rfl rfl
        subst hh
        rw [hp', hq']

theorem accepts : Network.Accepts Alice_Bob.alice Alice_Bob.bob := by
  first | (refine Network.accepts_a_to_b (i := 0) (x := 0) rfl rfl rfl List.mem_cons_self rfl ?_; intro h; simp [Network.Ops.pub, Network.Ops.key, Network.Ops.pair, Network.Ops.first, Network.Ops.second, Network.Ops.is_pub, Network.Ops.number, Network.Ops.«seal», Network.Ops.opens, Network.Ops.opened, Network.Ops.opened_in, Network.given, Network.Codec.term, Network.Codec.handed, Network.Holds, Network.After, Alice_Bob.alice, Alice_Bob.bob, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.Bytes.byte] at h) | (refine Network.accepts_b_to_a (i := 0) (x := 0) rfl rfl rfl List.mem_cons_self rfl ?_; intro h; simp [Network.Ops.pub, Network.Ops.key, Network.Ops.pair, Network.Ops.first, Network.Ops.second, Network.Ops.is_pub, Network.Ops.number, Network.Ops.«seal», Network.Ops.opens, Network.Ops.opened, Network.Ops.opened_in, Network.given, Network.Codec.term, Network.Codec.handed, Network.Holds, Network.After, Alice_Bob.alice, Alice_Bob.bob, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, Prooc.Bytes.byte] at h)

theorem the_network_never_learns_the_secrets : 
    ∀ «w» : Network.World Alice Bob, Network.Reach Alice_Bob.alice Alice_Bob.bob «w» →
      ¬ (Network.Knows «w».seen Network.Ops.key) ∧
      ∀ «t» ∈ «w».given_a,
      ¬ (Network.Knows «w».seen «t») := by
  first | (intro w h; have hu := fun t => Network.Sent.unknown sent h (t := t); have ga := Network.Reach.given_a h; have gb := Network.Reach.given_b h; have hc := (sent w h).1; have ho := (sent w h).2; simp only [Network.Ops.key] at *; grind) | (first | (intros; simp only [Alice.Inv, Alice.raw, Alice.new, Alice.act, Alice.receive, Bob.Inv, Bob.raw, Bob.new, Bob.receive, Bob.act, Bob.last, Alice_Bob.alice, Alice_Bob.bob, Network.Ops.pub, Network.Ops.key, Network.Ops.pair, Network.Ops.first, Network.Ops.second, Network.Ops.is_pub, Network.Ops.number, Network.Ops.«seal», Network.Ops.opens, Network.Ops.opened, Network.Ops.opened_in, Network.given, Network.Codec.term, Network.Codec.handed, Network.Holds, Network.After, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def, bind, Option.bind, pure, Option.map] at *; repeat (first | split at * | split); all_goals (try simp_all [Alice.Inv, Alice.raw, Alice.new, Alice.act, Alice.receive, Bob.Inv, Bob.raw, Bob.new, Bob.receive, Bob.act, Bob.last, Alice_Bob.alice, Alice_Bob.bob, Network.Ops.pub, Network.Ops.key, Network.Ops.pair, Network.Ops.first, Network.Ops.second, Network.Ops.is_pub, Network.Ops.number, Network.Ops.«seal», Network.Ops.opens, Network.Ops.opened, Network.Ops.opened_in, Network.given, Network.Codec.term, Network.Codec.handed, Network.Holds, Network.After, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def]); all_goals grind) | (intros; simp_all [Alice.Inv, Alice.raw, Alice.new, Alice.act, Alice.receive, Bob.Inv, Bob.raw, Bob.new, Bob.receive, Bob.act, Bob.last, Alice_Bob.alice, Alice_Bob.bob, Network.Ops.pub, Network.Ops.key, Network.Ops.pair, Network.Ops.first, Network.Ops.second, Network.Ops.is_pub, Network.Ops.number, Network.Ops.«seal», Network.Ops.opens, Network.Ops.opened, Network.Ops.opened_in, Network.given, Network.Codec.term, Network.Codec.handed, Network.Holds, Network.After, Prooc.get, Prooc.set, Prooc.shl, Prooc.shr, Prooc.div, Prooc.mod, Prooc.sadd, Prooc.ssub, Prooc.copyIn, Prooc.copyOwn, Prooc.bytesOf, Prooc.fill, Prooc.Bytes.read, Prooc.Bytes.sub, Prooc.Bytes.write, Prooc.Bytes.put, Prooc.Bytes.swap, Prooc.Bytes.ofArray, Prooc.span, Prooc.outside, Prooc.pick, Prooc.dropFrom, Prooc.Bytes.size_toNat, Prooc.Bytes.size_eq, BitVec.lt_def, BitVec.le_def] <;> (try split) <;> (try split at *) <;> grind))

theorem what_alice_sends_bob_keeps : 
    Network.After Alice.new fun «a» =>
      Network.After Bob.new fun «b» =>
      Network.After (Alice.«act» «a» (Network.Ops.pub (7#64))) fun («a», «m») =>
      Network.After (Bob.«receive» «b» «m») fun («b», _) =>
      Network.Holds (((Bob.«last» «b»).map (·.2)) >>= fun «·1» => some ((«·1» = (Network.Ops.pub (7#64))))) := by
  simp [Network.After, Network.Holds, Alice.new, Alice.raw, Alice.act, Bob.new, Bob.raw, Bob.receive, Bob.last,
    Network.Ops.pub, Network.Ops.key, Network.Ops.pair, Network.Ops.first, Network.Ops.second,
    Network.Ops.is_pub, Network.Ops.number, Network.Ops.«seal», Network.Ops.opens, Network.Ops.opened,
    Network.Ops.opened_in, bind, Option.bind, pure, Option.map]

/-- Everything owed. -/
theorem owed : Alice_BobClaims.Owed where
  «an honest run accepts» := accepts
  «the_network_never_learns_the_secrets» := the_network_never_learns_the_secrets
  «what_alice_sends_bob_keeps» := what_alice_sends_bob_keeps

end Proof
end Alice_BobClaims
