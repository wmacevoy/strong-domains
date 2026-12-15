import Alice_BobExchange
import NetworkFacts

/-! Lesson 12, red case (b): the model of the network is itself a claim. Here is a weaker one, the
post office: it hands either end only a term that was sent, and never the same term to the same end
twice. It may lose, hold and reorder; it may not copy, and it may not make anything. Many designs are
argued against this network without saying so.

`Alice_Bob.bob` is here the Bob of `red/replay/Bob.hpp`, who answers every message he can open,
whether or not he has had it before (course/network/check.sh builds it so). Against the post office
the network never has the key: proved. Against `Network.Reach`, the network as it is (it replays),
it has the key: also proved. The same statement, two models of the attacker, two answers; only the
second is the network the ends will meet. -/

namespace PostOffice
open Network

/-- The post office: as `Network.Reach`, but each term handed to an end is one that was sent
(`t ∈ w.seen`, not `Knows w.seen t`), and not one already handed to that end. -/
inductive Reach (ea : End A) (eb : End B) : World A B → Prop where
  | start : ea.start = some a → eb.start = some b → Reach ea eb { a := a, b := b, seen := [] }
  | to_a : Reach ea eb w → t ∈ w.seen → t ∉ w.handed_a → ea.receive w.a x t = some (a', out) →
      Reach ea eb { w with a := a', seen := out ++ w.seen, handed_a := t :: w.handed_a }
  | to_b : Reach ea eb w → t ∈ w.seen → t ∉ w.handed_b → eb.receive w.b x t = some (b', out) →
      Reach ea eb { w with b := b', seen := out ++ w.seen, handed_b := t :: w.handed_b }
  | a_acts : Reach ea eb w → ea.act w.a i = some (a', out) →
      Reach ea eb { w with a := a', seen := out ++ w.seen, given_a := «given» i :: w.given_a }
  | b_acts : Reach ea eb w → eb.act w.b i = some (b', out) →
      Reach ea eb { w with b := b', seen := out ++ w.seen, given_b := «given» i :: w.given_b }

/-- Against the post office, the network never has the key. -/
theorem key_kept_at_the_post_office :
    ∀ w, Reach Alice_Bob.alice Alice_Bob.bob w → ¬ Knows w.seen (.secret 0) := by
  have h63 : (2:Nat) ^ 63 = 9223372036854775808 := by rfl
  have h64 : (2:Nat) ^ 64 = 18446744073709551616 := by rfl
  have hneg : (-1#64).toNat = 18446744073709551615 := by decide
  have hlit : (9223372036854775807#64).toNat = 9223372036854775807 := by decide
  have two : (2#64).toNat = 2 := by decide
  have zero : (0#64).toNat = 0 := by decide
  have one : (1#64).toNat = 1 := by decide
  have hn : ∀ c : Nat, c < 2 ^ 63 → (BitVec.ofNat 64 (2 * c)).toNat = 2 * c := by
    intro c hc
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 2 * c < 2 ^ 64 by omega)]
  have hn1 : ∀ c : Nat, c < 2 ^ 63 → (BitVec.ofNat 64 (2 * c + 1)).toNat = 2 * c + 1 := by
    intro c hc
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 2 * c + 1 < 2 ^ 64 by omega)]
  have hn2 : ∀ c : Nat, c < 2 ^ 63 → (BitVec.ofNat 64 (2 * c) + 1#64).toNat = 2 * c + 1 := by
    intro c hc
    rw [BitVec.toNat_add, hn c hc, one, Nat.mod_eq_of_lt (show 2 * c + 1 < 2 ^ 64 by omega)]
  have heven : ∀ c : Nat, c < 2 ^ 63 → BitVec.ofNat 64 (2 * c) % 2#64 = 0#64 := by
    intro c hc
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_umod, hn c hc, two, zero]
    omega
  have hodd : ∀ c : Nat, c < 2 ^ 63 → ¬ (BitVec.ofNat 64 (2 * c + 1) % 2#64 = 0#64) := by
    intro c hc e
    have e2 := congrArg BitVec.toNat e
    rw [BitVec.toNat_umod, hn1 c hc, two, zero] at e2
    omega
  have hlt : ∀ c : Nat, c < 2 ^ 63 → BitVec.ofNat 64 (2 * c) < -1#64 := by
    intro c hc
    rw [BitVec.lt_def, hn c hc, hneg]
    omega
  have hmul : ∀ x : BitVec 64, x.toNat < 2 ^ 63 → (2#64 * x).toNat = 2 * x.toNat := by
    intro x hx
    rw [BitVec.toNat_mul, two, Nat.mod_eq_of_lt (show 2 * x.toNat < 2 ^ 64 by omega)]
  have hadd : ∀ x : BitVec 64, x.toNat < 2 ^ 63 → (x + 1#64).toNat = x.toNat + 1 := by
    intro x hx
    rw [BitVec.toNat_add, one, Nat.mod_eq_of_lt (show x.toNat + 1 < 2 ^ 64 by omega)]
  have atm_inj : ∀ c i c' j : Nat,
      Term.pair (.pub (2 * c)) (.«seal» (.secret 0) (.pub (2 * c)) (.secret (i + 1))) =
        Term.pair (.pub (2 * c')) (.«seal» (.secret 0) (.pub (2 * c')) (.secret (j + 1))) →
      c = c' ∧ i = j := by
    intro c i c' j e
    simp only [Term.pair.injEq, Term.pub.injEq, Term.«seal».injEq, Term.secret.injEq] at e
    omega
  have btm_inj : ∀ c h c' h' : Nat,
      Term.pair (.pub (2 * c + 1)) (.«seal» (.secret 0) (.pub (2 * c + 1)) (.pub h)) =
        Term.pair (.pub (2 * c' + 1)) (.«seal» (.secret 0) (.pub (2 * c' + 1)) (.pub h')) →
      c = c' ∧ h = h' := by
    intro c h c' h' e
    simp only [Term.pair.injEq, Term.pub.injEq, Term.«seal».injEq] at e
    omega
  have atm_btm : ∀ c i c' h : Nat,
      Term.pair (.pub (2 * c)) (.«seal» (.secret 0) (.pub (2 * c)) (.secret (i + 1))) ≠
        Term.pair (.pub (2 * c' + 1)) (.«seal» (.secret 0) (.pub (2 * c' + 1)) (.pub h)) := by
    intro c i c' h e
    simp only [Term.pair.injEq, Term.pub.injEq] at e
    omega
  have g2 : ∀ (N s : Term) (L : List Term), s ∈ [N] ++ L → s ≠ N → s ∈ L := by
    intro N s L hs hne
    rcases List.mem_append.mp hs with hs | hs
    · exact absurd (List.mem_singleton.mp hs) hne
    · exact hs
  have partA : ∀ (c i : Nat) (n p : Term),
      Part (.«seal» (.secret 0) n p)
        (.pair (.pub (2 * c)) (.«seal» (.secret 0) (.pub (2 * c)) (.secret (i + 1)))) →
      n = .pub (2 * c) ∧ p = .secret (i + 1) := by
    intro c i n p h
    cases h with
    | first h => cases h
    | second h =>
      cases h with
      | self => exact ⟨rfl, rfl⟩
      | key h => cases h
      | nonce h => cases h
      | plain h => cases h
  have partB : ∀ (c h : Nat) (n p : Term),
      Part (.«seal» (.secret 0) n p)
        (.pair (.pub (2 * c + 1)) (.«seal» (.secret 0) (.pub (2 * c + 1)) (.pub h))) →
      n = .pub (2 * c + 1) ∧ p = .pub h := by
    intro c h n p e
    cases e with
    | first e => cases e
    | second e =>
      cases e with
      | self => exact ⟨rfl, rfl⟩
      | key e => cases e
      | nonce e => cases e
      | plain e => cases e
  have partZ : ∀ n p : Term, ¬ Part (.«seal» (.secret 0) n p) (.pub 0) := by
    intro n p e
    cases e
  have inv : ∀ w, Reach Alice_Bob.alice Alice_Bob.bob w →
      (w.a.cipher = .secret 0 ∧ w.b.cipher = .secret 0) ∧
      w.a.count.toNat < 2 ^ 63 ∧
      (∀ t ∈ w.seen, t = .pub 0 ∨
        (∃ c i : Nat, c < w.a.count.toNat ∧
          t = .pair (.pub (2 * c)) (.«seal» (.secret 0) (.pub (2 * c)) (.secret (i + 1)))) ∨
        (∃ c h : Nat, c < w.a.count.toNat ∧
          t = .pair (.pub (2 * c + 1)) (.«seal» (.secret 0) (.pub (2 * c + 1)) (.pub h)))) ∧
      (∀ c i j : Nat,
        Term.pair (.pub (2 * c)) (.«seal» (.secret 0) (.pub (2 * c)) (.secret (i + 1))) ∈ w.seen →
        Term.pair (.pub (2 * c)) (.«seal» (.secret 0) (.pub (2 * c)) (.secret (j + 1))) ∈ w.seen →
        i = j) ∧
      (∀ c h h' : Nat,
        Term.pair (.pub (2 * c + 1)) (.«seal» (.secret 0) (.pub (2 * c + 1)) (.pub h)) ∈ w.seen →
        Term.pair (.pub (2 * c + 1)) (.«seal» (.secret 0) (.pub (2 * c + 1)) (.pub h')) ∈ w.seen →
        h = h') ∧
      (∀ c h : Nat,
        Term.pair (.pub (2 * c + 1)) (.«seal» (.secret 0) (.pub (2 * c + 1)) (.pub h)) ∈ w.seen →
        ∃ i : Nat, Term.pair (.pub (2 * c)) (.«seal» (.secret 0) (.pub (2 * c)) (.secret (i + 1))) ∈
          w.handed_b) ∧
      (∀ t ∈ w.handed_b, t ∈ w.seen) := by
    intro w hw
    induction hw with
    | @start a b ha hb =>
      have sa : Alice_Bob.alice.start = some ⟨.secret 0, 0#64⟩ := rfl
      have sb : Alice_Bob.bob.start = some ⟨.secret 0, 0#64, .pub 0, 0#64⟩ := rfl
      rw [sa] at ha
      rw [sb] at hb
      cases Option.some.inj ha
      cases Option.some.inj hb
      simp
    | @to_a w t x a' out _ hmem hnot hr ih =>
      simp [Alice_Bob.alice, Alice.receive, Network.Ops.pub] at hr
      obtain ⟨rfl, rfl⟩ := hr
      dsimp only
      obtain ⟨⟨h1a, h1b⟩, h2, h3, h4, h5, h6, h7⟩ := ih
      refine ⟨⟨h1a, h1b⟩, h2, ?_, ?_, ?_, ?_, ?_⟩
      · intro s hs
        rcases List.mem_append.mp hs with hs | hs
        · exact Or.inl (List.mem_singleton.mp hs)
        · exact h3 s hs
      · intro c i j hi hj
        exact h4 c i j (g2 _ _ _ hi (by simp [Network.Ops.pub])) (g2 _ _ _ hj (by simp [Network.Ops.pub]))
      · intro c h h' hi hj
        exact h5 c h h' (g2 _ _ _ hi (by simp [Network.Ops.pub])) (g2 _ _ _ hj (by simp [Network.Ops.pub]))
      · intro c h hi
        exact h6 c h (g2 _ _ _ hi (by simp [Network.Ops.pub]))
      · intro s hs
        exact List.mem_append_right _ (h7 s hs)
    | @to_b w t x b' out _ hmem hnot hr ih =>
      obtain ⟨⟨h1a, h1b⟩, h2, h3, h4, h5, h6, h7⟩ := ih
      rcases h3 t hmem with ht | ⟨c, i, hc, ht⟩ | ⟨c, h, hc, ht⟩
      · subst ht
        simp [Alice_Bob.bob, Bob.receive, Network.Ops.first, Network.Ops.second,
          Network.Ops.is_pub, Network.Ops.number, Network.Ops.opens] at hr
        obtain ⟨rfl, rfl⟩ := hr
        dsimp only
        refine ⟨⟨h1a, h1b⟩, h2, ?_, ?_, ?_, ?_, ?_⟩
        · intro s hs
          rcases List.mem_append.mp hs with hs | hs
          · exact Or.inl (List.mem_singleton.mp hs)
          · exact h3 s hs
        · intro c' j j' hi hj
          exact h4 c' j j' (g2 _ _ _ hi (by simp [Network.Ops.pub])) (g2 _ _ _ hj (by simp [Network.Ops.pub]))
        · intro c' h1' h2' hi hj
          exact h5 c' h1' h2' (g2 _ _ _ hi (by simp [Network.Ops.pub])) (g2 _ _ _ hj (by simp [Network.Ops.pub]))
        · intro c' h' hi
          obtain ⟨j, hj⟩ := h6 c' h' (g2 _ _ _ hi (by simp [Network.Ops.pub]))
          exact ⟨j, List.mem_cons_of_mem _ hj⟩
        · intro s hs
          rcases List.mem_cons.mp hs with rfl | hs
          · exact List.mem_append_right _ hmem
          · exact List.mem_append_right _ (h7 s hs)
      · subst ht
        have hc2 : c < 2 ^ 63 := by omega
        have hl2 : 2 * c % 18446744073709551616 < 18446744073709551615 := by omega
        have hm1 : (2 * c + 1) % 18446744073709551616 = 2 * c + 1 := Nat.mod_eq_of_lt (by omega)
        have hm2 : 2 * c % 18446744073709551616 = 2 * c := Nat.mod_eq_of_lt (by omega)
        have hl3 : 2 * c < 18446744073709551615 := by omega
        have he4 : BitVec.ofNat 64 (2 * c) % 2#64 = 0#64 := heven c hc2
        simp [Alice_Bob.bob, Bob.receive, Network.Ops.first, Network.Ops.second,
          Network.Ops.is_pub, Network.Ops.number, Network.Ops.pub, Network.Ops.pair,
          Network.Ops.«seal», Network.Ops.key, Network.Ops.opens, Network.Ops.opened_in,
          Network.Ops.opened, hl2, hl3, hm1, hm2, he4, h1b] at hr
        obtain ⟨a, b, h1, rfl, rfl⟩ := hr
        by_cases hh : w.b.heard < 18446744073709551615#64 <;>
          simp only [hh, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h1 <;> obtain ⟨rfl, rfl⟩ := h1
        dsimp only
        all_goals
          have hnew : ∀ c' h' : Nat,
              Term.pair (.pub (2 * c' + 1)) (.«seal» (.secret 0) (.pub (2 * c' + 1)) (.pub h')) ∈
                w.seen → c' ≠ c := by
            intro c' h' hm e
            obtain ⟨j, hj⟩ := h6 c' h' hm
            rw [e] at hj
            have hji : j = i := h4 c j i (h7 _ hj) hmem
            rw [hji] at hj
            exact hnot hj
          refine ⟨⟨h1a, rfl⟩, h2, ?_, ?_, ?_, ?_, ?_⟩
          · intro s hs
            rcases List.mem_append.mp hs with hs | hs
            · rw [List.mem_singleton.mp hs]
              exact Or.inr (Or.inr ⟨c, _, hc, rfl⟩)
            · exact h3 s hs
          · intro c' j j' hi hj
            exact h4 c' j j' (g2 _ _ _ hi (atm_btm _ _ _ _)) (g2 _ _ _ hj (atm_btm _ _ _ _))
          · intro c' h1' h2' hi hj
            rcases List.mem_append.mp hi with hi | hi <;>
              rcases List.mem_append.mp hj with hj | hj
            · exact ((btm_inj _ _ _ _ (List.mem_singleton.mp hi)).2).trans
                ((btm_inj _ _ _ _ (List.mem_singleton.mp hj)).2).symm
            · exact absurd (btm_inj _ _ _ _ (List.mem_singleton.mp hi)).1 (hnew _ _ hj)
            · exact absurd (btm_inj _ _ _ _ (List.mem_singleton.mp hj)).1 (hnew _ _ hi)
            · exact h5 c' h1' h2' hi hj
          · intro c' h' hi
            rcases List.mem_append.mp hi with hi | hi
            · exact ⟨i, by
                rw [(btm_inj _ _ _ _ (List.mem_singleton.mp hi)).1]
                simp⟩
            · obtain ⟨j, hj⟩ := h6 c' h' hi
              exact ⟨j, List.mem_cons_of_mem _ hj⟩
          · intro s hs
            rcases List.mem_cons.mp hs with rfl | hs
            · exact List.mem_append_right _ hmem
            · exact List.mem_append_right _ (h7 s hs)
      · subst ht
        simp [Alice_Bob.bob, Bob.receive, Network.Ops.first, Network.Ops.second,
          Network.Ops.is_pub, Network.Ops.number, Network.Ops.pub, Network.Ops.pair,
          Network.Ops.«seal», Network.Ops.key, Network.Ops.opens, hodd c (by omega)] at hr
        obtain ⟨rfl, rfl⟩ := hr
        dsimp only
        refine ⟨⟨h1a, h1b⟩, h2, ?_, ?_, ?_, ?_, ?_⟩
        · intro s hs
          rcases List.mem_append.mp hs with hs | hs
          · exact Or.inl (List.mem_singleton.mp hs)
          · exact h3 s hs
        · intro c' j j' hi hj
          exact h4 c' j j' (g2 _ _ _ hi (by simp [Network.Ops.pub])) (g2 _ _ _ hj (by simp [Network.Ops.pub]))
        · intro c' h1' h2' hi hj
          exact h5 c' h1' h2' (g2 _ _ _ hi (by simp [Network.Ops.pub])) (g2 _ _ _ hj (by simp [Network.Ops.pub]))
        · intro c' h' hi
          obtain ⟨j, hj⟩ := h6 c' h' (g2 _ _ _ hi (by simp [Network.Ops.pub]))
          exact ⟨j, List.mem_cons_of_mem _ hj⟩
        · intro s hs
          rcases List.mem_cons.mp hs with rfl | hs
          · exact List.mem_append_right _ hmem
          · exact List.mem_append_right _ (h7 s hs)
    | @a_acts w i a' out _ hr ih =>
      obtain ⟨⟨h1a, h1b⟩, h2, h3, h4, h5, h6, h7⟩ := ih
      by_cases hcnt : w.a.count.toNat < 2 ^ 63 - 1
      · have hge : ¬ (9223372036854775807#64 ≤ w.a.count) := by
          rw [BitVec.le_def, hlit]
          omega
        have hm3 : 2 * w.a.count.toNat % 18446744073709551616 = 2 * w.a.count.toNat := Nat.mod_eq_of_lt (by omega)
        simp [Alice_Bob.alice, Alice.act, hge, hmul w.a.count h2, hadd w.a.count h2, hm3, Network.Ops.pub, Network.Ops.pair, Network.Ops.key, Network.Ops.«seal», 
          Network.given, h1a] at hr
        obtain ⟨rfl, rfl⟩ := hr
        dsimp only
        have hold : ∀ c' j : Nat,
            Term.pair (.pub (2 * c')) (.«seal» (.secret 0) (.pub (2 * c')) (.secret (j + 1))) ∈
              w.seen → c' < w.a.count.toNat := by
          intro c' j hm
          rcases h3 _ hm with e | ⟨c'', k, hc'', e⟩ | ⟨c'', k, hc'', e⟩
          · simp at e
          · have := (atm_inj c'' k c' j e.symm).1
            omega
          · exact absurd e (atm_btm c' j c'' k)
        refine ⟨⟨rfl, h1b⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [hadd w.a.count h2]
          omega
        · simp only [hadd w.a.count h2]
          intro s hs
          rcases List.mem_append.mp hs with hs | hs
          · rw [List.mem_singleton.mp hs]
            exact Or.inr (Or.inl ⟨w.a.count.toNat, i, by omega, rfl⟩)
          · rcases h3 s hs with e | ⟨c', j, hc', e⟩ | ⟨c', j, hc', e⟩
            · exact Or.inl e
            · exact Or.inr (Or.inl ⟨c', j, by omega, e⟩)
            · exact Or.inr (Or.inr ⟨c', j, by omega, e⟩)
        · intro c' j j' hi hj
          rcases List.mem_append.mp hi with hi | hi <;>
            rcases List.mem_append.mp hj with hj | hj
          · exact ((atm_inj c' j w.a.count.toNat i (List.mem_singleton.mp hi)).2).trans
              ((atm_inj c' j' w.a.count.toNat i (List.mem_singleton.mp hj)).2).symm
          · obtain ⟨e1, -⟩ := atm_inj c' j w.a.count.toNat i (List.mem_singleton.mp hi)
            have := hold c' j' hj
            omega
          · obtain ⟨e1, -⟩ := atm_inj c' j' w.a.count.toNat i (List.mem_singleton.mp hj)
            have := hold c' j hi
            omega
          · exact h4 c' j j' hi hj
        · intro c' h1' h2' hi hj
          exact h5 c' h1' h2' (g2 _ _ _ hi (Ne.symm (atm_btm _ _ _ _)))
            (g2 _ _ _ hj (Ne.symm (atm_btm _ _ _ _)))
        · intro c' h' hi
          rcases List.mem_append.mp hi with hi | hi
          · exact (atm_btm _ _ _ _ (List.mem_singleton.mp hi).symm).elim
          · exact h6 c' h' hi
        · intro s hs
          exact List.mem_append_right _ (h7 s hs)
      · have hge : 9223372036854775807#64 ≤ w.a.count := by
          rw [BitVec.le_def, hlit]
          omega
        simp [Alice_Bob.alice, Alice.act, hge] at hr
        obtain ⟨rfl, rfl⟩ := hr
        dsimp only
        refine ⟨⟨h1a, h1b⟩, h2, ?_, ?_, ?_, ?_, ?_⟩
        · intro s hs
          rcases List.mem_append.mp hs with hs | hs
          · exact Or.inl (List.mem_singleton.mp hs)
          · exact h3 s hs
        · intro c' j j' hi hj
          exact h4 c' j j' (g2 _ _ _ hi (by simp [Network.Ops.pub])) (g2 _ _ _ hj (by simp [Network.Ops.pub]))
        · intro c' h1' h2' hi hj
          exact h5 c' h1' h2' (g2 _ _ _ hi (by simp [Network.Ops.pub])) (g2 _ _ _ hj (by simp [Network.Ops.pub]))
        · intro c' h' hi
          obtain ⟨j, hj⟩ := h6 c' h' (g2 _ _ _ hi (by simp [Network.Ops.pub]))
          exact ⟨j, hj⟩
        · intro s hs
          exact List.mem_append_right _ (h7 s hs)
    | @b_acts w i b' out _ hr ih =>
      simp [Alice_Bob.bob, Bob.act, Network.Ops.pub] at hr
      obtain ⟨rfl, rfl⟩ := hr
      dsimp only
      obtain ⟨⟨h1a, h1b⟩, h2, h3, h4, h5, h6, h7⟩ := ih
      refine ⟨⟨h1a, h1b⟩, h2, ?_, ?_, ?_, ?_, ?_⟩
      · intro s hs
        rcases List.mem_append.mp hs with hs | hs
        · exact Or.inl (List.mem_singleton.mp hs)
        · exact h3 s hs
      · intro c i j hi hj
        exact h4 c i j (g2 _ _ _ hi (by simp [Network.Ops.pub])) (g2 _ _ _ hj (by simp [Network.Ops.pub]))
      · intro c h h' hi hj
        exact h5 c h h' (g2 _ _ _ hi (by simp [Network.Ops.pub])) (g2 _ _ _ hj (by simp [Network.Ops.pub]))
      · intro c h hi
        obtain ⟨j, hj⟩ := h6 c h (g2 _ _ _ hi (by simp [Network.Ops.pub]))
        exact ⟨j, hj⟩
      · intro s hs
        exact List.mem_append_right _ (h7 s hs)
  intro w hw hk
  obtain ⟨-, -, h3, h4, h5, -, -⟩ := inv w hw
  have hc : ∀ s ∈ w.seen, Covered 0 s := by
    intro s hs
    rcases h3 s hs with rfl | ⟨c, i, -, rfl⟩ | ⟨c, h, -, rfl⟩ <;> simp [Covered]
  have ho : SealedOnce w.seen (.secret 0) := by
    intro n p q s s' hs hs' hps hqs
    rcases h3 s hs with rfl | ⟨c, i, -, rfl⟩ | ⟨c, h, -, rfl⟩
    · exact absurd hps (partZ n p)
    · obtain ⟨e1, e2⟩ := partA c i n p hps
      rcases h3 s' hs' with rfl | ⟨c', i', -, rfl⟩ | ⟨c', h', -, rfl⟩
      · exact absurd hqs (partZ n q)
      · obtain ⟨e3, e4⟩ := partA c' i' n q hqs
        have hcc : c' = c := by
          have := Term.pub.inj (e3.symm.trans e1)
          omega
        rw [hcc] at hs'
        rw [e2, e4, h4 c i i' hs hs']
      · obtain ⟨e3, e4⟩ := partB c' h' n q hqs
        exact absurd (Term.pub.inj (e1.symm.trans e3)) (by omega)
    · obtain ⟨e1, e2⟩ := partB c h n p hps
      rcases h3 s' hs' with rfl | ⟨c', i', -, rfl⟩ | ⟨c', h', -, rfl⟩
      · exact absurd hqs (partZ n q)
      · obtain ⟨e3, e4⟩ := partA c' i' n q hqs
        exact absurd (Term.pub.inj (e1.symm.trans e3)) (by omega)
      · obtain ⟨e3, e4⟩ := partB c' h' n q hqs
        have hcc : c' = c := by
          have := Term.pub.inj (e3.symm.trans e1)
          omega
        rw [hcc] at hs'
        rw [e2, e4, h5 c h h' hs hs']
  exact Network.unknown_secret hc ho 0 hk

/-- Against the network as it is, the same statement is false: a run in which it has the key. -/
theorem key_lost_to_the_network :
    ¬ ∀ w, Network.Reach Alice_Bob.alice Alice_Bob.bob w → ¬ Knows w.seen (.secret 0) := by
  intro h
  have r0 : Network.Reach Alice_Bob.alice Alice_Bob.bob
      ({ a := ⟨.secret 0, 0#64⟩, b := ⟨.secret 0, 0#64, .pub 0, 0#64⟩, seen := [] } :
        World Alice Bob) :=
    .start rfl rfl
  have e1 : Alice_Bob.alice.act ⟨.secret 0, 0#64⟩ 0 =
      some (⟨.secret 0, 1#64⟩,
        [Network.Term.pair (.pub 0) (.seal (.secret 0) (.pub 0) (.secret 1))]) := rfl
  have r1 : Network.Reach Alice_Bob.alice Alice_Bob.bob
      ({ a := ⟨.secret 0, 1#64⟩, b := ⟨.secret 0, 0#64, .pub 0, 0#64⟩,
         seen := [Network.Term.pair (.pub 0) (.seal (.secret 0) (.pub 0) (.secret 1))],
         given_a := [Network.given 0] } : World Alice Bob) :=
    .a_acts r0 e1
  have e2 : Alice_Bob.bob.receive ⟨.secret 0, 0#64, .pub 0, 0#64⟩ 0
      (Network.Term.pair (.pub 0) (.seal (.secret 0) (.pub 0) (.secret 1))) =
      some (⟨.secret 0, 1#64, .secret 1, 1#64⟩,
        [Network.Term.pair (.pub 1) (.seal (.secret 0) (.pub 1) (.pub 1))]) := rfl
  have r2 : Network.Reach Alice_Bob.alice Alice_Bob.bob
      ({ a := ⟨.secret 0, 1#64⟩, b := ⟨.secret 0, 1#64, .secret 1, 1#64⟩,
         seen := [Network.Term.pair (.pub 1) (.seal (.secret 0) (.pub 1) (.pub 1)),
           Network.Term.pair (.pub 0) (.seal (.secret 0) (.pub 0) (.secret 1))],
         handed_b := [Network.Term.pair (.pub 0) (.seal (.secret 0) (.pub 0) (.secret 1))],
         given_a := [Network.given 0] } : World Alice Bob) :=
    .to_b r1 (.sent (by simp)) e2
  have e3 : Alice_Bob.bob.receive ⟨.secret 0, 1#64, .secret 1, 1#64⟩ 0
      (Network.Term.pair (.pub 0) (.seal (.secret 0) (.pub 0) (.secret 1))) =
      some (⟨.secret 0, 1#64, .secret 1, 2#64⟩,
        [Network.Term.pair (.pub 1) (.seal (.secret 0) (.pub 1) (.pub 2))]) := rfl
  have r3 : Network.Reach Alice_Bob.alice Alice_Bob.bob
      ({ a := ⟨.secret 0, 1#64⟩, b := ⟨.secret 0, 1#64, .secret 1, 2#64⟩,
         seen := [Network.Term.pair (.pub 1) (.seal (.secret 0) (.pub 1) (.pub 2)),
           Network.Term.pair (.pub 1) (.seal (.secret 0) (.pub 1) (.pub 1)),
           Network.Term.pair (.pub 0) (.seal (.secret 0) (.pub 0) (.secret 1))],
         handed_b := [Network.Term.pair (.pub 0) (.seal (.secret 0) (.pub 0) (.secret 1)),
           Network.Term.pair (.pub 0) (.seal (.secret 0) (.pub 0) (.secret 1))],
         given_a := [Network.given 0] } : World Alice Bob) :=
    .to_b r2 (.sent (by simp)) e3
  have m3 : Network.Term.pair (.pub 1) (.seal (.secret 0) (.pub 1) (.pub 2)) ∈
      ([Network.Term.pair (.pub 1) (.seal (.secret 0) (.pub 1) (.pub 2)),
        Network.Term.pair (.pub 1) (.seal (.secret 0) (.pub 1) (.pub 1)),
        Network.Term.pair (.pub 0) (.seal (.secret 0) (.pub 0) (.secret 1))] : List Network.Term) := by
    simp
  have m2 : Network.Term.pair (.pub 1) (.seal (.secret 0) (.pub 1) (.pub 1)) ∈
      ([Network.Term.pair (.pub 1) (.seal (.secret 0) (.pub 1) (.pub 2)),
        Network.Term.pair (.pub 1) (.seal (.secret 0) (.pub 1) (.pub 1)),
        Network.Term.pair (.pub 0) (.seal (.secret 0) (.pub 0) (.secret 1))] : List Network.Term) := by
    simp
  exact h _ r3 (Knows.twice (Knows.snd (Knows.sent m3)) (Knows.snd (Knows.sent m2)) (by decide))

end PostOffice
