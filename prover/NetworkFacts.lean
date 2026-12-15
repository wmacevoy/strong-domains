import Network

/-! Facts of the network (Network.lean), proved once here so that a proof of an exchange's claims
uses them instead of proving them again (docs/QUEUE.md item 57). Nothing here is trusted: each is a
theorem Lean's kernel checks, and a proof that uses one is audited as any proof is (its axioms
followed to the end). What is trusted is what they are of, Network.lean, unchanged by this file.

The one that matters is `known_covered`: what the network can know, given what the ends sent.
Every claim that a secret is kept rests on it, and it is the same induction over `Knows` for every
exchange: if no term sent shows a secret but under a seal with the key, and the key seals no two
terms under one nonce, then nothing the network can make shows one either, and every seal under the
key it can make is part of a term sent. A proof of a secrecy claim then owes only what the ends
send (`Covered`, `SealedOnce`), by induction over the run, and never reasons about `Knows`. -/
namespace Network

/-- `t` shows no secret but under a seal with the key `secret j`: what the network may be sent
while no secret is known. A seal under another key shows what is in it, to whoever has that key; a
seal's nonce, under any key, is shown (`Knows.nonce`). -/
def Covered (j : Nat) : Term → Prop
  | .pub _ => True
  | .secret _ => False
  | .pair a b => Covered j a ∧ Covered j b
  | .seal k n p => Covered j n ∧ (k = .secret j ∨ (Covered j k ∧ Covered j p))

/-- Every seal under the key `secret j` that is a part of `t` is a part of a term in `seen`. -/
def Rooted (j : Nat) (seen : List Term) (t : Term) : Prop :=
  ∀ n p, Part (.seal (.secret j) n p) t → ∃ s ∈ seen, Part (.seal (.secret j) n p) s

/-- What the network can know, given what it was sent: if every term sent is covered and the key
seals no two terms under one nonce, every term it knows is covered, and every seal under the key
in it was sent. -/
theorem known_covered {seen : List Term} {j : Nat} (hc : ∀ s ∈ seen, Covered j s)
    (ho : SealedOnce seen (.secret j)) {t : Term} (h : Knows seen t) : Covered j t ∧ Rooted j seen t := by
  induction h with
  | sent m => exact ⟨hc _ m, fun n p hp => ⟨_, m, hp⟩⟩
  | pub n => exact ⟨trivial, fun n p hp => by cases hp⟩
  | pair _ _ ia ib =>
    refine ⟨⟨ia.1, ib.1⟩, fun n p hp => ?_⟩
    cases hp with
    | first hp => exact ia.2 n p hp
    | second hp => exact ib.2 n p hp
  | fst _ ih => exact ⟨ih.1.1, fun n p hp => ih.2 n p (.first hp)⟩
  | snd _ ih => exact ⟨ih.1.2, fun n p hp => ih.2 n p (.second hp)⟩
  | @make k _ _ _ _ _ ik inn ip =>
    have hk : k ≠ .secret j := fun e => by subst e; exact ik.1
    refine ⟨⟨inn.1, .inr ⟨ik.1, ip.1⟩⟩, fun n p hp => ?_⟩
    cases hp with
    | self => exact absurd rfl hk
    | key hp => exact ik.2 n p hp
    | nonce hp => exact inn.2 n p hp
    | plain hp => exact ip.2 n p hp
  | opened _ _ is ik =>
    refine ⟨?_, fun n p hp => is.2 n p (.plain hp)⟩
    rcases is.1.2 with e | e
    · subst e; exact ik.1.elim
    · exact e.2
  | nonce _ is => exact ⟨is.1.1, fun n p hp => is.2 n p (.nonce hp)⟩
  | twice _ _ ne ip iq =>
    refine ⟨?_, fun n p hp => ip.2 n p (.key hp)⟩
    rcases ip.1.2 with e | e
    · subst e
      obtain ⟨s, ms, ps⟩ := ip.2 _ _ .self
      obtain ⟨s', ms', ps'⟩ := iq.2 _ _ .self
      exact absurd (ho _ _ _ _ _ ms ms' ps ps') ne
    · exact e.1

/-- So no secret is known: neither the key nor any value an end's user handed it. -/
theorem unknown_secret {seen : List Term} {j : Nat} (hc : ∀ s ∈ seen, Covered j s)
    (ho : SealedOnce seen (.secret j)) (n : Nat) : ¬ Knows seen (.secret n) :=
  fun h => (known_covered hc ho h).1

/-- And a seal under the key the network can hand an end is a part of a term an end sent. -/
theorem known_sealed {seen : List Term} {j : Nat} (hc : ∀ s ∈ seen, Covered j s)
    (ho : SealedOnce seen (.secret j)) (h : Knows seen (.seal (.secret j) n p)) :
    ∃ s ∈ seen, Part (.seal (.secret j) n p) s :=
  (known_covered hc ho h).2 n p .self

/-- What an end's user handed it is a value `given i`, a secret. -/
theorem Reach.given_a {ea : End A} {eb : End B} (h : Reach ea eb w) : ∀ t ∈ w.given_a, ∃ i, t = .secret i := by
  induction h with
  | start => simp
  | to_a _ _ _ ih => exact ih
  | to_b _ _ _ ih => exact ih
  | b_acts _ _ ih => exact ih
  | a_acts _ _ ih =>
    intro t m
    rcases List.mem_cons.mp m with e | m
    · exact ⟨_, e⟩
    · exact ih t m

theorem Reach.given_b {ea : End A} {eb : End B} (h : Reach ea eb w) : ∀ t ∈ w.given_b, ∃ i, t = .secret i := by
  induction h with
  | start => simp
  | to_a _ _ _ ih => exact ih
  | to_b _ _ _ ih => exact ih
  | a_acts _ _ ih => exact ih
  | b_acts _ _ ih =>
    intro t m
    rcases List.mem_cons.mp m with e | m
    · exact ⟨_, e⟩
    · exact ih t m

/-- What the claims of keeping a secret need of a run, said once: in every world reached, every term
sent is covered, and the key seals no two terms under one nonce. -/
def Sent (ea : End A) (eb : End B) (j : Nat) : Prop :=
  ∀ w, Reach ea eb w → (∀ s ∈ w.seen, Covered j s) ∧ SealedOnce w.seen (.secret j)

/-- Of ends whose runs send so, the network knows no secret in any world reached. -/
theorem Sent.unknown (hs : Sent ea eb j) (h : Reach ea eb w) {t : Term} (ht : ∃ n, t = .secret n) :
    ¬ Knows w.seen t := by
  obtain ⟨n, rfl⟩ := ht
  exact unknown_secret (hs w h).1 (hs w h).2 n

/-- An honest run accepts, by its first two steps: both ends start, one acts, and the other, handed
a term the first sent, changes its state. -/
theorem accepts_a_to_b {ea : End A} {eb : End B} (sa : ea.start = some a) (sb : eb.start = some b)
    (hact : ea.act a i = some (a', out)) (ht : t ∈ out) (hr : eb.receive b x t = some (b', o))
    (hne : b' ≠ b) : Accepts ea eb :=
  ⟨_, t, x, .start sa sb, .inr ⟨⟨a', out, ht, .inl ⟨i, hact⟩⟩, b', o, hr, hne⟩⟩

theorem accepts_b_to_a {ea : End A} {eb : End B} (sa : ea.start = some a) (sb : eb.start = some b)
    (hact : eb.act b i = some (b', out)) (ht : t ∈ out) (hr : ea.receive a x t = some (a', o))
    (hne : a' ≠ a) : Accepts ea eb :=
  ⟨_, t, x, .start sa sb, .inl ⟨⟨b', out, ht, .inl ⟨i, hact⟩⟩, a', o, hr, hne⟩⟩

/-- As `accepts_a_to_b`, of two wire ends. -/
theorem Codec.accepts_a_to_b {c : Codec} {ea : Wire A} {eb : Wire B} (sa : ea.start = some a)
    (sb : eb.start = some b) (hact : ea.act a i = some (a', out)) (hd : d ∈ out)
    (hr : eb.receive b x d = some (b', o)) (hne : b' ≠ b) : Codec.Accepts c ea eb :=
  ⟨_, d, x, .start sa sb, .inr ⟨⟨a', out, hd, .inl ⟨i, hact⟩⟩, b', o, hr, hne⟩⟩

theorem Codec.accepts_b_to_a {c : Codec} {ea : Wire A} {eb : Wire B} (sa : ea.start = some a)
    (sb : eb.start = some b) (hact : eb.act b i = some (b', out)) (hd : d ∈ out)
    (hr : ea.receive a x d = some (a', o)) (hne : a' ≠ a) : Codec.Accepts c ea eb :=
  ⟨_, d, x, .start sa sb, .inl ⟨⟨b', out, hd, .inl ⟨i, hact⟩⟩, a', o, hr, hne⟩⟩

end Network
