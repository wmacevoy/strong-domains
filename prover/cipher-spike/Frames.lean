import Network

/-! DRAFT (spike, 2026-12-15; docs/spikes/2026-12-15-cipher-bytes.md): what `Strong::Frames`
(prover/trusted/frames.h) means, and the theorem that carries every claim proved of two ends' terms
to every run of the bytes they hand the network, when each end's bytes go through it.

What would be trusted, read by a person once (as Network.lean is): `Spec`, `Laws`, `frame`, `opn`,
`read`, `End`, `Is` and `Reach`, and that frames.h's C++ is `frame` and `opn`. Everything else here
is a theorem the kernel checks. The one K4 is in `Reach`: the network hands an end bytes only if it
knows the term they are read as. -/
namespace Network
namespace Frames

abbrev Bytes := List (BitVec 8)

/-- The key the two ends share. -/
def K : Term := .secret 0

/-- A frame of the nonce `n` and the payload `p`, as a term: the nonce in the clear beside the
payload sealed under the key with it. -/
def sealed (n : Nat) (p : Term) : Term := .pair (.pub n) (.seal K (.pub n) p)

/-- The wrapper, as one program builds it: the head's codec (sample/exchange/head.h, proved as a
domain), the real cipher under the shared key (`enc`, `dec`: the program's binding of a library),
and the bytes of a payload (`pb`; the end lends them and does not look inside). -/
structure Spec where
  head : Nat → Bytes
  unhead : Bytes → Option Nat
  enc : Nat → Bytes → Bytes
  dec : Nat → Bytes → Option Bytes
  pb : Term → Bytes

/-- What is asked of them. Of the head: eight bytes, read back (proved of its domain). Of the
cipher, what every deterministic AEAD keeps by its definition, and its test vectors check: what is
sealed opens to itself, and what opens was sealed so, byte for byte. Of the payload's bytes: two
payloads are two byte strings. None of these is the K4; they are satisfiable (`Toy.laws`). -/
structure Laws (F : Spec) : Prop where
  len : ∀ n, n < 2 ^ 64 → (F.head n).length = 8
  back : ∀ n, n < 2 ^ 64 → F.unhead (F.head n) = some n
  opens : ∀ n p, F.dec n (F.enc n p) = some p
  only : ∀ n x p, F.dec n x = some p → x = F.enc n p
  inj : ∀ a b, F.pb a = F.pb b → a = b

/-- `seal( n, plain, out )`: the frame written. -/
def Spec.frame (F : Spec) (n : Nat) (p : Term) : Bytes := F.head n ++ F.enc n (F.pb p)

open Classical in
/-- `open( in, n, plain, len )`: the nonce and the payload, if `f` is a frame that opens under the
key; else none (and nothing of `f` reaches the end). -/
noncomputable def Spec.opn (F : Spec) (f : Bytes) : Option (Nat × Term) :=
  match F.unhead (f.take 8) with
  | none => none
  | some n =>
    match F.dec n (f.drop 8) with
    | none => none
    | some x => if e : ∃ p, F.pb p = x then some (n, Classical.choose e) else none

/-- What bytes are, as a term: a frame that opens, the term it was sealed as; anything else,
nothing the network does not know. Sound only because an end's bytes are frames (`Is`): bytes that
do not open are the network's own. -/
noncomputable def Spec.read (F : Spec) (f : Bytes) : Term :=
  match F.opn f with
  | some (n, p) => sealed n p
  | none => .pub 0

/-- One end of an exchange of bytes: as `Network.End`, its datagrams byte strings. -/
structure End (S : Type) where
  start : Option S
  receive : S → Nat → Bytes → Option (S × List Bytes)
  act : S → Nat → Option (S × List Bytes)

/-- A byte end is the end of terms `e` over the wrapper: it starts as `e` does; handed bytes, it does
what `e` does handed their term; asked to act, what `e` does; and every byte string it sends is a
frame the wrapper wrote, of a nonce below 2^64, whose term is what `e` sends. -/
structure Is (F : Spec) (e : Network.End S) (E : End S) : Prop where
  start : E.start = e.start
  receive : ∀ s x f s' out, E.receive s x f = some (s', out) →
    ∃ fs : List (Nat × Term), (∀ q ∈ fs, q.1 < 2 ^ 64) ∧ out = fs.map (fun q => F.frame q.1 q.2) ∧
      e.receive s x (F.read f) = some (s', fs.map (fun q => sealed q.1 q.2))
  act : ∀ s i s' out, E.act s i = some (s', out) →
    ∃ fs : List (Nat × Term), (∀ q ∈ fs, q.1 < 2 ^ 64) ∧ out = fs.map (fun q => F.frame q.1 q.2) ∧
      e.act s i = some (s', fs.map (fun q => sealed q.1 q.2))

/-- Every world a run of two byte ends can reach. The network may hand either end any bytes, from
any address, whose term it knows: THE K4, the perfect cipher at the bytes. What it has seen is every
byte string sent, read as its term. -/
inductive Reach (F : Spec) (ea : End A) (eb : End B) : World A B → Prop where
  | start : ea.start = some a → eb.start = some b → Reach F ea eb { a := a, b := b, seen := [] }
  | to_a : Reach F ea eb w → Knows w.seen (F.read f) → ea.receive w.a x f = some (a', out) →
      Reach F ea eb { w with a := a', seen := out.map F.read ++ w.seen, handed_a := F.read f :: w.handed_a }
  | to_b : Reach F ea eb w → Knows w.seen (F.read f) → eb.receive w.b x f = some (b', out) →
      Reach F ea eb { w with b := b', seen := out.map F.read ++ w.seen, handed_b := F.read f :: w.handed_b }
  | a_acts : Reach F ea eb w → ea.act w.a i = some (a', out) →
      Reach F ea eb { w with a := a', seen := out.map F.read ++ w.seen, given_a := «given» i :: w.given_a }
  | b_acts : Reach F ea eb w → eb.act w.b i = some (b', out) →
      Reach F ea eb { w with b := b', seen := out.map F.read ++ w.seen, given_b := «given» i :: w.given_b }

/-! Proved once, of every program's wrapper. -/

/-- A frame the wrapper wrote opens to what it sealed. -/
theorem opn_frame {F : Spec} (hl : Laws F) {n : Nat} (hn : n < 2 ^ 64) (p : Term) :
    F.opn (F.frame n p) = some (n, p) := by
  have hlen := hl.len n hn
  unfold Spec.opn Spec.frame
  rw [List.take_left' hlen, hl.back n hn, List.drop_left' hlen]
  dsimp only
  rw [hl.opens n (F.pb p)]
  have e : ∃ q, F.pb q = F.pb p := ⟨p, rfl⟩
  dsimp only
  rw [dite_eq_left e]
  rw [hl.inj _ _ (Classical.choose_spec e)]

/-- A frame the wrapper wrote is read as the term it sealed. -/
theorem read_frame {F : Spec} (hl : Laws F) {n : Nat} (hn : n < 2 ^ 64) (p : Term) :
    F.read (F.frame n p) = sealed n p := by
  simp [Spec.read, opn_frame hl hn]

/-- Frames sent, read, are the terms sent. -/
theorem read_frames {F : Spec} (hl : Laws F) {fs : List (Nat × Term)} (h : ∀ q ∈ fs, q.1 < 2 ^ 64) :
    (fs.map (fun q => F.frame q.1 q.2)).map F.read = fs.map (fun q => sealed q.1 q.2) := by
  simp only [List.map_map]; apply List.map_congr_left; intro q hq; exact read_frame hl (h q hq) _

/-- What `open` gives is what the bytes are read as. -/
theorem read_of_opn {F : Spec} {f : Bytes} (h : F.opn f = some (n, p)) : F.read f = sealed n p := by
  simp [Spec.read, h]

/-- Every world two byte ends over the wrapper reach, their ends of terms reach: so every claim
proved of the exchange of terms holds of the exchange of bytes. -/
theorem reach {F : Spec} (hl : Laws F) {ea : Network.End A} {eb : Network.End B} {EA : End A}
    {EB : End B} (ha : Is F ea EA) (hb : Is F eb EB) (h : Reach F EA EB w) : Network.Reach ea eb w := by
  induction h with
  | start sa sb => exact .start (ha.start ▸ sa) (hb.start ▸ sb)
  | @to_a w f x a' out _ k r ih =>
    obtain ⟨fs, hq, rfl, he⟩ := ha.receive _ _ _ _ _ r
    have e := Network.Reach.to_a ih k he
    rw [read_frames hl hq]
    exact e
  | @to_b w f x b' out _ k r ih =>
    obtain ⟨fs, hq, rfl, he⟩ := hb.receive _ _ _ _ _ r
    have e := Network.Reach.to_b ih k he
    rw [read_frames hl hq]
    exact e
  | a_acts _ r ih =>
    obtain ⟨fs, hq, rfl, he⟩ := ha.act _ _ _ _ r
    have e := Network.Reach.a_acts ih he
    rw [read_frames hl hq]
    exact e
  | b_acts _ r ih =>
    obtain ⟨fs, hq, rfl, he⟩ := hb.act _ _ _ _ r
    have e := Network.Reach.b_acts ih he
    rw [read_frames hl hq]
    exact e

end Frames
end Network
