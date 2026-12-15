import Network
import Prooc

/-! The bytes of an exchange, around a real cipher: what `Strong::Frames` (trusted/frames.h) means,
and the theorem that carries every claim proved of two ends' terms to every run of the bytes they
hand the network. Written by hand, once, read by a person, as Network.lean is; it names no program.
Adopted from the spike of 2026-12-15 (docs/spikes/2026-12-15-cipher-bytes.md) by the owner's
decision of that day (docs/QUEUE.md item 56, G4, superseded in part).

What is trusted, read by a person once: `Spec`, `Laws`, `frame`, `frames`, `opn`, `read`, `got`,
`unframe`, `toSend`, `sends`, `End`, `Is`, `Reach`, `terms`, `bytes`, `Small` and `Codes`; and that
frames.h's C++ is `frame`, `frames`, `opn`, `got`, `toSend` and `bytes`. The payload's codec (`pe`,
`pd`) is not frames.h's: it is the adopter's, written in Lean and proved to keep the codec's laws
(`Laws.writes`, `Laws.reads`), so that a protocol's own layout of its plaintext is kept, and still
proved; and its C++, a domain the generator reads, is proved to be `pe` and `pd` (`Codes`), so that
of the codec a person reads `pe` and `pd` alone (second review, 4). Everything after "Proved once" is a theorem the kernel checks.

THE ONE K4, the perfect cipher at the bytes, in two halves. (a) Delivery, formal, in `Reach`: the
network hands an end bytes only if it knows the term they are read as (`Network.Knows` of what it has
seen, each byte string read by `read`): it cannot forge a frame that opens under the key. (b)
Confidentiality, which `Reach` does not state and every secrecy claim reads through: what anyone can
compute from the bytes sent is no more than `Network.Knows` of their terms, so a payload is not learned
from its frame, nor the key from frames, without the key; lengths are not hidden, and timing is not
modelled. Both are of one key, held by one binding, used by one wrapper for one pair of ends, each one
state from its constructor on, in one session, and never again after it (terms of other sessions, G6,
are assumed absent). Shown wrong by: a frame that opens which no end sealed (a forgery: OCB2's 2018
break; GCM under a repeated nonce); a payload, or the key, learned from frames; the key used by a
second binding, wrapper or session. The laws (`Laws`) do not imply it: a cipher whose tag ignores part
of the nonce keeps both laws and is forged (seen in the spike), so it is assumed, and named, here.

An end over the wrapper (`terms`, `bytes`) never touches a frame's bytes: frames.h opens what the
network hands it and hands the end `got`, and seals what the end gives back (`toSend`). So the end
is read from its C++ as an end of terms, as any end is (exchange.py, `--frames`), and `is` proves,
once for every such end, that its bytes are its terms over the wrapper. -/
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
and the payload's codec (`pe`, `pd`: the adopter's, its plaintext's own layout): `pe p` the bytes a
payload is written as, none if the codec writes no bytes of it; `pd x` the payload bytes are read
as, none if they are no payload's. -/
structure Spec where
  head : Nat → Bytes
  unhead : Bytes → Option Nat
  enc : Nat → Bytes → Bytes
  dec : Nat → Bytes → Option Bytes
  pe : Term → Option Bytes
  pd : Bytes → Option Term

/-- A term a C++ Strong::Term can be: each number in it fits 64 bits. -/
def Small : Term → Prop
  | .pub n => n < 2 ^ 64
  | .secret n => n < 2 ^ 64
  | .pair a b => Small a ∧ Small b
  | .seal k n p => Small k ∧ Small n ∧ Small p

/-- A payload codec's C++ (trusted/frames.h, THE CODEC), as the generator reads it from any state
`me`, IS `pe` and `pd` (the second review, 4: lawful is not enough, a codec swapping two fields both
ways keeps the laws). Of every term a C++ term can be: `has` is 1 exactly when `pe` gives bytes, 0
otherwise; `size` is their length (under 2^63, so a window can hold them); `write`, handed any window
of that length, whatever it held, leaves in it exactly those bytes. Of every byte string: `reads` is 1
exactly when `pd` gives a payload, 0 otherwise; and then `read` gives that payload. Each with no
memory error (a result at all). frames.h calls `write` only after `has` and `size`, with a window of
that size, and `read` only after `reads`. -/
structure Codes {C : Type} (pe : Term → Option Bytes) (pd : Bytes → Option Term) (me : C)
    (has : C → Term → Option (C × BitVec 8)) (size : C → Term → Option (C × BitVec 64))
    (write : C → Term → Prooc.Bytes → Option (C × Unit × Prooc.Bytes))
    (reads : C → Prooc.Bytes → Option (C × BitVec 8)) (read : C → Prooc.Bytes → Option (C × Term)) : Prop where
  has : ∀ p, Small p → (has me p).map (·.2) = some (if (pe p).isSome then 1 else 0)
  size : ∀ p x, Small p → pe p = some x → x.length < 2 ^ 63 ∧ (size me p).map (·.2) = some (BitVec.ofNat 64 x.length)
  write : ∀ p x w, Small p → pe p = some x → w.bytes.size = x.length → (write me p w).map (·.2.2.bytes.toList) = some x
  reads : ∀ w, (reads me w).map (·.2) = some (if (pd w.bytes.toList).isSome then 1 else 0)
  read : ∀ w p, pd w.bytes.toList = some p → (read me w).map (·.2) = some p

/-- What is asked of them. Of the head: eight bytes, read back (proved of its domain). Of the
cipher, what every deterministic AEAD keeps by its definition, and its test vectors check: what is
sealed opens to itself, and what opens was sealed so, byte for byte. Of the payload's codec, the
codec's two laws: what is written is read back, and what is read is what was written of it, byte for
byte (so it refuses what is not an encoding, and two payloads are two byte strings). None of these
is the K4; they are satisfiable (`Toy.laws`, `Fields.laws`). -/
structure Laws (F : Spec) : Prop where
  len : ∀ n, n < 2 ^ 64 → (F.head n).length = 8
  back : ∀ n, n < 2 ^ 64 → F.unhead (F.head n) = some n
  opens : ∀ n p, F.dec n (F.enc n p) = some p
  only : ∀ n x p, F.dec n x = some p → x = F.enc n p
  writes : ∀ p x, F.pe p = some x → F.pd x = some p
  reads : ∀ x p, F.pd x = some p → F.pe p = some x

/-- `seal( n, p, out )`: the frame written of the nonce `n` and the payload's bytes `x`. -/
def Spec.frame (F : Spec) (n : Nat) (x : Bytes) : Bytes := F.head n ++ F.enc n x

/-- What an end gives back to be sealed, as frames.h writes it: each payload's bytes by the codec,
framed under its nonce, in order; none if the codec writes no bytes of one (frames.h refuses the
step). -/
def Spec.frames (F : Spec) : List (Nat × Term) → Option (List Bytes)
  | [] => some []
  | q :: qs => match F.pe q.2, F.frames qs with
    | some x, some b => some (F.frame q.1 x :: b)
    | _, _ => none

/-- `open( in, n, p )`: the nonce and the payload, if `f` is a frame that opens under the key and
what it opens to is a payload's bytes; else none (and nothing of `f` reaches the end). -/
def Spec.opn (F : Spec) (f : Bytes) : Option (Nat × Term) :=
  match F.unhead (f.take 8) with
  | none => none
  | some n =>
    match F.dec n (f.drop 8) with
    | none => none
    | some x => (F.pd x).map fun p => (n, p)

/-- What bytes are, as a term: a frame that opens, the term it was sealed as; anything else,
nothing the network does not know. Sound only because an end's bytes are frames (`Is`): bytes that
do not open are the network's own. -/
def Spec.read (F : Spec) (f : Bytes) : Term :=
  match F.opn f with
  | some (n, p) => sealed n p
  | none => .pub 0

/-- What frames.h hands an end over it when bytes come (`Frames::take`): `pair (pub n) p` if they
are a frame that opens, its nonce and payload; `pub 0` if not. -/
def Spec.got (F : Spec) (f : Bytes) : Term :=
  match F.opn f with
  | some (n, p) => .pair (.pub n) p
  | none => .pub 0

/-- The same, of a term: a frame of the key whose nonce in the clear is the one it was sealed
with, opened to `pair (pub n) p`; anything else, `pub 0`. -/
def unframe : Term → Term
  | .pair (.pub n) (.seal (.secret 0) (.pub m) p) => if n = m then .pair (.pub n) p else .pub 0
  | _ => .pub 0

/-- What an end over the wrapper gives back, as what frames.h seals of it: `pair (pub n) p`, the
payload p sealed under the nonce n (below 2^64, as every uint64_t is); `pub _`, nothing sent;
anything else, none: frames.h refuses the step. -/
def toSend : Term → Option (List (Nat × Term))
  | .pair (.pub n) p => if n < 2 ^ 64 then some [(n, p)] else none
  | .pub _ => some []
  | _ => none

/-- What a list of what an end gives back seals, in order; none if any is none. -/
def sends : List Term → Option (List (Nat × Term))
  | [] => some []
  | t :: ts => match toSend t, sends ts with
    | some a, some b => some (a ++ b)
    | _, _ => none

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
    ∃ fs : List (Nat × Term), (∀ q ∈ fs, q.1 < 2 ^ 64) ∧ F.frames fs = some out ∧
      e.receive s x (F.read f) = some (s', fs.map (fun q => sealed q.1 q.2))
  act : ∀ s i s' out, E.act s i = some (s', out) →
    ∃ fs : List (Nat × Term), (∀ q ∈ fs, q.1 < 2 ^ 64) ∧ F.frames fs = some out ∧
      e.act s i = some (s', fs.map (fun q => sealed q.1 q.2))

/-- Every world a run of two byte ends can reach. The network may hand either end any bytes, from
any address, whose term it knows: THE K4's delivery half (the head of this file says both halves).
What it has seen is every byte string sent, read as its term. -/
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

/-- An end over the wrapper, read as an end of terms: `e` is the end as the generator read its
class (handed what frames.h hands it, giving back what frames.h seals); handed a term, it is handed
the term unsealed, and what it sends is each frame it gives back as a term. The claims of an
exchange of ends over the wrapper are proved of these. -/
def terms (e : Network.End S) : Network.End S where
  start := e.start
  receive s x t := (e.receive s x (unframe t)).bind fun r => (sends r.2).map fun fs => (r.1, fs.map fun q => sealed q.1 q.2)
  act s i := (e.act s i).bind fun r => (sends r.2).map fun fs => (r.1, fs.map fun q => sealed q.1 q.2)

/-- The same end, as its bytes run (frames.h's `take` and `act`): handed bytes, it is handed what
they open to (`got`); what it sends is each frame the wrapper writes of what it gives back. A step
whose frames are none is not taken: frames.h asks before it commits, so it gives back false and
leaves the end as it was. (frames.h also refuses a step for what is not here, an out window too
short, the library failing to open, a nonce not above every one it sealed (or 2^64 - 1), or a
reentered call: a step not taken, which every run may have. The library failing to seal comes after
the end's step, so a nonce handed to it is never handed again: that step is here, its frame sent,
and the network never has it; what the network knows of a run is then less than this says.) -/
def bytes (F : Spec) (e : Network.End S) : End S where
  start := e.start
  receive s x f := (e.receive s x (F.got f)).bind fun r => (sends r.2).bind fun fs => (F.frames fs).map fun out => (r.1, out)
  act s i := (e.act s i).bind fun r => (sends r.2).bind fun fs => (F.frames fs).map fun out => (r.1, out)

/-! Proved once, of every program's wrapper. -/

/-- A frame the wrapper wrote opens to what it sealed. -/
theorem opn_frame {F : Spec} (hl : Laws F) {n : Nat} (hn : n < 2 ^ 64) {p : Term} {x : Bytes}
    (hp : F.pe p = some x) : F.opn (F.frame n x) = some (n, p) := by
  have hlen := hl.len n hn
  unfold Spec.opn Spec.frame
  rw [List.take_left' hlen, hl.back n hn, List.drop_left' hlen]
  dsimp only
  rw [hl.opens n x]
  simp [hl.writes p x hp]

/-- A frame the wrapper wrote is read as the term it sealed. -/
theorem read_frame {F : Spec} (hl : Laws F) {n : Nat} (hn : n < 2 ^ 64) {p : Term} {x : Bytes}
    (hp : F.pe p = some x) : F.read (F.frame n x) = sealed n p := by
  simp [Spec.read, opn_frame hl hn hp]

/-- Frames sent, read, are the terms sent. -/
theorem read_frames {F : Spec} (hl : Laws F) {fs : List (Nat × Term)} {out : List Bytes}
    (h : ∀ q ∈ fs, q.1 < 2 ^ 64) (hf : F.frames fs = some out) :
    out.map F.read = fs.map (fun q => sealed q.1 q.2) := by
  induction fs generalizing out with
  | nil =>
    simp only [Spec.frames, Option.some.injEq] at hf
    subst hf
    rfl
  | cons q qs ih =>
    have hq : q.1 < 2 ^ 64 := h q (by simp)
    have hqs : ∀ r ∈ qs, r.1 < 2 ^ 64 := fun r hr => h r (by simp [hr])
    cases hp : F.pe q.2 with
    | none => simp [Spec.frames, hp] at hf
    | some x =>
      cases hb : F.frames qs with
      | none => simp [Spec.frames, hp, hb] at hf
      | some b =>
        have e : F.frame q.1 x :: b = out := by
          simpa [Spec.frames, hp, hb] using hf
        subst e
        rw [List.map_cons, List.map_cons, ih hqs hb, read_frame hl hq hp]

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
    obtain ⟨fs, hq, hf, he⟩ := ha.receive _ _ _ _ _ r
    have e := Network.Reach.to_a ih k he
    rw [read_frames hl hq hf]
    exact e
  | @to_b w f x b' out _ k r ih =>
    obtain ⟨fs, hq, hf, he⟩ := hb.receive _ _ _ _ _ r
    have e := Network.Reach.to_b ih k he
    rw [read_frames hl hq hf]
    exact e
  | a_acts _ r ih =>
    obtain ⟨fs, hq, hf, he⟩ := ha.act _ _ _ _ r
    have e := Network.Reach.a_acts ih he
    rw [read_frames hl hq hf]
    exact e
  | b_acts _ r ih =>
    obtain ⟨fs, hq, hf, he⟩ := hb.act _ _ _ _ r
    have e := Network.Reach.b_acts ih he
    rw [read_frames hl hq hf]
    exact e

/-- What the network's bytes are read as, unsealed, is what frames.h hands the end. -/
theorem unframe_read (F : Spec) (f : Bytes) : unframe (F.read f) = F.got f := by
  grind [Spec.read, Spec.got, unframe, sealed, K]

/-- A nonce one returned value gives back to be sealed is below 2^64. -/
theorem toSend_lt {t : Term} {a : List (Nat × Term)} (h : toSend t = some a) :
    ∀ q ∈ a, q.1 < 2 ^ 64 := by
  intro q hq
  cases t with
  | pub n =>
    simp [toSend] at h
    subst h
    simp at hq
  | pair x y =>
    cases x with
    | pub n =>
      simp only [toSend] at h
      split at h
      · rename_i hn
        cases h
        simp at hq
        subst hq
        exact hn
      · simp at h
    | _ => simp [toSend] at h
  | _ => simp [toSend] at h

/-- Every nonce an end gives back to be sealed is below 2^64. -/
theorem sends_lt {ts : List Term} {fs : List (Nat × Term)} (h : sends ts = some fs) :
    ∀ q ∈ fs, q.1 < 2 ^ 64 := by
  induction ts generalizing fs with
  | nil =>
    intro q hq
    simp [sends] at h
    subst h
    simp at hq
  | cons t ts ih =>
    intro q hq
    cases ht : toSend t with
    | none => simp [sends, ht] at h
    | some a =>
      cases hs : sends ts with
      | none => simp [sends, ht, hs] at h
      | some b =>
        simp [sends, ht, hs] at h
        subst h
        rcases List.mem_append.mp hq with hq | hq
        · exact toSend_lt ht q hq
        · exact ih hs q hq

/-- THE THEOREM for an end over the wrapper, proved once for every such end: its bytes are its
terms over the wrapper. With `reach`, every claim proved of an exchange of two such ends' terms
holds of every run of their bytes. -/
theorem is {F : Spec} (_hl : Laws F) (e : Network.End S) : Is F (terms e) (bytes F e) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro s x f s' out h
    obtain ⟨r, hr, h1⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨fs, hfs, h2⟩ := Option.bind_eq_some_iff.mp h1
    obtain ⟨o, ho, h3⟩ := Option.map_eq_some_iff.mp h2
    simp only [Prod.mk.injEq] at h3
    obtain ⟨rfl, rfl⟩ := h3
    refine ⟨fs, sends_lt hfs, ho, ?_⟩
    show (e.receive s x (unframe (F.read f))).bind _ = _
    rw [unframe_read, hr]
    simp [hfs]
  · intro s i s' out h
    obtain ⟨r, hr, h1⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨fs, hfs, h2⟩ := Option.bind_eq_some_iff.mp h1
    obtain ⟨o, ho, h3⟩ := Option.map_eq_some_iff.mp h2
    simp only [Prod.mk.injEq] at h3
    obtain ⟨rfl, rfl⟩ := h3
    refine ⟨fs, sends_lt hfs, ho, ?_⟩
    show (e.act s i).bind _ = _
    rw [hr]
    simp [hfs]

/-- And so, of two ends over the wrapper: every world their bytes reach, their terms reach. -/
theorem framed_reach {F : Spec} (hl : Laws F) {ea : Network.End A} {eb : Network.End B}
    (h : Reach F (bytes F ea) (bytes F eb) w) : Network.Reach (terms ea) (terms eb) w :=
  reach hl (is hl ea) (is hl eb) h

end Frames
end Network
