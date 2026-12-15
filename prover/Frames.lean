import Network

/-! The bytes of an exchange, around a real cipher: what `Strong::Frames` (trusted/frames.h) means,
and the theorem that carries every claim proved of two ends' terms to every run of the bytes they
hand the network. Written by hand, once, read by a person, as Network.lean is; it names no program.
Adopted from the spike of 2026-12-15 (docs/spikes/2026-12-15-cipher-bytes.md) by the owner's
decision of that day (docs/QUEUE.md item 56, G4, superseded in part).

THE BYTES ARE OPAQUE (the owner, 2026-12-15, round 7: most earlier findings were in the C++ that
turned bytes into terms). A frame is a sealed blob the trusted part never parses: the adopter's FRAME
CODEC (`Spec`: `frame` and `opn`) turns a nonce and a payload term into the bytes of a frame and back,
head, layout and cipher together, and is the adopter's to prove or assume, as any part of its program
is; it is not here and not in frames.h. Of it this file asks one law (`Laws`): a frame it wrote opens
to what it sealed.

What is trusted, read by a person once: `Spec`, `Laws`, `frames`, `read`, `got`, `unframe`, `toSend`,
`sends`, `End`, `Is`, `Reach`, `terms`, `bytes` and `Small`; and that frames.h's C++ is `frames`, `got`,
`toSend` and `bytes`, over the codec it is handed. Everything after "Proved once" is a theorem the
kernel checks.

THE ONE K4, the perfect cipher at the bytes, in two halves, of the adopter's frame codec. (a)
Delivery, formal, in `Reach`: the network hands an end bytes only if it knows the term they are read as
(`Network.Knows` of what it has seen, each byte string read by `read`): it cannot forge a frame that
opens. (b) Confidentiality, which `Reach` does not state and every secrecy claim reads through: what
anyone can compute from the bytes sent is no more than `Network.Knows` of their terms, so a payload is
not learned from its frame, nor the key from frames, without the key; timing is not modelled. Lengths
are the codec's: that they tell nothing of a user's value is a second K4 the adopter states of its
codec (`Frames.Hides`, Sound.lean), not owed here. Both are of one key, held by one codec, lent to one
wrapper in its life (frames.h: lent, not copied, and ended once it fails to seal) for one pair of ends, each one state from its constructor on, in one session, and never again
after it (terms of other sessions, G6, are assumed absent). Shown wrong by: a frame that opens which no
end sealed (a forgery: OCB2's 2018 break; GCM under a repeated nonce); a payload, or the key, learned
from frames; the key used by a second codec, wrapper or session. `Laws` does not imply it: a codec
whose tag ignores part of the nonce keeps the law and is forged (seen in the spike), so it is assumed,
and named, here.

An end over the wrapper (`terms`, `bytes`) never touches a frame's bytes: frames.h has the codec open
what the network hands it and hands the end `got`, and has the codec seal what the end gives back
(`toSend`). So the end is read from its C++ as an end of terms, as any end is (exchange.py,
`--frames`), and `is` proves, once for every such end, that its bytes are its terms over the wrapper. -/
namespace Network
namespace Frames

abbrev Bytes := List (BitVec 8)

/-- The key the two ends share. -/
def K : Term := .secret 0

/-- A frame of the nonce `n` and the payload `p`, as a term: the nonce in the clear beside the
payload sealed under the key with it. -/
def sealed (n : Nat) (p : Term) : Term := .pair (.pub n) (.seal K (.pub n) p)

/-- The adopter's frame codec, as opaque to the trusted part as the bytes it writes: `frame n p`, the
bytes of the frame of the nonce `n` and the payload `p` (none if it writes none); `opn f`, the nonce
and payload the bytes `f` open to (none if they are not a frame that opens). -/
structure Spec where
  frame : Nat → Term → Option Bytes
  opn : Bytes → Option (Nat × Term)

/-- A term a C++ Strong::Term can be: each number in it fits 64 bits. -/
def Small : Term → Prop
  | .pub n => n < 2 ^ 64
  | .secret n => n < 2 ^ 64
  | .pair a b => Small a ∧ Small b
  | .seal k n p => Small k ∧ Small n ∧ Small p

/-- What is asked of the codec: a frame it wrote, of a nonce below 2^64, opens to what it sealed. Not
the K4; satisfiable (frames/Instance.lean). -/
structure Laws (F : Spec) : Prop where
  opens : ∀ n p f, n < 2 ^ 64 → F.frame n p = some f → F.opn f = some (n, p)

/-- What an end gives back to be sealed, as frames.h has the codec seal it: each payload's frame
under its nonce, in order; none if the codec writes none of one (frames.h refuses the step). -/
def Spec.frames (F : Spec) : List (Nat × Term) → Option (List Bytes)
  | [] => some []
  | q :: qs => match F.frame q.1 q.2, F.frames qs with
    | some x, some b => some (x :: b)
    | _, _ => none

/-- What bytes are, as a term: a frame that opens, the term it was sealed as; anything else,
nothing the network does not know. Sound only because an end's bytes are frames (`Is`): bytes that
do not open are the network's own. -/
def Spec.read (F : Spec) (f : Bytes) : Term :=
  match F.opn f with
  | some (n, p) => sealed n p
  | none => .pub 0

/-- What frames.h hands an end over it when bytes come (`Frames::take`): `pair (pub n) p` if the
codec opens them, to the nonce n and the payload p; `pub 0` if not. -/
def Spec.got (F : Spec) (f : Bytes) : Term :=
  match F.opn f with
  | some (n, p) => .pair (.pub n) p
  | none => .pub 0

/-- The same, of a term: a frame of the key whose nonce in the clear is the one it was sealed
with, opened to `pair (pub n) p`; anything else, `pub 0`. -/
def unframe : Term → Term
  | .pair (.pub n) (.seal (.secret 0) (.pub m) p) => if n = m then .pair (.pub n) p else .pub 0
  | _ => .pub 0

/-- What an end over the wrapper gives back, as what frames.h has the codec seal of it: `pair (pub n) p`,
the payload p sealed under the nonce n (below 2^64, as every uint64_t is); `pub _`, nothing sent;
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
frame the codec wrote, of a nonce below 2^64, whose term is what `e` sends. -/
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
the codec opens them to (`got`); what it sends is each frame the codec writes of what it gives back. A
step whose frames are none is not taken: frames.h has the codec seal before it commits the end's step,
so it gives back false and leaves the end as it was. (frames.h also refuses a step for what is not
here: the codec failing, to open or to seal (an out window too short, the library failing); a nonce not
above every one handed to the codec before, or 2^64 - 1; a reentered call. Each is a step not taken,
which every run may have, the end as it was; a nonce the codec was handed is never handed it again.) -/
def bytes (F : Spec) (e : Network.End S) : End S where
  start := e.start
  receive s x f := (e.receive s x (F.got f)).bind fun r => (sends r.2).bind fun fs => (F.frames fs).map fun out => (r.1, out)
  act s i := (e.act s i).bind fun r => (sends r.2).bind fun fs => (F.frames fs).map fun out => (r.1, out)

/-! Proved once, of every program's wrapper. -/

/-- A frame the codec wrote is read as the term it sealed. -/
theorem read_frame {F : Spec} (hl : Laws F) {n : Nat} (hn : n < 2 ^ 64) {p : Term} {x : Bytes}
    (hp : F.frame n p = some x) : F.read x = sealed n p := by
  simp [Spec.read, hl.opens n p x hn hp]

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
    cases hp : F.frame q.1 q.2 with
    | none => simp [Spec.frames, hp] at hf
    | some x =>
      cases hb : F.frames qs with
      | none => simp [Spec.frames, hp, hb] at hf
      | some b =>
        have e : x :: b = out := by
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
