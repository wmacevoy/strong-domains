import Network
import Frames

/-! THE OPERATION LIST, PROVED SOUND (the owner's choice of 2026-12-15, after five rounds of review of
Strong::Frames each found the list could do what the model did not account for). Written by hand,
read by a person, as Network.lean is; its statements are what is trusted, its proofs the kernel checks.

The model (`Network.Knows`) treats a user's value, `secret k`, as a name: the network knows it only
if it is sent, or opened from a seal whose key it knows. Its number k says nothing, as a name says
nothing of what it names. So the model is sound only if nothing an end does tells one name from
another: if an end could turn `secret k` into a number it sends in the clear (`secret_number`), or
make `secret k` of a number the network chose (`secret`), the network would know a value the model
says it does not (docs/reviews/2026-12-15-fresh-review-frames.md, 1); and if it could compare two
users' values, it could send in the clear whether they are equal (docs/reviews/2026-12-15-fresh-
review-frames-sound.md), so only a `pub` may be a nonce, and only the key or a `pub` a key
(`Ops.sealable`, Network.lean). The statement of that is merging: map users' values to users' values,
any way at all, even two to one, the key kept (`Merge`), and every operation an end may do to a term
gives the merged result, and every number or truth it gives is unchanged (`Sound`, one field for each
operation; `Ops.sound` proves it). So no operation tells whether two users' values are equal (red:
the comparison as it was, `Renamed.lean`, `opens_unrestricted_unmerged`). Then, for a one to one
merge (`Renaming`: the network's own `Knows.twice` tells two sealed terms apart, which honest ends
never let it use), every world two such ends reach, renamed, they reach too, the numbers the network
saw unchanged (`Reach.rename`): what the network sees in the clear is the same whichever values the
users gave. Over the wrapper the same holds of every world of bytes (`Frames.framed_rename`).

A frame's length is the adopter's frame codec's (Frames.lean: the bytes are opaque). That it tells
nothing of a user's value is A NAMED K4 an adopter states of its codec (`Frames.Hides`), not owed by
the prover; with it, the frames of payloads and of their merges are as long (`Frames.frames_lengths`).
Shown wrong by a codec whose frame of one value is longer than of another: the sample's fails it (17
bytes for 1, 18 for 256: `fields_not_hides`, Renamed.lean), so a protocol over it tells the network
something of its users' values by length.

The list is reader.py's `TERM_OPS` (trusted/term.h's functions) less exchange.py's `CODEC_ONLY`,
with `opened_in` (a handle's open); frames/check.sh checks the names are this structure's fields.
`secret` and `secret_number` are not sound (`Ops.secret_unsound`, `Ops.secret_number_unsound`): they
are a codec's alone, whose bytes are sealed. Not here: that an end's model is made of the list
(the generator's reading, which refuses anything else done to a term), and that frames.h is
`Frames.bytes` (read by a person, and run). -/
namespace Network

/-- A merge of users' values: the key (`secret 0`) kept, and no user's value made the key; two
values may be made one. -/
structure Merge (ρ : Nat → Nat) : Prop where
  key : ρ 0 = 0
  user : ∀ a, ρ a = 0 → a = 0

/-- A renaming of users' values: one to one, and the key (`secret 0`) kept. -/
structure Renaming (ρ : Nat → Nat) : Prop where
  key : ρ 0 = 0
  one : ∀ a b, ρ a = ρ b → a = b

/-- A term with each user's value renamed; numbers in the clear are not. -/
def Term.rename (ρ : Nat → Nat) : Term → Term
  | .pub n => .pub n
  | .secret n => .secret (ρ n)
  | .pair a b => .pair (a.rename ρ) (b.rename ρ)
  | .seal k n p => .seal (k.rename ρ) (n.rename ρ) (p.rename ρ)

/-- What every operation an end may do to a term (`Network.Ops`, trusted/term.h) keeps of a merge:
one that gives a term gives the merged term of merged arguments; one that gives a number or a truth
gives the same of them. -/
structure Sound (ρ : Nat → Nat) : Prop where
  pub : ∀ n, (Ops.pub n).rename ρ = Ops.pub n
  key : Ops.key.rename ρ = Ops.key
  pair : ∀ a b, (Ops.pair a b).rename ρ = Ops.pair (a.rename ρ) (b.rename ρ)
  first : ∀ t, (Ops.first t).rename ρ = Ops.first (t.rename ρ)
  second : ∀ t, (Ops.second t).rename ρ = Ops.second (t.rename ρ)
  is_pub : ∀ t, Ops.is_pub (t.rename ρ) = Ops.is_pub t
  number : ∀ t, Ops.number (t.rename ρ) = Ops.number t
  is_pair : ∀ t, Ops.is_pair (t.rename ρ) = Ops.is_pair t
  is_secret : ∀ t, Ops.is_secret (t.rename ρ) = Ops.is_secret t
  «seal» : ∀ k n p, (Ops.seal k n p).rename ρ = Ops.seal (k.rename ρ) (n.rename ρ) (p.rename ρ)
  opens : ∀ k n t, Ops.opens (k.rename ρ) (n.rename ρ) (t.rename ρ) = Ops.opens k n t
  opened : ∀ k n t, (Ops.opened k n t).rename ρ = Ops.opened (k.rename ρ) (n.rename ρ) (t.rename ρ)
  opened_in : ∀ k n t, (Ops.opened_in k n t).rename ρ = Ops.opened_in (k.rename ρ) (n.rename ρ) (t.rename ρ)

/-- One end that treats users' values as names: renaming them in what it is handed and given (its
state renamed by `r`) renames them in its next state and in what it sends. -/
structure End.Respects (ρ : Nat → Nat) (r : S → S) (e : End S) : Prop where
  start : e.start.map r = e.start
  receive : ∀ s x t, e.receive (r s) x (t.rename ρ) = (e.receive s x t).map fun o => (r o.1, o.2.map (Term.rename ρ))
  act : ∀ s i j, («given» i).rename ρ = «given» j → e.act (r s) j = (e.act s i).map fun o => (r o.1, o.2.map (Term.rename ρ))

/-- A world with each user's value renamed: in each end's state (by `ra`, `rb`), in what was seen,
handed and given. -/
def World.rename (ρ : Nat → Nat) (ra : A → A) (rb : B → B) (w : World A B) : World A B where
  a := ra w.a
  b := rb w.b
  seen := w.seen.map (Term.rename ρ)
  handed_a := w.handed_a.map (Term.rename ρ)
  handed_b := w.handed_b.map (Term.rename ρ)
  given_a := w.given_a.map (Term.rename ρ)
  given_b := w.given_b.map (Term.rename ρ)

/-! Proved. -/

theorem Term.rename_one {ρ : Nat → Nat} (hρ : Renaming ρ) {s t : Term} (h : s.rename ρ = t.rename ρ) : s = t := by
  induction s generalizing t with
  | pub n =>
    cases t with
    | pub m => simp only [Term.rename, Term.pub.injEq] at h; rw [h]
    | secret m => simp [Term.rename] at h
    | pair a b => simp [Term.rename] at h
    | «seal» k p q => simp [Term.rename] at h
  | secret n =>
    cases t with
    | secret m =>
      simp only [Term.rename, Term.secret.injEq] at h
      rw [hρ.one n m h]
    | pub m => simp [Term.rename] at h
    | pair a b => simp [Term.rename] at h
    | «seal» k p q => simp [Term.rename] at h
  | pair a b iha ihb =>
    cases t with
    | pair c d =>
      simp only [Term.rename, Term.pair.injEq] at h
      rw [iha h.1, ihb h.2]
    | _ => simp [Term.rename] at h
  | «seal» k n p ihk ihn ihp =>
    cases t with
    | «seal» k' n' p' =>
      simp only [Term.rename, Term.seal.injEq] at h
      rw [ihk h.1, ihn h.2.1, ihp h.2.2]
    | _ => simp [Term.rename] at h

theorem Renaming.merge {ρ : Nat → Nat} (hρ : Renaming ρ) : Merge ρ :=
  by grind [Term.rename, Ops.sealable, Ops.seal, Ops.opens, Ops.opened, Merge, Renaming]

theorem ops_sound_zero {ρ : Nat → Nat} (hρ : Merge ρ) (k : Nat) : ρ k = 0 ↔ k = 0 :=
  ⟨hρ.user k, fun h => h ▸ hρ.key⟩

theorem ops_sound_sealable {ρ : Nat → Nat} (hρ : Merge ρ) (k n : Term) :
    Ops.sealable (k.rename ρ) (n.rename ρ) = Ops.sealable k n := by
  cases k with
  | pub a => cases n <;> simp [Term.rename, Ops.sealable]
  | secret m =>
    by_cases hm : m = 0
    · subst hm
      cases n <;> simp [Term.rename, Ops.sealable, hρ.key]
    · have hne : ρ m ≠ 0 := fun h => hm (hρ.user m h)
      cases n <;> simp [Term.rename, Ops.sealable, hm, hne]
  | pair a b => cases n <;> simp [Term.rename, Ops.sealable]
  | «seal» a b c => cases n <;> simp [Term.rename, Ops.sealable]

theorem ops_sound_fixed {ρ : Nat → Nat} (hρ : Merge ρ) {k n : Term} (h : Ops.sealable k n = true) :
    k.rename ρ = k ∧ n.rename ρ = n := by
  cases k with
  | pub m => cases n with
    | pub p => simp [Term.rename]
    | _ => simp at h
  | secret m =>
    cases n with
    | pub p =>
      simp only [Ops.sealable] at h
      split at h <;> simp_all [Term.rename, hρ.key]
    | _ => simp at h
  | pair a b => simp at h
  | «seal» a b c => simp at h

theorem ops_sound_beq_fixed {ρ : Nat → Nat} (hρ : Merge ρ) {k n : Term} (h : Ops.sealable k n = true) (t u : Term) :
    (t.rename ρ == k) = (t == k) ∧ (u.rename ρ == n) = (u == n) := by
  have hn : ∃ p, n = .pub p := by
    cases n with
    | pub p => exact ⟨p, rfl⟩
    | _ => cases k <;> simp [Ops.sealable] at h
  obtain ⟨p, rfl⟩ := hn
  constructor
  · rw [Bool.eq_iff_iff]
    simp only [beq_iff_eq]
    cases k with
    | pub m => cases t <;> simp [Term.rename]
    | secret m =>
      have hm : m = 0 := by
        cases m with
        | zero => rfl
        | succ m => simp [Ops.sealable] at h
      subst hm
      cases t with
      | pub j => simp [Term.rename]
      | secret j =>
        simp only [Term.rename, Term.secret.injEq]
        exact ⟨hρ.user j, fun e => by subst e; exact hρ.key⟩
      | pair a b => simp [Term.rename]
      | «seal» a b c => simp [Term.rename]
    | pair a b => simp [Ops.sealable] at h
    | «seal» a b c => simp [Ops.sealable] at h
  · rw [Bool.eq_iff_iff]
    simp only [beq_iff_eq]
    cases u <;> simp [Term.rename]

theorem ops_sound_seal {ρ : Nat → Nat} (hρ : Merge ρ) (k n p : Term) :
    (Ops.seal k n p).rename ρ = Ops.seal (k.rename ρ) (n.rename ρ) (p.rename ρ) := by
  have e := ops_sound_sealable hρ k n
  simp only [Ops.seal, e]
  split <;> simp [Term.rename]

theorem ops_sound_opens {ρ : Nat → Nat} (hρ : Merge ρ) (k n t : Term) :
    Ops.opens (k.rename ρ) (n.rename ρ) (t.rename ρ) = Ops.opens k n t := by
  cases t with
  | pub m => simp [Ops.opens, Term.rename]
  | secret m => simp [Ops.opens, Term.rename]
  | pair a b => simp [Ops.opens, Term.rename]
  | «seal» k' n' p =>
    simp only [Ops.opens, Term.rename]
    by_cases h : Ops.sealable k n = true
    · obtain ⟨hk, hn⟩ := ops_sound_fixed hρ h
      have hb := ops_sound_beq_fixed hρ h k' n'
      rw [hk, hn, hb.1, hb.2]
    · have h' : Ops.sealable k n = false := Bool.eq_false_iff.mpr h
      have hs := ops_sound_sealable hρ k n
      simp only [hs, h', Bool.false_and]

theorem ops_sound_opened {ρ : Nat → Nat} (hρ : Merge ρ) (k n t : Term) :
    (Ops.opened k n t).rename ρ = Ops.opened (k.rename ρ) (n.rename ρ) (t.rename ρ) := by
  cases t with
  | pub m => rfl
  | secret m => rfl
  | pair a b => rfl
  | «seal» k' n' p =>
    by_cases hs : Ops.sealable k n = true
    · obtain ⟨hk, hn⟩ := ops_sound_fixed hρ hs
      obtain ⟨hb1, hb2⟩ := ops_sound_beq_fixed hρ hs k' n'
      unfold Ops.opened
      simp only [Term.rename]
      rw [hk, hn, hs, hb1, hb2]
      by_cases hc : (k' == k && n' == n) = true
      · simp [hc]
      · simp [hc, Term.rename]
    · have hs0 : Ops.sealable k n = false := Bool.eq_false_iff.2 hs
      have hs' : Ops.sealable (k.rename ρ) (n.rename ρ) = false := by
        rw [ops_sound_sealable hρ k n]; exact hs0
      unfold Ops.opened
      simp only [hs0, hs', Bool.false_and, Bool.false_eq_true, ite_false, Term.rename]

theorem ops_sound_opened_in {ρ : Nat → Nat} (hρ : Merge ρ) (k n t : Term) :
    (Ops.opened_in k n t).rename ρ = Ops.opened_in (k.rename ρ) (n.rename ρ) (t.rename ρ) := by
  unfold Ops.opened_in
  rw [ops_sound_opens hρ k n t]
  by_cases h : Ops.opens k n t <;> simp [h, ops_sound_opened hρ]

/-- THE THEOREM of the list: every operation an end may do to a term keeps every merge, so none tells
whether two users' values are equal. -/
theorem Ops.sound {ρ : Nat → Nat} (hρ : Merge ρ) : Sound ρ := by
  constructor
  · intro n; rfl
  · simp [Ops.key, Term.rename, hρ.key]
  · intro a b; rfl
  · intro t; cases t <;> simp [Term.rename, Ops.first]
  · intro t; cases t <;> simp [Term.rename, Ops.second]
  · intro t; cases t <;> simp [Term.rename, Ops.is_pub]
  · intro t; cases t <;> simp [Term.rename, Ops.number]
  · intro t; cases t <;> simp [Term.rename, Ops.is_pair]
  · intro t
    rcases t with m | k | ⟨a, b⟩ | ⟨k, n, p⟩
    · simp [Term.rename, Ops.is_secret]
    · by_cases h : k = 0
      · subst h; simp [Term.rename, Ops.is_secret, hρ.key]
      · have h' : ρ k ≠ 0 := fun e => h ((ops_sound_zero hρ k).1 e)
        have e1 : (ρ k != 0) = true := by simpa using h'
        have e2 : (k != 0) = true := by simpa using h
        simp [Term.rename, Ops.is_secret, e1, e2]
    · simp [Term.rename, Ops.is_secret]
    · simp [Term.rename, Ops.is_secret]
  · intro k n p; exact ops_sound_seal hρ k n p
  · intro k n t; exact ops_sound_opens hρ k n t
  · intro k n t; exact ops_sound_opened hρ k n t
  · intro k n t; exact ops_sound_opened_in hρ k n t

/-- Red: `secret_number` does not keep a renaming (it tells one user's value from another). -/
theorem Ops.secret_number_unsound :
    ¬ ∀ ρ, Renaming ρ → ∀ t, Ops.secret_number (t.rename ρ) = Ops.secret_number t := by
  intro h
  have hswap : Renaming (fun n => if n = 1 then 2 else if n = 2 then 1 else n) := by
    refine ⟨by simp, ?_⟩
    intro a b hab
    by_cases ha1 : a = 1 <;> by_cases ha2 : a = 2 <;> by_cases hb1 : b = 1 <;> by_cases hb2 : b = 2 <;>
      simp_all
  have h1 := h _ hswap (.secret 1)
  simp [Term.rename, Ops.secret_number] at h1

/-- Red: `secret` does not (it makes a user's value of a number in the clear). -/
theorem Ops.secret_unsound :
    ¬ ∀ ρ, Renaming ρ → ∀ k, (Ops.secret k).rename ρ = Ops.secret k := by
  intro h
  have hr : Renaming (fun n => if n = 1 then 2 else if n = 2 then 1 else n) := by
    refine ⟨by simp, ?_⟩
    intro a b hab
    split at hab <;> (try split at hab) <;> (try split at hab) <;> (try split at hab) <;> (try split at hab) <;> omega
  have h1 := h _ hr 1#64
  simp [Ops.secret, Term.rename] at h1


/-- What the network knows of what it saw, renamed, it knows of what it saw renamed. -/
theorem Knows.rename {ρ : Nat → Nat} (hρ : Renaming ρ) {seen : List Term} {t : Term}
    (h : Knows seen t) : Knows (seen.map (Term.rename ρ)) (t.rename ρ) := by
  induction h with
  | sent hm => exact .sent (List.mem_map_of_mem hm)
  | pub n => exact .pub n
  | pair ha hb iha ihb => exact .pair iha ihb
  | fst _ ih => exact .fst ih
  | snd _ ih => exact .snd ih
  | make hk hn hp ihk ihn ihp => exact .make ihk ihn ihp
  | opened h1 h2 ih1 ih2 => exact .opened ih1 ih2
  | nonce _ ih => exact .nonce ih
  | twice h1 h2 hne ih1 ih2 => exact .twice ih1 ih2 (fun e => hne (Term.rename_one hρ e))

/-- Every world two ends that treat users' values as names reach, renamed, they reach. -/
theorem Reach.rename {ρ : Nat → Nat} (hρ : Renaming ρ) {ea : End A} {eb : End B} {ra : A → A} {rb : B → B}
    (ha : ea.Respects ρ ra) (hb : eb.Respects ρ rb) (h : Reach ea eb w) : Reach ea eb (w.rename ρ ra rb) := by
  induction h with
  | @start a b sa sb =>
    have fa : ra a = a := by
      have := ha.start
      rw [sa] at this
      simpa using this
    have fb : rb b = b := by
      have := hb.start
      rw [sb] at this
      simpa using this
    simp only [World.rename, fa, fb, List.map_nil]
    exact .start sa sb
  | @to_a w t x a' out hw k r ih =>
    have r' : ea.receive (ra w.a) x (t.rename ρ) = some (ra a', out.map (Term.rename ρ)) := by
      rw [ha.receive, r]; rfl
    have e := Reach.to_a ih (Knows.rename hρ k) r'
    simpa [World.rename, List.map_append] using e
  | @to_b w t x b' out hw k r ih =>
    have r' : eb.receive (rb w.b) x (t.rename ρ) = some (rb b', out.map (Term.rename ρ)) := by
      rw [hb.receive, r]; rfl
    have e := Reach.to_b ih (Knows.rename hρ k) r'
    simpa [World.rename, List.map_append] using e
  | @a_acts w i a' out hw r ih =>
    have hpos : ρ (i + 1) ≠ 0 := fun h0 => by
      have := hρ.one (i + 1) 0 (h0.trans hρ.key.symm)
      omega
    have hj : («given» i).rename ρ = «given» (ρ (i + 1) - 1) := by
      have : ρ (i + 1) - 1 + 1 = ρ (i + 1) := by omega
      simp [given, Term.rename, this]
    have r' : ea.act (ra w.a) (ρ (i + 1) - 1) = some (ra a', out.map (Term.rename ρ)) := by
      rw [ha.act _ _ _ hj, r]; rfl
    have e := Reach.a_acts ih r'
    simp only [World.rename, List.map_cons, List.map_append, hj]
    exact e
  | @b_acts w i b' out hw r ih =>
    have hpos : ρ (i + 1) ≠ 0 := fun h0 => by
      have := hρ.one (i + 1) 0 (h0.trans hρ.key.symm)
      omega
    have hj : («given» i).rename ρ = «given» (ρ (i + 1) - 1) := by
      have : ρ (i + 1) - 1 + 1 = ρ (i + 1) := by omega
      simp [given, Term.rename, this]
    have r' : eb.act (rb w.b) (ρ (i + 1) - 1) = some (rb b', out.map (Term.rename ρ)) := by
      rw [hb.act _ _ _ hj, r]; rfl
    have e := Reach.b_acts ih r'
    simp only [World.rename, List.map_cons, List.map_append, hj]
    exact e

namespace Frames

/-- A NAMED K4, of an adopter's frame codec, stated by the adopter, not owed by the prover: a frame's
length tells nothing of a user's value. Of a nonce below 2^64, a term a C++ term can be, and any merge
of users' values that keeps numbers under 2^64, the frame of the payload and of its merge are as long,
or neither is written. Shown wrong by a codec whose frame of one value is longer than of another (the
sample's: `fields_not_hides`, Renamed.lean). -/
def Hides (F : Spec) : Prop :=
  ∀ ρ, Merge ρ → (∀ n, n < 2 ^ 64 → ρ n < 2 ^ 64) → ∀ n p, n < 2 ^ 64 → Small p →
    (F.frame n (p.rename ρ)).map List.length = (F.frame n p).map List.length

theorem unframe_rename_key {ρ : Nat → Nat} (hρ : Renaming ρ) (j : Nat) : ρ j = 0 ↔ j = 0 :=
  ⟨fun h => hρ.one j 0 (h.trans hρ.key.symm), fun h => h ▸ hρ.key⟩

theorem unframe_rename {ρ : Nat → Nat} (hρ : Renaming ρ) (t : Term) :
    unframe (t.rename ρ) = (unframe t).rename ρ := by
  cases t with
  | pub n => rfl
  | secret n => rfl
  | «seal» k n p => rfl
  | pair a b =>
    cases a with
    | pub n =>
      cases b with
      | pub _ => rfl
      | secret _ => rfl
      | pair _ _ => rfl
      | «seal» k m p =>
        cases k with
        | pub _ => rfl
        | pair _ _ => rfl
        | «seal» _ _ _ => rfl
        | secret j =>
          by_cases hj : j = 0
          · subst hj
            simp only [Term.rename, hρ.key]
            cases m with
            | pub m =>
              by_cases hnm : n = m
              · simp [unframe, Term.rename, hnm]
              · simp [unframe, Term.rename, hnm]
            | _ => simp [unframe, Term.rename]
          · have hr : ρ j ≠ 0 := fun h => hj ((unframe_rename_key hρ j).mp h)
            simp [unframe, Term.rename, hr, hj]
    | secret _ => rfl
    | pair _ _ => rfl
    | «seal» _ _ _ => rfl

theorem sends_rename_toSend (ρ : Nat → Nat) (t : Term) :
    toSend (t.rename ρ) = (toSend t).map (List.map fun q => (q.1, q.2.rename ρ)) := by
  cases t with
  | pub n => simp [Term.rename, toSend]
  | secret n => simp [Term.rename, toSend]
  | «seal» k n p => simp [Term.rename, toSend]
  | pair a b =>
    cases a with
    | pub n =>
      by_cases h : n < 2 ^ 64 <;> simp [Term.rename, toSend, h]
    | secret m => simp [Term.rename, toSend]
    | pair x y => simp [Term.rename, toSend]
    | «seal» k m p => simp [Term.rename, toSend]

theorem sends_rename (ρ : Nat → Nat) (ts : List Term) :
    sends (ts.map (Term.rename ρ)) = (sends ts).map (List.map fun q => (q.1, q.2.rename ρ)) := by
  induction ts with
  | nil => simp [sends]
  | cons t ts ih =>
    simp only [List.map_cons, sends, sends_rename_toSend, ih]
    cases h1 : toSend t <;> cases h2 : sends ts <;> simp

/-- A frame's sealing commutes with renaming: the key is kept, so only the payload is renamed. -/
theorem terms_respects_sealed {ρ : Nat → Nat} (hρ : Renaming ρ) (n : Nat) (p : Term) :
    (sealed n p).rename ρ = sealed n (p.rename ρ) := by
  have h0 := hρ.key
  simp [sealed, K, Term.rename, h0]

/-- The wrapper keeps it: an end over it treats users' values as names if the end does. -/
theorem terms_respects {ρ : Nat → Nat} (hρ : Renaming ρ) {e : Network.End S} {r : S → S}
    (h : e.Respects ρ r) : (terms e).Respects ρ r := by
  refine ⟨h.start, ?_, ?_⟩
  · intro s x t
    simp only [terms]
    rw [unframe_rename hρ, h.receive]
    cases hr : e.receive s x (unframe t) with
    | none => simp
    | some q =>
      simp [sends_rename]
      congr 1
      funext fs
      simp [Function.comp_def, List.map_map, terms_respects_sealed hρ]
  · intro s i j hij
    simp only [terms]
    rw [h.act s i j hij]
    cases hr : e.act s i with
    | none => simp
    | some q =>
      simp [sends_rename]
      congr 1
      funext fs
      simp [Function.comp_def, List.map_map, terms_respects_sealed hρ]

/-- And so, of two such ends over the wrapper: every world their bytes reach, renamed, their terms
reach: the numbers in the clear are the same whichever values the users gave. -/
theorem framed_rename {F : Spec} (hl : Laws F) {ρ : Nat → Nat} (hρ : Renaming ρ) {ea : Network.End A}
    {eb : Network.End B} {ra : A → A} {rb : B → B} (ha : ea.Respects ρ ra) (hb : eb.Respects ρ rb)
    (h : Reach F (bytes F ea) (bytes F eb) w) : Network.Reach (terms ea) (terms eb) (w.rename ρ ra rb) :=
  Network.Reach.rename hρ (terms_respects hρ ha) (terms_respects hρ hb) (framed_reach hl h)

/-- A frame's length tells nothing of a user's value: the frames written of payloads and of their
merges are as long, one by one (or neither is written), of a codec that hides (the K4 `Hides`). -/
theorem frames_lengths {F : Spec} (hh : Hides F) {ρ : Nat → Nat} (hρ : Merge ρ)
    (hs : ∀ n, n < 2 ^ 64 → ρ n < 2 ^ 64) {fs : List (Nat × Term)} (hp : ∀ q ∈ fs, q.1 < 2 ^ 64 ∧ Small q.2) :
    (F.frames (fs.map fun q => (q.1, q.2.rename ρ))).map (List.map List.length) = (F.frames fs).map (List.map List.length) := by
  induction fs with
  | nil => rfl
  | cons q qs ih =>
    have hq := hp q (List.mem_cons_self ..)
    have hqs : ∀ r ∈ qs, r.1 < 2 ^ 64 ∧ Small r.2 := fun r hr => hp r (List.mem_cons_of_mem _ hr)
    have hl := hh ρ hρ hs q.1 q.2 hq.1 hq.2
    have ih' := ih hqs
    simp only [List.map_cons, Spec.frames]
    generalize F.frame q.1 (q.2.rename ρ) = A at hl ⊢
    generalize F.frame q.1 q.2 = B at hl ⊢
    generalize F.frames (qs.map fun q => (q.1, q.2.rename ρ)) = C at ih' ⊢
    generalize F.frames qs = D at ih' ⊢
    cases A <;> cases B <;> cases C <;> cases D <;> simp_all

end Frames
end Network
