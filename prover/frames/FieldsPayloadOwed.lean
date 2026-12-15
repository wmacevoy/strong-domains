import Frames
import Prooc
import FieldsModel

/-! The sample's, not the prover's (round 7: the codec is out of the trusted part): what the sample
proves of the payload part of its frame codec (sample/frames/fields.h, inside sample/frames/framing.h).
Its C++, as the generator read it (FieldsModel.lean), is some pe and pd from any state (`Codes`), and
they keep the two laws of a payload codec: what is written is read back, and what is read is what was
written of it, byte for byte. Proved in frames/FieldsPayloadProof.lean; frames/check.sh compiles both.
An adopter proves or assumes its own codec as it chooses; this is one way. -/
namespace Network
namespace Frames

/-- A payload codec's C++, as the generator reads it from any state `me`, IS `pe` and `pd` (the second
review, 4: lawful is not enough, a codec swapping two fields both ways keeps the laws). Of every term a
C++ term can be: `has` is 1 exactly when `pe` gives bytes, 0 otherwise; `size` is their length (under
2^63, so a window can hold them); `write`, handed any window of that length, whatever it held, leaves
in it exactly those bytes. Of every byte string: `reads` is 1 exactly when `pd` gives a payload, 0
otherwise; and then `read` gives that payload. Each with no memory error (a result at all). -/
structure Codes {C : Type} (pe : Term → Option Bytes) (pd : Bytes → Option Term) (me : C)
    (has : C → Term → Option (C × BitVec 8)) (size : C → Term → Option (C × BitVec 64))
    (write : C → Term → Prooc.Bytes → Option (C × Unit × Prooc.Bytes))
    (reads : C → Prooc.Bytes → Option (C × BitVec 8)) (read : C → Prooc.Bytes → Option (C × Term)) : Prop where
  has : ∀ p, Small p → (has me p).map (·.2) = some (if (pe p).isSome then 1 else 0)
  size : ∀ p x, Small p → pe p = some x → x.length < 2 ^ 63 ∧ (size me p).map (·.2) = some (BitVec.ofNat 64 x.length)
  write : ∀ p x w, Small p → pe p = some x → w.bytes.size = x.length → (write me p w).map (·.2.2.bytes.toList) = some x
  reads : ∀ w, (reads me w).map (·.2) = some (if (pd w.bytes.toList).isSome then 1 else 0)
  read : ∀ w p, pd w.bytes.toList = some p → (read me w).map (·.2) = some p

end Frames
end Network

structure FieldsPayload.Owed : Prop where
  «the codec is some lawful pe and pd» :
    ∃ (pe : Network.Term → Option Network.Frames.Bytes) (pd : Network.Frames.Bytes → Option Network.Term),
      (∀ p x, pe p = some x → pd x = some p) ∧ (∀ x p, pd x = some p → pe p = some x) ∧
      ∀ me : Fields, Network.Frames.Codes pe pd me Fields.has Fields.size Fields.write Fields.reads Fields.read
