import Instance
import FieldsPayloadProof

/-! The sample's payload codec (proofs/FieldsPayloadProof.lean: its pe and pd, their laws, and its C++
proved to be them) in a wrapper over the stand-in cipher (`Toy`, NOT a cipher): it keeps
`Frames.Laws`, so every theorem of Frames.lean holds of it (`Fields.laws`). -/
namespace Network
namespace Frames
namespace Fields

noncomputable def spec : Spec := { Toy.spec with pe := pe, pd := pd }

theorem laws : Laws spec where
  len := Toy.laws.len
  back := Toy.laws.back
  opens := Toy.laws.opens
  only := Toy.laws.only
  writes := writes
  reads := reads

end Fields
end Frames
end Network
