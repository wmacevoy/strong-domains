import Instance
import FieldsPayloadProof

/-! The sample's frame codec (sample/frames/framing.h over sample/frames/fields.h), in layers: the
payload codec (frames/FieldsPayloadProof.lean: its pe and pd, their laws, and its C++ proved to be
them) under the stand-in cipher (`Toy`, NOT a cipher): it keeps `Frames.Laws`, so every theorem of
Frames.lean holds of it (`Fields.laws`). The sample's, not the prover's. -/
namespace Network
namespace Frames
namespace Fields

noncomputable def layers : Layers := { Toy.layers with pe := pe, pd := pd }

noncomputable def spec : Spec := layers.spec

theorem laws : Laws spec := Layers.laws
  { len := Toy.layer_laws.len, back := Toy.layer_laws.back, opens := Toy.layer_laws.opens, writes := writes }

end Fields
end Frames
end Network
