module

public import Dsa.Native.Slh

@[expose] public section
namespace Dsa.Native.SlhDsaShake256f

theorem parameters : RustSlh.SlhDsaShake256f = ⟨32, 17, 4, 35, 9⟩ := by decide

theorem core :
    RustSlh.signatureLen RustSlh.SlhDsaShake256f = 49856 ∧
    RustSlh.SlhDsaShake256f.Bounds ∧ Slh.Roundtrip RustSlh.SlhDsaShake256f :=
  ⟨by decide, by unfold SlhParams.Bounds; decide,
    Slh.parameter_roundtrip _ (by unfold SlhParams.Bounds; decide)⟩

end Dsa.Native.SlhDsaShake256f
