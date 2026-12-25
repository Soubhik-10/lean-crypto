module

public import Dsa.SlhWrapper

@[expose] public section
namespace Dsa.Native.SlhDsaShake256s

theorem parameters : RustSlh.SlhDsaShake256s = ⟨32, 8, 8, 22, 14⟩ := by decide

theorem core :
    RustSlh.signatureLen RustSlh.SlhDsaShake256s = 29792 ∧
    RustSlh.SlhDsaShake256s.Bounds ∧ Slh.Roundtrip RustSlh.SlhDsaShake256s :=
  ⟨by decide, by unfold SlhParams.Bounds; decide,
    Slh.parameter_roundtrip _ (by unfold SlhParams.Bounds; decide)⟩

theorem source : SlhWrapper.Source RustSlh.SlhDsaShake256s RustSlhApi.SlhDsaShake256s :=
  SlhWrapper.source ⟨core.2.1, by decide, by decide, by decide⟩ (by decide)

theorem prepared : SlhWrapper.Prepared RustSlh.SlhDsaShake256s 16320 :=
  SlhWrapper.prepared (by decide)

end Dsa.Native.SlhDsaShake256s
