module
public import Dsa.Native.SlhLiveVerify

@[expose] public section
namespace Dsa.Native.SlhDsaShake256s

theorem batch : Slh.Batch.Ordered RustSlh.SlhDsaShake256s :=
  Slh.Batch.ordered _ (by decide)

theorem parameters : RustSlh.SlhDsaShake256s = ⟨32, 8, 8, 22, 14⟩ := by decide

theorem core :
    RustSlh.signatureLen RustSlh.SlhDsaShake256s = 29792 ∧
    RustSlh.SlhDsaShake256s.Bounds ∧ Slh.Roundtrip RustSlh.SlhDsaShake256s :=
  ⟨by decide, by unfold SlhParams.Bounds; decide,
    Slh.parameter_roundtrip _ (by unfold SlhParams.Bounds; decide)⟩

theorem construction : Slh.Construction.Contract RustSlh.SlhDsaShake256s :=
  Slh.Construction.contract ⟨core.2.1, by decide, by decide, by decide⟩

theorem batched_signing : Slh.Batch.Signing RustSlh.SlhDsaShake256s :=
  Slh.Batch.signing construction batch

theorem verifier : Slh.Verify.Source RustSlh.SlhDsaShake256s :=
  Slh.Verify.source ⟨core.2.1, by decide, by decide, by decide⟩

theorem live_verifier : Slh.Live.Selected RustSlh.SlhDsaShake256s :=
  Slh.Live.selected verifier (by decide)

theorem source : SlhWrapper.Source RustSlh.SlhDsaShake256s RustSlhApi.SlhDsaShake256s :=
  SlhWrapper.source ⟨core.2.1, by decide, by decide, by decide⟩ (by decide)

theorem prepared : SlhWrapper.Prepared RustSlh.SlhDsaShake256s 16320 :=
  SlhWrapper.prepared (by decide)

theorem buffers : Slh.Effects.Contract RustSlh.SlhDsaShake256s :=
  Slh.Effects.contract _

end Dsa.Native.SlhDsaShake256s
