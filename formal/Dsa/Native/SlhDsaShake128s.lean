module
public import Dsa.Native.SlhLiveVerify

@[expose] public section
namespace Dsa.Native.SlhDsaShake128s

theorem batch : Slh.Batch.Ordered RustSlh.SlhDsaShake128s :=
  Slh.Batch.ordered _ (by decide)

theorem parameters : RustSlh.SlhDsaShake128s = ⟨16, 7, 9, 14, 12⟩ := by decide

theorem core :
    RustSlh.signatureLen RustSlh.SlhDsaShake128s = 7856 ∧
    RustSlh.SlhDsaShake128s.Bounds ∧ Slh.Roundtrip RustSlh.SlhDsaShake128s :=
  ⟨by decide, by unfold SlhParams.Bounds; decide,
    Slh.parameter_roundtrip _ (by unfold SlhParams.Bounds; decide)⟩

theorem construction : Slh.Construction.Contract RustSlh.SlhDsaShake128s :=
  Slh.Construction.contract ⟨core.2.1, by decide, by decide, by decide⟩

theorem batched_signing : Slh.Batch.Signing RustSlh.SlhDsaShake128s :=
  Slh.Batch.signing construction batch

theorem verifier : Slh.Verify.Source RustSlh.SlhDsaShake128s :=
  Slh.Verify.source ⟨core.2.1, by decide, by decide, by decide⟩

theorem live_verifier : Slh.Live.Selected RustSlh.SlhDsaShake128s :=
  Slh.Live.selected verifier (by decide)

theorem source : SlhWrapper.Source RustSlh.SlhDsaShake128s RustSlhApi.SlhDsaShake128s :=
  SlhWrapper.source ⟨core.2.1, by decide, by decide, by decide⟩ (by decide)

theorem prepared : SlhWrapper.Prepared RustSlh.SlhDsaShake128s 16352 :=
  SlhWrapper.prepared (by decide)

theorem buffers : Slh.Effects.Contract RustSlh.SlhDsaShake128s :=
  Slh.Effects.contract _

end Dsa.Native.SlhDsaShake128s
