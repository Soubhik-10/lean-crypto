module

public import Dsa.Native.MlRoundtrip

@[expose] public section
namespace Dsa.Native.MlDsa44

abbrev params := RustMl.MlDsa44

theorem embedded (soft : Bool) (v : Nat) (h : v < Dsa.Ml.Arithmetic.q) :
    let x := v + params.gamma2 - 1
    let parts := MlEmbedded.divide soft (2 * params.gamma2) (BitVec.ofNat 32 x)
    parts.1.toNat = x / (2 * params.gamma2) ∧ parts.2.toNat = x % (2 * params.gamma2) :=
  MlEmbedded.decompose soft params (by decide) v h

theorem parameters : params = ⟨17, 2, 39, 78, 80, 32, 4, 4, 1312, 95232⟩ := by decide

/-- FIPS widths and rejection bounds for the actual parameter initializer. -/
theorem core :
    params.beta = params.tau * params.eta ∧ params.publicBytes = 32 + 320 * params.k ∧
    params.challengeBytes + 32 * (params.gammaBits + 1) * params.ell + params.omega + params.k = 2420 ∧
    MlLink.DivisionCorrect params :=
  ⟨by decide, by decide, by decide, MlLink.divide44 params (by decide)⟩

theorem prepared (t : MlTransform.Target) (s : MlTransform.Samplers params)
    (seed : LeanCrypto.Field 32) : MlTransform.Prepared 1312 t s seed :=
  MlTransform.prepared Dsa.Ml.Wrapper.layout44.2 t s seed

theorem native_verdict : MlComposition.Verdict params :=
  MlComposition.verdict (.inl rfl)

theorem public_roundtrip : MlComposition.PublicRoundtrip params :=
  MlComposition.public_roundtrip (.inl rfl)

end Dsa.Native.MlDsa44
