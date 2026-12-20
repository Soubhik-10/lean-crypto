module

public import Dsa.Native.MlLink
public import Dsa.Native.MlWire
public import Dsa.Native.MlHints

@[expose] public section
namespace Dsa.Native.MlDsa65

abbrev params := RustMl.MlDsa65

theorem parameters : params = ⟨19, 4, 49, 196, 55, 48, 6, 5, 1952, 261888⟩ := by decide

/-- FIPS widths and rejection bounds for the actual parameter initializer. -/
theorem core :
    params.beta = params.tau * params.eta ∧ params.publicBytes = 32 + 320 * params.k ∧
    params.challengeBytes + 32 * (params.gammaBits + 1) * params.ell + params.omega + params.k = 3309 ∧
    MlLink.DivisionCorrect params :=
  ⟨by decide, by decide, by decide, MlLink.divide65 params (by decide)⟩

end Dsa.Native.MlDsa65
