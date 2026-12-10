module
public import RustCrypto.Verification.Model
public import RustCrypto.Fors.Forest.Total
@[expose] public section
namespace RustCrypto.WholeVerifier

theorem fors_simd_contract : ForsContract := ForsForest.recover_fors_statement_spec

end RustCrypto.WholeVerifier
