module
public import RustCrypto.Verification.Model
public import RustCrypto.Fors.Scalar.Total
@[expose] public section
namespace RustCrypto.WholeVerifier

theorem fors_scalar_contract : ForsContract := ForsScalar.recover_fors_statement_spec

end RustCrypto.WholeVerifier
