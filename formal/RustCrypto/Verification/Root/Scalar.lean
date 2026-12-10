module
public import RustCrypto.Verification.Root.Model
public import RustCrypto.Verification.Fors.Scalar
public import RustCrypto.Wots.Scalar.Entry
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.WholeVerifier

theorem recover_root_scalar_contract : RootContract :=
  recover_root_with_backends WotsRecover.scalar_backend_contract fors_scalar_contract

/-- Actual public verification agrees with beta.2 for every key, message and input length. -/
@[step] theorem verify_scalar_statement (key message : Aeneas.Std.Array U8 36#usize) (bytes : Slice U8) :
    lean_sphincs.verify key message bytes ⦃ out => out = expectedVerify key message bytes.val ⦄ :=
  verify_with_recovery recover_root_scalar_contract key message bytes

end RustCrypto.WholeVerifier
