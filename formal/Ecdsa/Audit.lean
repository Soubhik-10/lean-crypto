import LeanCrypto.Audit

open Lean

private def audit : CoreM Unit := do
  let required : List Name := [
    `Ecdsa.der_accept, `Ecdsa.der_roundtrip, `Ecdsa.both_s, `Ecdsa.sec1_reject, `Ecdsa.codec,
    `Ecdsa.carry, `Ecdsa.borrow, `Ecdsa.mac, `Ecdsa.once, `Ecdsa.finish_correct,
    `Ecdsa.redc, `Ecdsa.square_correct, `Ecdsa.signature_x, `Ecdsa.key_valid,
    `Ecdsa.sign_errors, `Ecdsa.retry, `Ecdsa.accept, `Ecdsa.roundtrip,
    `Ecdsa.add_affine, `Ecdsa.double_affine, `Ecdsa.double_infinity, `Ecdsa.addition_flags,
    `Ecdsa.to_affine, `Ecdsa.scaled_x, `Ecdsa.finite_flags,
    `Ecdsa.comb_columns, `Ecdsa.mul_generator, `Ecdsa.odd_window, `Ecdsa.odd_multiple,
    `Ecdsa.exceptional_add, `Ecdsa.generated, `Ecdsa.invalid, `Ecdsa.mont_finish,
    `Ecdsa.mont_cancel, `Ecdsa.mont_invariant, `Ecdsa.mont_radix_unit, `Ecdsa.mont_mul,
    `Ecdsa.mont_buffer, `Ecdsa.mont_strip, `Ecdsa.mont_to, `Ecdsa.mont_from,
    `Ecdsa.mont_product, `Ecdsa.mont_table, `Ecdsa.mont_squares, `Ecdsa.mont_power,
    `Ecdsa.mont_inverse, `Ecdsa.P384.inverse, `Ecdsa.P384.montgomery,
    `Ecdsa.P384.widths, `Ecdsa.P384.parameters, `Ecdsa.P384.source,
    `Ecdsa.P384.inputs, `Ecdsa.P384.digest, `Ecdsa.P384.projective]
  let count ← LeanCrypto.audit [`Ecdsa] required
  IO.println s!"{required.length} ECDSA theorems required, {count} declarations audited"

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let modules := #[`Ecdsa.P384, `LeanCrypto.Audit]
  let env ← importModules (modules.map fun name => { module := name }) {}
  audit.toIO' { fileName := "Ecdsa/Audit.lean", fileMap := default } { env }
