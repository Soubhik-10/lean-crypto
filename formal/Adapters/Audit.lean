import LeanCrypto.Audit

open Lean

private def audit : CoreM Unit := do
  let required : List Name := [
    `LeanCrypto.parse_iff, `LeanCrypto.parse_wrong_length,
    `LeanCrypto.chunks_flatten, `LeanCrypto.OrderedPrefix.replace_next,
    `LeanCrypto.BigEndian.bigEndian_toNat, `LeanCrypto.BigEndian.toNat_bigEndian,
    `LeanCrypto.Hash.truncate_length, `LeanCrypto.Xof.read_length,
    `LeanCrypto.Xof.read_cursor, `LeanCrypto.Xof.read_eq_slice,
    `LeanCrypto.Merkle.sibling_in_range, `LeanCrypto.Merkle.climb_path, `LeanCrypto.frame_injective,
    `LeanCrypto.Codec.read_iff, `LeanCrypto.Backend.verify_refines,
    `LeanCrypto.Backend.roundtrip,
    `Adapters.V160.digest_input, `Adapters.V160.verify_slice, `Adapters.V160.signed_verifies,
    `Adapters.MlDsa44.context_limit, `Adapters.MlDsa44.sign_failure,
    `Adapters.MlDsa44.malformed, `Adapters.MlDsa44.wrong_length, `Adapters.MlDsa44.verify_encoded, `Adapters.MlDsa44.signed_verifies]
  let count ← LeanCrypto.audit [`LeanCrypto, `Adapters] required
  IO.println s!"audited {count} shared and adapter declarations"

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let modules := #[`LeanCrypto, `LeanCrypto.Audit, `Adapters.MlDsa44, `Adapters.V160]
  let env ← importModules (modules.map fun name => { module := name }) {}
  audit.toIO' { fileName := "Adapters/Audit.lean", fileMap := default } { env }
