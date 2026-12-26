import LeanCrypto.Audit

open Lean

private def required (variants : List String) : List Name := Id.run do
  let mut names := [`LeanCrypto.parse_iff, `LeanCrypto.Codec.read_iff, `LeanCrypto.frame_injective,
    `LeanCrypto.Backend.roundtrip, `Dsa.digest_input, `Dsa.trait_roundtrip]
  if variants.any (·.startsWith "Ml") then
    names := names ++ [
      `Dsa.Ml.Wrapper.packing_shape, `Dsa.Ml.Wrapper.callback_order, `Dsa.Ml.Wrapper.pack_refines,
      `Dsa.Ml.Wrapper.unpack_refines, `Dsa.Ml.Wrapper.packed_polynomial, `Dsa.Ml.Wrapper.admissible_iff,
      `Dsa.Ml.Wrapper.response_refines, `Dsa.Ml.Wrapper.rounding_words, `Dsa.Ml.Wrapper.prepared_public,
      `Dsa.Ml.Wrapper.seed_split, `Dsa.Ml.Wrapper.power2round, `Dsa.Ml.Wrapper.prepared_row,
      `Dsa.Ml.Wrapper.layout44, `Dsa.Ml.Wrapper.layout65, `Dsa.Ml.Wrapper.nonce_budget,
      `Dsa.Ml.Wrapper.message_frame, `Dsa.Ml.Wrapper.prepared, `Dsa.Ml.Wrapper.import_refines,
      `Dsa.Ml.Wrapper.exact_import, `Dsa.Ml.Wrapper.rejected, `Dsa.Ml.Wrapper.rng_failure,
      `Dsa.Ml.Wrapper.forwarded, `Dsa.Ml.Wrapper.deterministic_into, `Dsa.Ml.Wrapper.randomized_into,
      `Dsa.Ml.Wrapper.owned_refines, `Dsa.Ml.Wrapper.verify_rejects, `Dsa.Ml.Wrapper.verify_refines,
      `Dsa.Ml.Wrapper.generated_roundtrip, `Dsa.Ml.Wrapper.response_fits,
      `Dsa.Ml.Wrapper.hint_widths, `Dsa.Ml.Wrapper.invalid_hints, `Dsa.Ml.Wrapper.invalid_norm,
      `Dsa.Ml.Wrapper.Signing.high_encoding, `Dsa.Ml.Wrapper.Signing.nonce_exact,
      `Dsa.Ml.Wrapper.Signing.weight_eq, `Dsa.Ml.Wrapper.Signing.canonical,
      `Dsa.Ml.Wrapper.Signing.boundaries, `Dsa.Ml.Wrapper.Signing.accumulated,
      `Dsa.Ml.Wrapper.Signing.tests, `Dsa.Ml.Wrapper.Signing.writer,
      `Dsa.Ml.Wrapper.Signing.first, `Dsa.Ml.Wrapper.Signing.loop_eq, `Dsa.Ml.Wrapper.Signing.exhaustion,
      `Dsa.Ml.Wrapper.Signing.last, `Dsa.Ml.Wrapper.Signing.last_profiles,
      `Dsa.Ml.Wrapper.Signing.refinement, `Dsa.Ml.Wrapper.Signing.contract,
      `Dsa.Ml.prepared_import, `Dsa.Ml.import_exact, `Dsa.Ml.key_wrong_length,
      `Dsa.Ml.malformed, `Dsa.Ml.decode_failure, `Dsa.Ml.wrong_length, `Dsa.Ml.context_limit,
      `Dsa.Ml.sign_failure, `Dsa.Ml.rng_failure, `Dsa.Ml.randomized_failure,
      `Dsa.Ml.signed_iff, `Dsa.Ml.randomized_iff, `Dsa.Ml.verify_valid, `Dsa.Ml.verify_imported,
      `Dsa.Ml.signed_verifies, `Dsa.Ml.randomized_verifies, `Dsa.Ml.export_roundtrip,
      `Dsa.Ml.try_from_refines, `Dsa.Ml.sign_refines, `Dsa.Ml.randomized_refines, `Dsa.Ml.verify_refines]
  if variants.any (·.startsWith "Slh") then
    names := names ++ [
      `Dsa.Slh.generated_key, `Dsa.Slh.debug_redacted, `Dsa.Slh.generated_valid,
      `Dsa.Slh.imported_secret, `Dsa.Slh.imported_public, `Dsa.Slh.imports, `Dsa.Slh.import_widths,
      `Dsa.Slh.try_from_bytes, `Dsa.Slh.try_from_error, `Dsa.Slh.deterministic_call,
      `Dsa.Slh.randomized_call, `Dsa.Slh.context_limit, `Dsa.Slh.rng_length,
      `Dsa.Slh.rng_failure, `Dsa.Slh.deterministic_input, `Dsa.Slh.sign_failure,
      `Dsa.Slh.randomized_input, `Dsa.Slh.randomized_failure, `Dsa.Slh.malformed,
      `Dsa.Slh.wrong_length, `Dsa.Slh.verify_refines, `Dsa.Slh.verify_encoded, `Dsa.Slh.encoded_verifies,
      `Dsa.Slh.signed_verifies, `Dsa.Slh.randomized_verifies, `Dsa.Slh.generated_roundtrip]
  for v in variants do
    for thm in ["layout", "reject_other", "roundtrip", "traits", "signer_verifies"] do
      names := Name.str (Name.str `Dsa v) thm :: names
  return names

private def audit (variants : List String) : CoreM Unit := do
  let contracts := required variants
  let count ← LeanCrypto.audit [`LeanCrypto, `Dsa] contracts
  IO.println s!"{variants}: {contracts.length} required theorems, {count} declarations audited"

def main (variants : List String) : IO Unit := do
  if variants.isEmpty then throw (IO.userError "no DSA variants")
  initSearchPath (← findSysroot)
  let wrapper := if variants.any (·.startsWith "Ml") then [`Dsa.MlSigning] else []
  let modules := `LeanCrypto.Audit :: wrapper ++ variants.map (Name.str `Dsa)
  let env ← importModules (modules.toArray.map fun name => { module := name }) {}
  (audit variants).toIO' { fileName := "Dsa/Audit.lean", fileMap := default } { env }
