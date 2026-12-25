import LeanCrypto.Audit

open Lean

private def audit : CoreM Unit := do
  let required : List Name := [
    `LeanCrypto.parse_iff, `LeanCrypto.parse_wrong_length,
    `LeanCrypto.chunks_flatten, `LeanCrypto.OrderedPrefix.replace_next,
    `LeanCrypto.BigEndian.bigEndian_toNat, `LeanCrypto.BigEndian.toNat_bigEndian,
    `LeanCrypto.Hash.truncate_length, `LeanCrypto.Xof.read_length,
    `LeanCrypto.Xof.read_cursor, `LeanCrypto.Xof.read_eq_slice,
    `LeanCrypto.Shake.cursor, `LeanCrypto.Shake.updates, `LeanCrypto.Shake.pad_size,
    `LeanCrypto.Shake.single_block_layout, `LeanCrypto.Shake.finish_eq, `LeanCrypto.Shake.lane_blocks,
    `LeanCrypto.Shake.squeeze_order, `LeanCrypto.Shake.output_length, `LeanCrypto.Shake.stable,
    `LeanCrypto.Shake.read_bytes, `LeanCrypto.Shake.read_append, `LeanCrypto.Shake.refill,
    `LeanCrypto.Shake.seed_expansion,
    `LeanCrypto.Merkle.sibling_in_range, `LeanCrypto.Merkle.climb_path, `LeanCrypto.frame_injective,
    `LeanCrypto.Codec.read_iff, `LeanCrypto.Backend.verify_refines,
    `LeanCrypto.Backend.roundtrip,
    `Adapters.V160.digest_input, `Adapters.V160.verify_slice, `Adapters.V160.signed_verifies,
    `Adapters.MlDsa44.context_limit, `Adapters.MlDsa44.sign_failure,
    `Adapters.MlDsa44.malformed, `Adapters.MlDsa44.wrong_length, `Adapters.MlDsa44.verify_encoded, `Adapters.MlDsa44.signed_verifies,
    `Adapters.Sha2.initial_words, `Adapters.Sha2.minimal_zeros,
    `Adapters.Sha2.padding_layout, `Adapters.Sha2.final_blocks,
    `Adapters.Sha2.load_word, `Adapters.Sha2.load_block, `Adapters.Sha2.output_order,
    `Adapters.Sha2.round_constants, `Adapters.Sha2.schedule_words,
    `Adapters.Sha2.round_at, `Adapters.Sha2.feed_forward,
    `Adapters.Sha2.padded_blocks, `Adapters.Sha2.update_valid, `Adapters.Sha2.updates_valid,
    `Adapters.Sha2.incremental, `Adapters.Sha2.digest_width, `Adapters.Sha2.ecdsa_input]
  let count ← LeanCrypto.audit [`LeanCrypto, `Adapters] required
  IO.println s!"audited {count} shared and adapter declarations"

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let modules := #[`LeanCrypto, `LeanCrypto.Audit, `Adapters.MlDsa44, `Adapters.V160,
    `Adapters.Sha2Compression]
  let env ← importModules (modules.map fun name => { module := name }) {}
  audit.toIO' { fileName := "Adapters/Audit.lean", fileMap := default } { env }
