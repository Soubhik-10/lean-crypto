import LeanCrypto.Audit

open Lean

private def audit : CoreM Unit := do
  let required : List Name := [
    `Adapters.Sha2.initial_words, `Adapters.Sha2.round_constants, `Adapters.Sha2.load_word,
    `Adapters.Sha2.schedule_words, `Adapters.Sha2.round_at, `Adapters.Sha2.feed_forward,
    `Adapters.Sha2.minimal_zeros, `Adapters.Sha2.padding_layout, `Adapters.Sha2.final_blocks,
    `Adapters.Sha2.output_order, `Adapters.Sha2.padded_blocks,
    `NativeSha2.constants_eq, `NativeSha2.step_eq, `NativeSha2.wrapping,
    `NativeSha2.read_block, `NativeSha2.schedule_eq, `NativeSha2.loop_eq, `NativeSha2.compress_eq,
    `NativeSha2.start_eq, `NativeSha2.refill, `NativeSha2.update_valid, `NativeSha2.updates_valid,
    `NativeSha2.last_blocks, `NativeSha2.write_eq, `NativeSha2.output_length, `NativeSha2.finish_eq,
    `NativeSha2.hash_eq, `NativeSha2.incremental, `NativeSha2.prehash, `NativeSha2.message,
    `NativeSha2.block_size, `NativeSha2.Hmac.associations, `NativeSha2.Hmac.mac_eq,
    `NativeSha2.Hmac.change_eq, `NativeSha2.Hmac.refresh_eq, `NativeSha2.Hmac.fill_eq,
    `NativeSha2.Hmac.draw_eq, `NativeSha2.Hmac.trace_eq, `NativeSha2.Hmac.initial_eq,
    `NativeSha2.Hmac.request_eq, `NativeSha2.Hmac.failure, `NativeSha2.Hmac.message_eq,
    `Ecdsa.Nonce.hmac_eq, `Ecdsa.Nonce.fill_blocks, `Ecdsa.Nonce.guards, `Ecdsa.Nonce.hedged]
  let count ← LeanCrypto.audit [`LeanCrypto, `Adapters.Sha2, `NativeSha2, `Ecdsa.Nonce] required
  IO.println s!"audited {count} SHA-2 declarations and dependencies"

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let modules := #[`LeanCrypto.Audit, `NativeSha2.Hmac]
  let env ← importModules (modules.map fun name => { module := name }) {}
  audit.toIO' { fileName := "NativeSha2/Audit.lean", fileMap := default } { env }
