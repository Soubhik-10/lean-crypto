import LeanCrypto.Audit

open Lean

private def audit : CoreM Unit := do
  let required : List Name := [
    `Cleanup.caller_storage, `Cleanup.release_after_wipe, `Cleanup.return_empty, `Cleanup.of_checked,
    `Cleanup.move_owner, `Cleanup.live_access, `Cleanup.unwind_checked, `Cleanup.signing_rng,
    `Cleanup.ml_dsa_unwind, `Cleanup.slh_dsa_unwind, `Cleanup.ecdsa_unwind,
    `Cleanup.shake_unwind, `Cleanup.sphincs_unwind,
    `Cleanup.sphincs_prf, `Cleanup.sphincs_input, `Cleanup.sphincs_serialized,
    `Cleanup.clone_drops_separately, `Cleanup.ml_dsa, `Cleanup.slh_dsa,
    `Cleanup.ecdsa, `Cleanup.shake, `Cleanup.sphincs]
  let count ← LeanCrypto.audit [`Cleanup] required
  IO.println s!"audited {count} cleanup declarations"

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let modules := #[`RustCleanup, `LeanCrypto.Audit]
  let env ← importModules (modules.map fun name => { module := name }) {}
  audit.toIO' { fileName := "CleanupAudit.lean", fileMap := default } { env }
