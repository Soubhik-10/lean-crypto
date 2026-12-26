import LeanCrypto.Audit

open Lean

private def audit : CoreM Unit := do
  let required : List Name := [
    `Cleanup.caller_storage, `Cleanup.release_after_wipe, `Cleanup.return_empty, `Cleanup.of_checked,
    `Cleanup.clone_drops_separately, `Cleanup.ml_dsa, `Cleanup.slh_dsa,
    `Cleanup.ecdsa, `Cleanup.shake, `Cleanup.sphincs]
  let count ← LeanCrypto.audit [`Cleanup] required
  IO.println s!"audited {count} cleanup declarations"

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let modules := #[`RustCleanup, `LeanCrypto.Audit]
  let env ← importModules (modules.map fun name => { module := name }) {}
  audit.toIO' { fileName := "CleanupAudit.lean", fileMap := default } { env }
