import LeanCrypto.Audit

open Lean

private def audit : CoreM Unit := do
  let required : List Name := [
    `Facade.schemes, `Facade.uncompressed, `Facade.busy, `Facade.forwarded,
    `Facade.failed, `Facade.successive, `Facade.verdict, `Facade.roundtrip]
  let count ← LeanCrypto.audit [`Facade] required
  IO.println s!"{required.length} facade theorems required, {count} declarations audited"

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let modules := #[`Facade.Contracts, `LeanCrypto.Audit]
  let env ← importModules (modules.map fun name => { module := name }) {}
  audit.toIO' { fileName := "Facade/Audit.lean", fileMap := default } { env }
