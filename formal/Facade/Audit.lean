import LeanCrypto.Audit

open Lean

private def audit : CoreM Unit := do
  let required : List Name := [
    `Facade.schemes, `Facade.uncompressed, `Facade.busy, `Facade.forwarded,
    `Facade.Signing.draws, `Facade.Signing.p384, `Facade.Signing.p521,
    `Facade.Signing.p384_encoded, `Facade.Signing.p521_encoded,
    `Ecdsa.Public.p384_verdict, `Ecdsa.Public.p521_verdict,
    `Ecdsa.Public.p384_roundtrip, `Ecdsa.Public.p521_roundtrip,
    `Facade.failed, `Facade.successive, `Facade.verdict, `Facade.roundtrip]
  let count ← LeanCrypto.audit [`Facade, `Ecdsa] required
  IO.println s!"{required.length} facade theorems required, {count} declarations audited"

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let modules := #[`Facade.Signing, `LeanCrypto.Audit]
  let env ← importModules (modules.map fun name => { module := name }) {}
  audit.toIO' { fileName := "Facade/Audit.lean", fileMap := default } { env }
