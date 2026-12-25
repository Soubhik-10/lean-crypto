import LeanCrypto.Audit

open Lean

private def audit : CoreM Unit := do
  let required : List Name := [
    `FastKeccak.immediates, `FastKeccak.identity_rotation, `FastKeccak.constants,
    `FastKeccak.rotations, `FastKeccak.schedule, `FastKeccak.lane_order, `FastKeccak.fused, `FastKeccak.run_project,
    `FastKeccak.permute, `FastKeccak.padding, `FastKeccak.transpose_project,
    `FastKeccak.high_clear, `FastKeccak.final_or, `FastKeccak.load_eq, `FastKeccak.store_project,
    `FastKeccak.short_input, `FastKeccak.feature_guard, `FastKeccak.fallback_index,
    `FastKeccak.dispatch_correct, `FastKeccak.bounds, `Batching.Constants.rustRotate_eq]
  let count ← LeanCrypto.audit [`FastKeccak, `Batching.Constants, `Batching.KeccakModel] required
  IO.println s!"audited {count} four-lane Keccak declarations"

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let modules := #[`FastKeccak.Contracts, `LeanCrypto.Audit]
  let env ← importModules (modules.map fun name => { module := name }) {}
  audit.toIO' { fileName := "FastKeccak/Audit.lean", fileMap := default } { env }
