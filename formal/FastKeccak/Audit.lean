import LeanCrypto.Audit

open Lean

private def audit : CoreM Unit := do
  let required : List Name := [
    `FastKeccak.immediates, `FastKeccak.identity_rotation, `FastKeccak.constants,
    `FastKeccak.rotations, `FastKeccak.schedule, `FastKeccak.lane_order, `FastKeccak.fused, `FastKeccak.run_project,
    `FastKeccak.permute, `FastKeccak.padding, `FastKeccak.transpose_project,
    `FastKeccak.high_clear, `FastKeccak.final_or, `FastKeccak.load_eq, `FastKeccak.store_project,
    `FastKeccak.short_input, `FastKeccak.feature_guard, `FastKeccak.widths,
    `FastKeccak.portable_tables, `FastKeccak.fallback_tables,
    `FastKeccak.pack_project, `FastKeccak.group_bound, `FastKeccak.portable_correct,
    `FastKeccak.fallback_correct, `FastKeccak.node_prefix,
    `Batching.Constants.round_constants_eq, `Batching.Constants.rotation_offsets_eq,
    `FastKeccak.dispatch_correct, `FastKeccak.bounds, `Batching.Constants.rustRotate_eq]
  let count ← LeanCrypto.audit [`FastKeccak, `Batching.Constants, `Batching.KeccakModel] required
  IO.println s!"audited {count} four-lane Keccak declarations"

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let modules := #[`FastKeccak.Contracts, `LeanCrypto.Audit]
  let env ← importModules (modules.map fun name => { module := name }) {}
  audit.toIO' { fileName := "FastKeccak/Audit.lean", fileMap := default } { env }
