import LeanCrypto.Audit

open Lean

private def audit : CoreM Unit := do
  let required : List Name := [
    `SharedShake.parameters, `SharedShake.padding_masks, `SharedShake.permutation_tables, `SharedShake.lane_order,
    `SharedShake.Lanes.widths, `SharedShake.Lanes.rotate_eq, `SharedShake.Lanes.constants,
    `SharedShake.Lanes.schedule, `SharedShake.Lanes.rotations, `SharedShake.Lanes.round_project,
    `SharedShake.Lanes.permutation,
    `SharedShake.Lanes.little, `SharedShake.Lanes.project, `SharedShake.Lanes.contract,
    `SharedShake.Optimized.scatter, `SharedShake.Optimized.round_eq,
    `SharedShake.Optimized.permutation, `SharedShake.Optimized.split_remaining,
    `SharedShake.Optimized.putByte_eq, `SharedShake.Optimized.putWord_eq,
    `SharedShake.Optimized.absorbFast_eq, `SharedShake.Optimized.readFast_eq,
    `SharedShake.Optimized.access_bounds, `SharedShake.Optimized.read_empty,
    `SharedShake.Optimized.start_eq, `SharedShake.Optimized.both_rates,
    `SharedShake.loadLE_byte, `SharedShake.xor_byte, `SharedShake.xor_word, `SharedShake.pack_roundtrip,
    `SharedShake.packed_squeeze, `SharedShake.finalize_eq, `SharedShake.ready_pending,
    `SharedShake.absorb_eq, `SharedShake.absorb_parts, `SharedShake.read_eq, `SharedShake.stream,
    `SharedShake.refill_eq, `SharedShake.matrix_order, `SharedShake.ml_refills,
    `SharedShake.slh_node, `SharedShake.slh_parent, `SharedShake.v160_prefix, `SharedShake.v160_secrets,
    `SharedShake.read_offset, `SharedShake.Consumers.profiles, `SharedShake.Consumers.ml_seed,
    `SharedShake.Consumers.ml_message, `SharedShake.Consumers.ml_mask, `SharedShake.Consumers.ml_rows,
    `SharedShake.Consumers.ml_challenge, `SharedShake.Consumers.slh_profiles,
    `SharedShake.Consumers.slh_message, `SharedShake.Consumers.slh_compress,
    `SharedShake.Consumers.secret_params, `SharedShake.Consumers.wots_take, `SharedShake.Consumers.fors_take,
    `LeanCrypto.Shake.cursor, `LeanCrypto.Shake.finish_eq, `LeanCrypto.Shake.read_append,
    `Batching.KeccakModel.project_permute]
  let count ← LeanCrypto.audit [`SharedShake, `LeanCrypto.Shake, `Batching.KeccakModel] required
  IO.println s!"audited {count} SHAKE and permutation declarations"

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let modules := #[`SharedShake.Optimized, `SharedShake.Lanes, `SharedShake.Dsa, `LeanCrypto.Audit]
  let env ← importModules (modules.map fun name => { module := name }) {}
  audit.toIO' { fileName := "SharedShake/Audit.lean", fileMap := default } { env }
