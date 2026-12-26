import LeanCrypto.Audit

open Lean

private def audit : CoreM Unit := do
  let required : List Name := [
    `Batching.Bytes.word_at, `Batching.Bytes.word_bit, `Batching.Bytes.word_xor,
    `Batching.Bytes.block_eq, `Batching.Bytes.block_marker, `Batching.Bytes.staged_eq,
    `Batching.Bytes.output_eq, `Batching.KeccakModel.scalar_rounds,
    `KeccakStream.parameters, `KeccakStream.round_eq, `KeccakStream.permute_eq,
    `KeccakStream.chunks, `KeccakStream.chunks_bounds, `KeccakStream.last_block, `KeccakStream.scalar,
    `KeccakStream.asm_bytes, `KeccakStream.asm_last, `KeccakStream.asm_eq]
  let count ← LeanCrypto.audit [`KeccakStream, `Batching.Bytes, `Batching.KeccakModel] required
  IO.println s!"{required.length} Keccak stream theorems required, {count} declarations audited"

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let modules := #[`KeccakStream.Contracts, `LeanCrypto.Audit]
  let env ← importModules (modules.map fun name => { module := name }) {}
  audit.toIO' { fileName := "KeccakStream/Audit.lean", fileMap := default } { env }
