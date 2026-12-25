import LeanCrypto.Audit

open Lean

private def audit (variants : List String) : CoreM Unit := do
  let mut required := variants.flatMap fun v =>
    [Name.str (Name.str `Dsa.Native v) "parameters",
     Name.str (Name.str `Dsa.Native v) "core"]
  if variants.any (·.startsWith "Ml") then
    required := required ++ [
      `Dsa.Native.MlLink.error_preserves_output,
      `Dsa.Native.MlLink.canonical_reduces, `Dsa.Native.MlLink.center_correct,
      `Dsa.Native.MlLink.add_correct, `Dsa.Native.MlLink.mul_correct, `Dsa.Native.MlLink.divide44, `Dsa.Native.MlLink.divide65,
      `Dsa.Ml.Arithmetic.reduceFold_correct,
      `Dsa.Native.MlWire.word_append, `Dsa.Native.MlWire.word_read,
      `Dsa.Native.MlWire.buffer_budget, `Dsa.Native.MlWire.pack_loop,
      `Dsa.Native.MlWire.pack_aligned, `Dsa.Native.MlWire.unpack_loop,
      `Dsa.Native.MlWire.polynomial_roundtrip, `Dsa.Native.MlWire.norm_check,
      `Dsa.Native.MlWire.response_decode,
      `Dsa.Native.MlHints.increasing_iff, `Dsa.Native.MlHints.parse_iff,
      `Dsa.Native.MlHints.canonical_payload]
  if variants.any (·.startsWith "Slh") then
    required := required ++ [
      `Dsa.Native.SlhLink.step_append, `Dsa.Native.SlhLink.index_word, `Dsa.Native.SlhLink.mask_mod,
      `Dsa.Native.Slh.Address.size, `Dsa.Native.Slh.Address.injective,
      `Dsa.Native.Slh.fors_read_bound, `Dsa.Native.Slh.fors_block,
      `Dsa.Native.Slh.checksum_bound, `Dsa.Native.Slh.digits_spec,
      `Dsa.Native.Slh.Wots.walk_split, `Dsa.Native.Slh.Wots.recover_sign,
      `Dsa.Native.Slh.Tree.build, `Dsa.Native.Slh.Tree.build_climb,
      `Dsa.Native.Slh.Fors.recover, `Dsa.Native.Slh.Hypertree.recover,
      `Dsa.Native.Slh.roundtrip]
  let count ← LeanCrypto.audit [`Dsa.Native, `Dsa.Ml.Arithmetic, `LeanCrypto] required
  IO.println s!"{variants}: {required.length} required native theorems, {count} declarations audited"

def main (variants : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let modules := `LeanCrypto.Audit :: variants.map (Name.str `Dsa.Native)
  let env ← importModules (modules.toArray.map fun name => { module := name }) {}
  (audit variants).toIO' { fileName := "Dsa/Native/Audit.lean", fileMap := default } { env }
