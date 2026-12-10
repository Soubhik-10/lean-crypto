import Implementation
import Lean.Util.CollectAxioms
import Lean.CoreM

open Lean

-- Require the documented public theorems individually: generated helper lemmas
-- cannot stand in for a missing proof. Kernel checking remains enabled separately.
private def audit : CoreM Unit := do
  let env ← getEnv
  let required : Array Name := #[
    `Implementation.sequenceFin_id,
    `Implementation.indexBefore_eq,
    `Implementation.layer_indices,
    `Implementation.scheduledEnds_eq_walkChain,
    `Implementation.scheduledEnds_eq_recoverChain,
    `Implementation.digits_eq,
    `Implementation.messageDigest_eq,
    `Implementation.search_none_iff,
    `Implementation.search_some_spec,
    `Implementation.search_counter_no_wrap,
    `Implementation.search_eq_wotsCounter,
    `Implementation.wotsSignWithLimit_default,
    `Implementation.Shake256.take_shake256,
    `Implementation.Shake256.read_eq_slice,
    `Implementation.Shake256.read_length,
    `Implementation.Shake256.read_expandKey,
    `Implementation.Shake256.read_secret]
  for name in required do
    let some info := env.find? name
      | throwError "missing required implementation theorem {name}"
    unless info.isTheorem do
      throwError "required implementation declaration is not a theorem: {name}"
  -- Keep checking every theorem, including all generated helpers and future additions.
  for (name, info) in env.constants.toList do
    if (`Implementation).isPrefixOf name && info.isTheorem then
      let dependencies ← collectAxioms name
      for dependency in dependencies do
        unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
          throwError "unexpected dependency {dependency} in {name}"
      IO.println s!"checked {name}: {dependencies}"

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Implementation }] {}
  audit.toIO' { fileName := "Implementation/Axioms.lean", fileMap := default } { env }
