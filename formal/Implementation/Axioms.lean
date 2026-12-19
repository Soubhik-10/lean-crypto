import Implementation
import LeanCrypto.Audit

open Lean

-- Require the documented public theorems individually: generated helper lemmas
-- cannot stand in for a missing proof. Kernel checking remains enabled separately.
private def audit : CoreM Unit := do
  let required := [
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
    `Implementation.Shake256.shake_length,
    `Implementation.Shake256.read_length,
    `Implementation.Shake256.read_cursor,
    `Implementation.Shake256.read_expandKey,
    `Implementation.Shake256.read_secret]
  let count ← LeanCrypto.audit [`Implementation, `LeanCrypto] required
  IO.println s!"audited {count} implementation and shared declarations"

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Implementation }] {}
  audit.toIO' { fileName := "Implementation/Axioms.lean", fileMap := default } { env }
