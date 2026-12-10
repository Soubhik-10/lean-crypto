import Lean.CoreM
import Lean.Util.CollectAxioms
import Lean.Util.Path

open Lean

-- Check the required end theorems, including all their transitive dependencies.
private def checkTheorems : CoreM Unit := do
  let env ← getEnv
  for name in #[`LeanVM.knowledgeSoundness_holds_vcv, `LeanVM.completeness_holds_vcv] do
    let some info := env.find? name
      | throwError "missing required verifier theorem {name}"
    unless info.isTheorem do
      throwError "required declaration is not a theorem: {name}"
    let dependencies ← collectAxioms name
    for dependency in dependencies do
      unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
        throwError "unexpected dependency {dependency} in {name}"
    IO.println s!"checked {name}: {dependencies}"

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `LeanVM.Protocol.KnowledgeSoundness },
    { module := `LeanVM.Protocol.EndToEnd.Complete.Rpm }] {}
  checkTheorems.toIO' { fileName := "Verifier/Axioms.lean", fileMap := default } { env }
