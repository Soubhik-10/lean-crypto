module

public import Lean.Util.CollectAxioms
public import Lean.CoreM

open Lean

namespace LeanCrypto

/-- Require the named contracts and check every declaration in the selected namespaces,
including private helpers. A definition of the same name cannot replace a theorem. -/
public def audit (prefixes required : List Name) : CoreM Nat := do
  let env ← getEnv
  let selected := fun name => prefixes.any (·.isPrefixOf (privateToUserName name))
  if required.isEmpty then throwError "empty required theorem inventory"
  for name in required do
    unless selected name do throwError "required theorem outside audit scope: {name}"
    let some (.thmInfo _) := env.find? name
      | throwError "required correctness theorem missing: {name}"
  let mut count := 0
  for (name, info) in env.constants do
    if selected name then
      if info.isAxiom then throwError "unexpected dependency {name}: declared assumption"
      for dep in ← collectAxioms name do
        unless [`propext, `Classical.choice, `Quot.sound].contains dep do
          throwError "unexpected dependency {dep} in {name}"
      count := count + 1
  -- Record the actual requirements, including dynamically selected variants.
  if let some path ← IO.getEnv "LEAN_COVERAGE_AUDIT" then
    let file : System.FilePath := ⟨path⟩
    unless file.isAbsolute do throwError "expected an absolute audit output path"
    IO.FS.withFile file .append fun stream => do
      for name in required do stream.putStrLn (toString name)
  return count

end LeanCrypto
