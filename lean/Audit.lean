import GLZ
import Lean.Util.CollectAxioms

/-! Reject project axioms and nonstandard transitive dependencies of project theorems. -/
open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut checked : Nat := 0
  for (name, info) in env.constants.toList do
    if (`GLZ).isPrefixOf (privateToUserName name) then
      if let .axiomInfo _ := info then throwError "Project axiom {name}"
      if info.isTheorem then
        for ax in ← collectAxioms name do
          unless allowed.contains ax do throwError "{name} depends on {ax}"
        checked := checked + 1
  unless checked > 0 do throwError "No GLZ theorems were found"
  logInfo m!"Checked {checked} GLZ theorems against the standard-axiom allowlist."
