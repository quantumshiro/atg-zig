import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-! Check transitive axioms of the theorems in every imported OAI and
AtgCheck module and in the current generated file. -/
open Lean Elab Command

private def auditProof (name : Name) : CommandElabM Unit := do
  let axioms ← collectAxioms name
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for ax in axioms do
    if !allowed.contains ax then
      throwError "Unexpected axiom {ax} in {name}"

elab "#audit_atg" : command => do
  let env ← getEnv
  let mut upstream : Nat := 0
  let mut added : Nat := 0
  let mut generated : Nat := 0
  for mod in env.header.modules, data in env.header.moduleData do
    let oai := (`OAI).isPrefixOf mod.module
    if oai || (`AtgCheck).isPrefixOf mod.module then
      for c in data.constants do
        if c.isTheorem then
          auditProof c.name
          if oai then upstream := upstream + 1 else added := added + 1
  for (name, c) in env.constants.map₂ do
    if c.isTheorem then
      auditProof name
      generated := generated + 1
  if upstream == 0 || added == 0 || generated == 0 then
    throwError "Missing proof declarations for the ATG audit"
  logInfo m!"Axiom audit passed. Theorem constants including auxiliaries: OpenAI {upstream}, AtgCheck {added}, cases {generated}."
