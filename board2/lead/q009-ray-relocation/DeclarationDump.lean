import IGBlueprint.S22
import IGBlueprint.Gauges
open Lean Elab Command
#eval show CommandElabM Unit from do
  let env ← getEnv
  let mods := [`IGBlueprint.S22, `IGBlueprint.S22Data, `IGBlueprint.Gauges]
  let mut rows : Array (String × String) := #[]
  let mut owners : Array String := #[]
  for i in [0:env.header.moduleNames.size] do
    unless mods.contains env.header.moduleNames[i]! do continue
    for n in env.header.moduleData[i]!.constNames do
      let some ci := env.find? n | continue
      let (kind, v, fullValue) := match ci with
        | .defnInfo d => ("def", toString d.value.hash, reprStr d.value)
        | .thmInfo _ => ("thm", "-", "-")
        | .axiomInfo _ => ("AXIOM", "-", "-")
        | .opaqueInfo d => ("opaque", toString d.value.hash, reprStr d.value)
        | .inductInfo _ => ("induct", "-", "-")
        | .ctorInfo _ => ("ctor", "-", "-")
        | .recInfo _ => ("rec", "-", "-")
        | .quotInfo _ => ("quot", "-", "-")
      let row := s!"C {n} {kind} {ci.type.hash} {v}"
      rows := rows.push (row, reprStr ci.type ++ "\n" ++ fullValue)
      owners := owners.push s!"OWNER {env.header.moduleNames[i]!} {row}"
  for (row, val) in rows.qsort (fun a b => a.1 < b.1) do
    IO.println row
    IO.println val
  for line in owners.qsort (· < ·) do
    IO.println line
