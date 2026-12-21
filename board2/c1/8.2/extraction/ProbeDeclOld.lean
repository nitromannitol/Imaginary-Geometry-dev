-- C1 extraction check, OLD side: run in the probe phase against the oleans built from the original sources.
-- Same pattern as lead/q012-local-opening/DeclarationDump.lean; module list edited per side.
import IGBlueprint.Lib.N15_6Q
import IGBlueprint.Lib.N6_6Pocket
open Lean Elab Command
#eval show CommandElabM Unit from do
  let env ← getEnv
  let mods := [`IGBlueprint.Lib.N15_6Q, `IGBlueprint.Lib.N6_6Pocket, `IGBlueprint.Lib.N15_6Cut,
    `IGBlueprint.Lib.N6_6PocketSpec]
  for i in [0:env.header.moduleNames.size] do
    unless mods.contains env.header.moduleNames[i]! do continue
    for n in env.header.moduleData[i]!.constNames do
      let some ci := env.find? n | continue
      let (kind, v) := match ci with
        | .defnInfo d => ("def", toString d.value.hash)
        | .thmInfo d => ("thm", toString d.value.hash)
        | .axiomInfo _ => ("AXIOM", "-")
        | .opaqueInfo d => ("opaque", toString d.value.hash)
        | _ => ("other", "-")
      IO.println s!"C {n} {kind} {ci.type.hash} {v} OWNER {env.header.moduleNames[i]!}"
