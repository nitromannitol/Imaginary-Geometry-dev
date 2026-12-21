import IGBlueprint.S76Limit
open Lean Elab Command
#eval show CommandElabM Unit from do
  let env ← getEnv
  let mods := [`IGBlueprint.S76Quantum, `IGBlueprint.S76Welding, `IGBlueprint.S76Limit]
  let mut rows : Array String := #[]
  for i in [0:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    unless mods.contains m do continue
    for n in env.header.moduleData[i]!.constNames do
      let some ci := env.find? n | continue
      let (kind, v) := match ci with
        | .defnInfo d => ("def", toString d.value.hash)
        | .thmInfo _ => ("thm", "-")
        | .axiomInfo _ => ("AXIOM", "-")
        | .opaqueInfo d => ("opaque", toString d.value.hash)
        | .inductInfo _ => ("induct", "-")
        | .ctorInfo _ => ("ctor", "-")
        | .recInfo _ => ("rec", "-")
        | .quotInfo _ => ("quot", "-")
      rows := rows.push s!"C {n} {kind} {ci.type.hash} {v}"
  IO.println ("\n".intercalate (rows.qsort (· < ·)).toList)
