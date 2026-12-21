import IGBlueprint.GateLines
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let mods := env.header.modules
  let data := env.header.moduleData
  let mut bad : Std.HashMap Name (Array Name) := {}
  for i in [:mods.size] do
    let m := mods[i]!.module
    if m.toString.endsWith "NamePolyVars" || m.toString.endsWith "NamePowerVars" then
      logInfo m!"Actual parser import: {m}"
      bad := bad.insert m #[m]
    else
      for imp in data[i]!.imports do
        if let some p := bad.get? imp.module then
          bad := bad.insert m (#[m] ++ p)
          break
  for imp in env.header.imports do
    if let some p := bad.get? imp.module then
      logInfo m!"Import path: {p}"
  for i in [:mods.size] do
    let m := mods[i]!.module
    if m.toString.startsWith "IGBlueprint." then
      for imp in data[i]!.imports do
        if !imp.module.toString.startsWith "IGBlueprint." && bad.contains imp.module then
          logInfo m!"Project edge: {m} -> {imp.module}"
  logInfo m!"Modules {mods.size}, parser reverse closure {bad.size}"

