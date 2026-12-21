import IGBlueprint.GateLines
open Lean in
run_cmd do
  let env ← Lean.getEnv
  let mut lines := #[]
  for i in [:env.header.modules.size] do
    let n := env.header.modules[i]!.module
    let deps := env.header.moduleData[i]!.imports.map (·.module.toString)
    lines := lines.push (n.toString ++ " " ++ String.intercalate " " deps.toList)
  IO.FS.writeFile "../../board2/w2/BankParserFinalGraph.txt" (String.intercalate "\n" lines.toList)
open Lean in
run_cmd do
  let env ← Lean.getEnv
  let ns := env.allImportedModuleNames
  for n in [`Mathlib.Tactic.Ring.NamePolyVars, `Mathlib.Tactic.Ring.NamePowerVars, `IGBlueprint.Lib.MathlibAll] do
    if ns.contains n then throwError m!"unexpected parser dependency {n}"
  logInfo m!"compiled GateLines closure: {ns.size} modules; neither reserved-token parser nor MathlibAll imported"
def over := True
