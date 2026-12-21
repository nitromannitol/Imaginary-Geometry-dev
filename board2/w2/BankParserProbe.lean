import IGBlueprint.GateLines
open Lean in
run_cmd do
  let env ← Lean.getEnv
  for n in env.allImportedModuleNames do
    if n.toString.endsWith "NamePolyVars" || n.toString.endsWith "NamePowerVars" || n.toString.endsWith "MathlibAll" then
      Lean.logInfo m!"parser dependency: {n}"
  Lean.logInfo m!"total imported modules: {env.allImportedModuleNames.size}"
def over := True
