import IGBlueprint.Lib.N14_1CommonObservation
#print axioms IGBlueprint.Lib.N14_1.exists_common_observation
open Lean in
run_cmd do
  let env ← Lean.getEnv
  let ns := env.allImportedModuleNames
  if ns.contains `IGBlueprint.S05 then
    throwError "unexpected frozen S05 dependency"
  if ns.any (fun n => n.toString.startsWith "IGBlueprint." && n != `IGBlueprint.Lib.N14_1CommonObservation) then
    throwError "unexpected project dependency"
  logInfo m!"compiled common-observation closure: {ns.size} modules, no S05 or other IGBlueprint dependency"
