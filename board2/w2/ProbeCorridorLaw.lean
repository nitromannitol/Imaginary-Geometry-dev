import IGBlueprint.Lib.N5_4CorridorLaw
#print axioms IGBlueprint.Lib.N5_4.common_corridor_prefixes
#print axioms IGBlueprint.Lib.N5_4.unforcedRight_of_launch41
#print axioms IGBlueprint.Lib.N5_4.n5_4_of_launch41
open Lean in
run_cmd do
  let ns := (← Lean.getEnv).allImportedModuleNames
  if ns.contains `IGBlueprint.S05 then
    throwError "unexpected frozen S05 dependency"
  logInfo m!"compiled 5.4 conditional proof graph: {ns.size} modules, no S05 dependency"
