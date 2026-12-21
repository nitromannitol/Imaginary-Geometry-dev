import IGBlueprint.Lib.N5_4CorridorLaw
#print axioms IGBlueprint.Lib.N5_4.cap_cut_between
#print axioms IGBlueprint.Lib.N5_4.off_sheared_edge
#print axioms IGBlueprint.Lib.N5_4.exists_sheared_prefix
#print axioms IGBlueprint.Lib.N5_4.receiving_off_cap
#print axioms IGBlueprint.Lib.N5_4.positive_of_field_prefixes
#print axioms IGBlueprint.Lib.N5_4.common_corridor_prefixes
#print axioms IGBlueprint.Lib.N5_4.unforcedRight_of_launch41
#print axioms IGBlueprint.Lib.N5_4.n5_4_of_launch41
open Lean in
run_cmd do
  let ns := (← Lean.getEnv).allImportedModuleNames
  for n in [`IGBlueprint.Inherited, `IGBlueprint.S04Local, `IGBlueprint.S05, `IGBlueprint.CommonGate, `IGBlueprint.Lib.N15_6, `IGBlueprint.Lib.N37_3MushE] do
    if ns.contains n then throwError "unexpected late dependency {n}"
  logInfo m!"compiled full 5.4 reduction closure: {ns.size} modules"
