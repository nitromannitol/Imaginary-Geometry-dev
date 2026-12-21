import IGBlueprint.Lib.N5_4CapAgreement
import IGBlueprint.Lib.N5_4CommonFields
#print axioms IGBlueprint.Lib.N5_4.fieldGraph_graphPath
#print axioms IGBlueprint.Lib.N5_4.hasLawOn_graphPath
#print axioms IGBlueprint.Lib.N5_4.graph_agreement_field
#print axioms IGBlueprint.Lib.N5_4.segment_trace_closed
#print axioms IGBlueprint.Lib.N5_4.segment_map_embed
#print axioms IGBlueprint.Lib.N5_4.ae_graph_geom
#print axioms IGBlueprint.Lib.N5_4.ae_mapped_cap_prefix
#print axioms IGBlueprint.Lib.N5_4.common_corridor_fields
open Lean in
run_cmd do
  let ns := (← Lean.getEnv).allImportedModuleNames
  for n in [`IGBlueprint.Inherited, `IGBlueprint.S04Local, `IGBlueprint.S05, `IGBlueprint.CommonGate, `IGBlueprint.Lib.N15_6] do
    if ns.contains n then throwError "unexpected late dependency {n}"
  logInfo m!"compiled 5.4 cap and common field closure: {ns.size} modules"
