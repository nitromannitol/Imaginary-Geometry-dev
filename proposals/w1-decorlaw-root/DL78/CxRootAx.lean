import DL78.CxRoot

#print axioms IGBlueprint.E3.cx_before
#print axioms IGBlueprint.E3.cx_rest
#print axioms IGBlueprint.E3.cross_exists_of_parts
#check @IGBlueprint.E3.cross_exists_of_parts

open Lean Elab Command in
run_cmd do
  let ms := (← getEnv).header.moduleNames.toList.filter fun m => m.getRoot == `DL78
  logInfo m!"DL78 modules under the root: {ms}"
