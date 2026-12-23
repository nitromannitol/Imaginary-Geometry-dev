import IGBlueprint.Lib.N62_6FinWen
import IGBlueprint.Lib.N62_6FinQEEnd
import IGBlueprint.Lib.N62_6FinQRf
import IGBlueprint.Lib.N62_6FinQC
import IGBlueprint.Lib.N62_6FinAsmC

/-!
# Node 62.6: a boundary graph through a return

`n62_6_of`: the statement of the node (`Goal62_6`), from 62.4. The node 62.4 is proved in the other repository; it is the only
hypothesis. The nodes 62.1, 62.2, 62.5, 62.7 and 62.8 are used as theorems.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N62_6Fin

/-- **Node 62.6**, from node 62.4. -/
theorem n62_6_of (h62_4 : Open62_4) : Goal62_6 :=
  assemblyX h62_4 (fun _ hk => westStepX hk) (fun _ hk => eastStepX hk) mirrorStep copiesStep

end IGBlueprint.Lib.N62_6Fin
