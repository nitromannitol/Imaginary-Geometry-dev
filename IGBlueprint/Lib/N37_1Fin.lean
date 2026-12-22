import IGBlueprint.Lib.Stm37_1
import IGBlueprint.Lib.N37_1FinPass
import IGBlueprint.Lib.N37_1FinEsc
import IGBlueprint.Lib.N37_1FinCount
import IGBlueprint.Lib.N37_1FinGood
import IGBlueprint.Lib.N37_1FinAsm

/-! # Node 37.1: proper escape of an ordinary conical source

All steps of the assembly in `N37_1FinAsm` are proved; this file puts them together. The open node 32.3 is not used. -/

namespace IGBlueprint.Lib.N37_1Fin

/-- **Node 37.1**, exactly as stated. -/
theorem n37_1 : IGBlueprint.Lib.Stm.n37_1 :=
  n37_1_of_steps passStep returnStep escapeStep countStep goodStep

end IGBlueprint.Lib.N37_1Fin
