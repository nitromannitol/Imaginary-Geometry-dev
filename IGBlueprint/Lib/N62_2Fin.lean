import IGBlueprint.Lib.Stm62_2
import IGBlueprint.S25Interior
import IGBlueprint.Lib.N62_1Fin
import IGBlueprint.Lib.N62_2FinAsm
import IGBlueprint.Lib.N62_2FinEnd
import IGBlueprint.Lib.N62_2FinIdx
import IGBlueprint.Lib.N62_2FinLnd

/-!
# Node 62.2

The assembly of the steps, from 62.1 (the existence of a mark at a regular arrival) and 25.6 (through 43.2: the ray of a level field
does not end at the pole). Node 27.6 is not used.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N62_2Fin

/-- **Node 62.2.** -/
theorem n62_2 : IGBlueprint.Lib.Stm.n62_2 :=
  n62_2_of_steps N62_1Fin.statement @IGBlueprint.n25_6 landStep endStep indexStep

end IGBlueprint.Lib.N62_2Fin
