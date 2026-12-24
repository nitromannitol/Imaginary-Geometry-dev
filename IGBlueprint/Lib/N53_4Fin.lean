import IGBlueprint.Lib.N53_4FinAsm
import IGBlueprint.Lib.N53_4FinOwn
import IGBlueprint.Lib.N53_4FinNea
import IGBlueprint.Lib.N53_4FinVwD
import IGBlueprint.Lib.N53_4FinMrk
import IGBlueprint.Lib.N53_4FinMbl
import IGBlueprint.Lib.N53_4FinVal
import IGBlueprint.Lib.N53_4FinEnd

/-!
# Node 53.4: conical entrance below eight

The node from 34.2 and the corrected forms of 53.1 and 53.3.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N53_4Fin

/-- **Node 53.4** from its open inputs. -/
theorem n53_4_of (h34 : N34_5Fin.Open34_2) (h1 : N53_1Fin.Corrected) (h3 : N53_3Fin.Corrected) : Shared53_4 :=
  n53_4_of_steps h34 h1 h3 chordStep nearStep viewStep markStep measStep srvStep endStep

end IGBlueprint.Lib.N53_4Fin
