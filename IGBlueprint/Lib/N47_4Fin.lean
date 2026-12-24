import IGBlueprint.Lib.N47_4FinRed
import IGBlueprint.Lib.N47_4FinDrw
import IGBlueprint.Lib.N47_4FinQLim
import IGBlueprint.Lib.N47_4FinQLft
import IGBlueprint.Lib.N47_4FinQCht
import IGBlueprint.Lib.N47_4FinWsp
import IGBlueprint.Lib.N47_4FinWmt
import IGBlueprint.Lib.N47_4FinVInS
import IGBlueprint.Lib.N47_4FinVEnd

/-!
# Node 47.4

`n47_4_of`: **node 47.4 from the statements of nodes 35.3 and 42.2**, its only hypotheses.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N47_4Fin

open IGBlueprint IGBlueprint.Lib

/-- **Node 47.4**, from the statements of nodes 35.3 and 42.2. -/
theorem n47_4_of (h35 : Open35_3) (h42 : Open42_2) : Statement :=
  statement_red limitStep liftStep chartStep meetStep inStep denseStep headStep stopStep (fieldStep_of meetStep) (drawStep_of meetStep) h35 h42

end IGBlueprint.Lib.N47_4Fin
