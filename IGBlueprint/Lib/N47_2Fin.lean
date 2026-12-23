import IGBlueprint.Lib.N47_2FinLawTop
import IGBlueprint.Lib.N47_2FinLawChtMea
import IGBlueprint.Lib.N47_2FinLawPrdStp
import IGBlueprint.Lib.N47_2FinLawRstAsm

/-!
# Node 47.2

`lawStep`: the last step, `LawStep`. `n47_2_of`: **node 47.2 from the statements of nodes 35.3 and 42.2**, its only hypotheses.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N47_2Fin

open IGBlueprint IGBlueprint.Lib.N47_2FinLaw

/-- **The law of the pieces in the cells**, the step `LawStep`. -/
theorem lawStep : LawStep := lawStep_of_mea chtStep wrdStep restStep

/-- **Node 47.2**, from the statements of nodes 35.3 and 42.2. -/
theorem n47_2_of (h35 : Open35_3) (h42 : Open42_2) : Statement := statement_of_law lawStep h35 h42

end IGBlueprint.Lib.N47_2Fin
