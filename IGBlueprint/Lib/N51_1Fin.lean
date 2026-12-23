import IGBlueprint.Lib.N51_1FinEnd
import IGBlueprint.Lib.N51_1FinKrnSid
import IGBlueprint.Lib.N51_1FinKrnOne
import IGBlueprint.Lib.N51_1FinPrd

/-!
# Node 51.1 from the nodes 35.3 and 49.2

All steps are proved; the two inputs are hypotheses, in the wording of the shared repository.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N51_1Fin

/-- **Node 51.1**, from 35.3 and 49.2. -/
theorem n51_1_of (h35 : Open35_3) (h49 : Stm49_2) : Statement :=
  statement_of_three sameStep fieldStep kernStep h35 h49

end IGBlueprint.Lib.N51_1Fin
