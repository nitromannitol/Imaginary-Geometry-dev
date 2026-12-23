import IGBlueprint.Lib.N66_1FinRead
import IGBlueprint.Lib.N66_1FinMain

/-!
# Node 66.1

`n66_1_of`: the statement of 66.1 (in the wording of the shared main, `N66_1Fin.Statement`) from the inputs 35.3, 47.2, the first clause of 50.2 and 63.7
(`N66_3Fin.Inp`), 65.1 in the strong form and 65.3. All these inputs except 35.3 and 47.2, which are proved, follow from 34.4.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N66_1Fin

open IGBlueprint IGBlueprint.Lib

/-- **Node 66.1.** -/
theorem n66_1_of (hi : N66_3Fin.Inp) (h651 : N65_1Fin.Strong) (h653 : N65_3Fin.Statement) : Statement :=
  of_read (readStep_of hi h651) hi.h35 hi.h47 hi.h50 hi.h63 h651 h653

end IGBlueprint.Lib.N66_1Fin
