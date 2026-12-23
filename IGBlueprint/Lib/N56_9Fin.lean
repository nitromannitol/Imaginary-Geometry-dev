import IGBlueprint.Lib.N56_9FinAsm
import IGBlueprint.Lib.N56_9FinStem
import IGBlueprint.Lib.N56_9FinCode
import IGBlueprint.Lib.N56_9FinArmTop
import IGBlueprint.Lib.N56_9FinTarget

/-!
# Node 56.9: determination of the boundary tour by stopped colours

`n56_9_of`: the author's statement of 56.9 (`Main56_9`), from his statements of 51.3 and 67.1 and the used part of his 66.3. The hypotheses are
open nodes. All other steps are proved: `stemStep`, `codeStep`, `armStep`, `targetStep`.
-/

namespace IGBlueprint.Lib.N56_9Fin

/-- **56.9**, conditional on 51.3, 67.1 and a part of 66.3. -/
theorem n56_9_of (h51 : Open51_3) (h66 : Used66_3) (h67 : Open67_1) : Main56_9 :=
  main_of_steps stemStep codeStep armStep targetStep h51 h66 h67

end IGBlueprint.Lib.N56_9Fin
