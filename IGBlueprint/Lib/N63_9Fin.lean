import IGBlueprint.Lib.N63_9FinChd
import IGBlueprint.Lib.N63_9FinMat
import IGBlueprint.Lib.N63_9FinCrv
import IGBlueprint.Lib.N63_7Fin
import IGBlueprint.Lib.N63_6Fin

/-!
# Node 63.9: two common-root tests at five

`n63_9_of`: 63.9, from 63.7 in that wording. Only the first clause of 63.7 is used, at `K = 5`, for the positive
root word and the target `I`, and of it only that the completed arrival is the bank. `n63_9_of_open`: the same from the open inputs of 63.7.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N63_9Fin

open IGBlueprint IGBlueprint.Lib

/-- **Node 63.9** from 63.7. -/
theorem n63_9_of (h63_7 : N63_7Fin.Goal) : Goal :=
  goal_of posStep chordsStep lowStep matchStep onceStep twiceStep apartStep ((h63_7 5 narrow5).1 .right Complex.I N64_3Fin.I_H)

/-- **Node 63.9** from the open inputs of 63.7: 25.6 (repaired), 35.3 and 63.3. -/
theorem n63_9_of_open (h25_6 : N43_2Fin.R25.Repaired25_6) (h35_3 : N63_7Fin.Open35_3) (h63_3 : N63_7Fin.Open63_3) : Goal :=
  n63_9_of (N63_7Fin.n63_7_of h25_6 h35_3 h63_3 N63_6Fin.n63_6)

end IGBlueprint.Lib.N63_9Fin
