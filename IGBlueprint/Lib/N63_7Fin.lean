import IGBlueprint.Lib.N63_7FinAsm
import IGBlueprint.Lib.N63_7FinLnd

/-!
# Node 63.7: rooted radial banks from physical returns

`n63_7_of`: 63.7 (`Goal`), from four open inputs in their exact wording: 25.6 (repaired), 35.3, 63.3 and 63.6.
50.2 and 57.2 are not used: the banks of the rooted path are made from the first clause of 63.3 (`N63_7FinBnk.lean`).
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N63_7Fin

open IGBlueprint IGBlueprint.Lib

/-- **63.7**, from 25.6 (repaired), 35.3, 63.3 and 63.6. -/
theorem n63_7_of (h25_6 : N43_2Fin.R25.Repaired25_6) (h35_3 : Open35_3) (h63_3 : Open63_3) (h63_6 : N63_6Fin.Goal) : Goal :=
  goal_of landStep rayStep twinStep markStep mainStep h25_6 h35_3 h63_3 h63_6

end IGBlueprint.Lib.N63_7Fin
