import IGBlueprint.Lib.N79_1RulTop
import IGBlueprint.Lib.N79_1RulMat
import IGBlueprint.Lib.N79_1RulFsm
import IGBlueprint.Lib.N79_1RulAtm
import IGBlueprint.Lib.N79_1RulGau

/-!
# Node 79.1, step 1b: `crossing_rules` from step 1a and the five big parts
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N79_1Rul

/-- **`crossing_rules` from step 1a (`PosStep`) and the five open parts.** -/
theorem crossing_rules_of_big (hPos : PosStep) (hHo : HoldStep) (hLa : LawStep) (hLe : LevelStep) (hMo : MoveStep) (hOr : OrderStep) :
    type_of% @IGBlueprint.crossing_rules :=
  crossing_rules_of hPos hHo hLa hLe hMo hOr matchStep atomStep receiveStep gaussStep

end IGBlueprint.Lib.N79_1Rul
