import IGBlueprint.Lib.N78_Mzo
import IGBlueprint.Lib.N78_MzoPol
import IGBlueprint.Lib.N78_Mzv
import IGBlueprint.Lib.N78_MzwTop

/-!
# Node 78.1, `cx_mass`: `FarStep` is a theorem

The three parts are `N78_Mzv.rayFarStep`, `N78_Mzw.pathFarStep` and `N78_Mzo.poleFarStep`.
-/

namespace IGBlueprint.Lib.N78_Mzo

/-- **`FarStep`.** -/
theorem farStep : FarStep := farStep_of N78_Mzv.rayFarStep N78_Mzw.pathFarStep poleFarStep

end IGBlueprint.Lib.N78_Mzo
