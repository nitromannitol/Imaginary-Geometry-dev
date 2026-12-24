import IGBlueprint.Lib.N78_MzkAll
import IGBlueprint.Lib.N78_MzcEnd
import IGBlueprint.Lib.N78_Mzh
import IGBlueprint.Lib.N78_Mzo
import IGBlueprint.Lib.N78_Mzv

/-! # Node 78.1: `cx_mass` from the exact value on the runs far from the corner -/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.E3
open IGBlueprint IGBlueprint.Lib

/-- **`CxMass`** from `FarStep`: both lines on the edge are proved. -/
theorem cxMass_ofFar (h : N78_Mzo.FarStep) : CxMass :=
  cxMass_open N78_Mzl.movingPart (N78_Mzc.heldPart _) (N78_Mzh.walkStepB_of h)

/-- **`CxMass`** from the two statements which are open: the boundary line, and a seed line along it which ends at the pole. -/
theorem cxMass_ofTwo (hX : N78_Mzo.PathFarStep) (hP : N78_Mzo.PoleFarStep) : CxMass :=
  cxMass_ofFar (N78_Mzo.farStep_of N78_Mzv.rayFarStep hX hP)

end IGBlueprint.E3
