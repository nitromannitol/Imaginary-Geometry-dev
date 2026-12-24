import IGBlueprint.Lib.N78_MzkMas
import IGBlueprint.Lib.N78_MzkRdB
import IGBlueprint.Lib.N78_Mzb
import IGBlueprint.Lib.N78_Mzm

/-! # Node 78.1: `cx_mass` from exactly what is open: the two lines on the edge and the walk along the edge -/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.E3
open IGBlueprint IGBlueprint.Lib

/-- **`CxMass`** from `MovingPart`, `HeldPart` and `WalkStepB`. -/
theorem cxMass_open (hM : N78_Mzc.MovingPart N78_Myz.joined) (hH : N78_Mzc.HeldPart N78_Myz.joined) (hW : N78_Mzg.WalkStepB) : CxMass :=
  cxMass_ofRead (N78_Mzk.readStep_openB (N78_Mzb.headWordStepB _) (N78_Mzc.edgeWord_of (N78_Mzm.readPart _) hM hH) hW)

end IGBlueprint.E3
