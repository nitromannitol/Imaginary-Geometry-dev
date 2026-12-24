import IGBlueprint.Lib.N78_MxhAsm
import IGBlueprint.Lib.N78_MxhAes
import IGBlueprint.Lib.N78_MxhRdg

/-!
# Node 78.1: `ChamberStep` from its three geometric steps
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N78_Mxh
open IGBlueprint IGBlueprint.Lib.N78_Muf

/-- **`ChamberStep` from `FitStep`, `MarkStep` and `PieceStep`.** -/
theorem chamberStep_of (hF : FitStep) (hM : MarkStep) (hE : PieceStep) : ChamberStep :=
  chamber_of hF hM hE fun _ _ hp hP _ hu j k => gd_ae hp hP hu j k

end IGBlueprint.Lib.N78_Mxh
