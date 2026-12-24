import IGBlueprint.Lib.N78_MufTlm
import IGBlueprint.Lib.N78_MufLaw
import IGBlueprint.Lib.N78_MweKep
import IGBlueprint.Lib.N78_MxtTop

/-!
# Node 78.1: `LawStep` from `ChamberStep` alone

Part (a) is `lensStep` (`N78_MufTlm`), part (c) is `N78_Mxt.tipStep`, and `KeptMeas` is `N78_Mwe.keptMeas`. **`ChamberStep`**, part (b), is the one hypothesis.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N78_Muf

theorem planeLaw : PlaneLaw := lensStep N78_Mxt.tipStep N78_Mwe.keptMeas

theorem lawStep_of_chamber (hb : ChamberStep) : LawStep := lawStep_of_plane N78_Mwe.keptMeas planeLaw hb

end IGBlueprint.Lib.N78_Muf
