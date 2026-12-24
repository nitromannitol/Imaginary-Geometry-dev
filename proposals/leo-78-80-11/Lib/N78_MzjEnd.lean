import IGBlueprint.Lib.N78_MzjExp
import IGBlueprint.Lib.N78_MzjMea
import IGBlueprint.Lib.N78_MzjOpt
import IGBlueprint.Lib.N78_MxpCLaw
import IGBlueprint.Lib.N78_MylEnd

/-!
# Node 78.1: `ExperimentsEndWell` from `cx_mass` and `cx_same` alone

`crossLaw_of` (`N78_MylEnd`) gives `CrossLaw`; `means_exist_of_cross`, `chambersExist`, the glue (`N78_MzjGlu`, `N78_MzjDom`, `N78_MzjDec`) give `DecorLaw`;
`positive` (`N78_MzjOpt`) and the other inputs of `experimentsEndWell_of_open` are theorems.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N78_Mzj

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib

/-- **`decor_law`** from `CrossLaw`. -/
theorem decorLaw_of_cross (h : CrossLaw) : DecorLaw := decorLaw_of_pieces h (means_exist_of_cross h) N78_MxpB.chambersExist

/-- `ExperimentsEndWell` from `CrossLaw`. -/
theorem experimentsEndWell_of_cross (h : CrossLaw) : ExperimentsEndWell :=
  experimentsEndWell_of_pieces h (means_exist_of_cross h) N78_MxpB.chambersExist positive

/-- **`ExperimentsEndWell`** from the two leaves of `cross_exists`. -/
theorem experimentsEndWell_of (hmass : CxMass) (hsame : CxSame) : ExperimentsEndWell :=
  experimentsEndWell_of_cross (crossLaw_of hmass hsame)

end IGBlueprint.Lib.N78_Mzj
