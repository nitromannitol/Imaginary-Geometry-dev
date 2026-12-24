import IGBlueprint.Lib.N78_MyeFin
import IGBlueprint.Lib.N78_MytTop
import IGBlueprint.Lib.N78_MyhEnd
import IGBlueprint.Lib.N78_MylHfr
import IGBlueprint.Lib.S3Leaf_EdgeChamber
import IGBlueprint.Lib.N78_MucSee
import IGBlueprint.Lib.N78_Mxp

/-!
# Node 78.1: `means_exist` from `CrossLaw` alone

Every other hypothesis of `N78_Mye.means_exist_of_success` is a theorem: `recStep`, `moveSide'`, `heldFree`, `edge_chamber` (the other
group), `seenSuccess`, `pair_success`.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N78_Mzj

/-- **`means_exist`** in the words of the other group (`MeansExist`), from `CrossLaw`. -/
theorem means_exist_of_cross (h : E3.CrossLaw) : N78_Mye.MeansExist :=
  N78_Mye.means_exist_of_success N78_Muc.seenSuccess E3.pair_success h E3.heldFree N78_Myh.moveSide' N78_Mue.recStep E3.S3Leaf.Chamber.edge_chamber

end IGBlueprint.Lib.N78_Mzj
