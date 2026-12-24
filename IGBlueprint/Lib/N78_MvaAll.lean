import IGBlueprint.Lib.N78_MvaEnd
import IGBlueprint.Lib.N78_MvaFin
import IGBlueprint.Lib.N78_MwkAll

/-!
# Node 78.1: `LinesValuedBank` from the steps which are open

All the parts of `LinesLocal'` are proved (`N78_MwkAll`) and put in. As `N78_MwkAll` this file reaches `GaLines79`; `linesValued_of` (`N78_MvaEnd`) does not.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N78_Mva

open IGBlueprint IGBlueprint.E3

/-- **`LinesValuedBank`** from exactly the five steps about the values. -/
theorem linesValued_five (hR : RaySidesStep) (hCS : ContSidesStep) (hX : CutSidesStep) (hG : MergeTieStep) (hF : FollowStep) : LinesValuedBank :=
  linesValued_of N78_Mth.seedThin (N78_Mwk.oneContinueStep' N78_Mcc.catchContStep) N78_Mwk.joinReadStep hR hCS hX hG hF

/-- `FollowStep` is proved (`N78_MvaFin`): four steps are left. -/
theorem linesValued_four (hR : RaySidesStep) (hCS : ContSidesStep) (hX : CutSidesStep) (hG : MergeTieStep) : LinesValuedBank :=
  linesValued_five hR hCS hX hG followStep

end IGBlueprint.Lib.N78_Mva
