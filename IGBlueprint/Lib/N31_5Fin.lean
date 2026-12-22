import IGBlueprint.Lib.Stm31_5
import IGBlueprint.Lib.N31_5FinRa
import IGBlueprint.Lib.N31_5FinTu
import IGBlueprint.Lib.N31_5FinSh
import IGBlueprint.Lib.N31_5FinDe
import IGBlueprint.Lib.N31_5FinCo

/-!
# Node 31.5: the two bank differences of a common arc

The frozen statement, without hypotheses. The five steps are `turnNear` (short secants along a common arc), `dense`
(common isolated visits), `share` (a shared stretch contains a simple common arc), `readAll` (the bank values of a ray are
read from its field) and `commonNear` (two fields in one chart at a common visit).
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N31_5Fin

/-- **Node 31.5.** -/
theorem n31_5 : IGBlueprint.Lib.Stm.n31_5 :=
  n31_5_of_near turnNear dense share readAll commonNear

end IGBlueprint.Lib.N31_5Fin
