import IGBlueprint.Lib.N80_5FinGrfEnd
import IGBlueprint.Lib.N80_5FinMlfCut

/-!
# Node 80.5 from 79.1, 80.1 and the two line pieces of 79.1

`n80_5_of_lines`: `N80_5FinGrf.n80_5_of_cutGrounded` with its deterministic piece `CutGroundedStep` supplied by `cutGroundedStep`.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N80_5FinMlf

open IGBlueprint IGBlueprint.Lib IGBlueprint.Root80_5 IGBlueprint.Lib.N80_5Fin

/-- **Node 80.5** from the nodes 79.1 and 80.1, `Nested` and `DrivenLines`. -/
theorem n80_5_of_lines (h791 : type_of% @IGBlueprint.n79_1) (h801 : type_of% @IGBlueprint.n80_1)
    (hN : ∀ p : PairParameters, p.good → QMeas.Nested p) (hD : ∀ p : PairParameters, p.good → QMeas.DrivenLines p) : Stm80_5 :=
  N80_5FinGrf.n80_5_of_cutGrounded h791 h801 hN hD fun _ hp => cutGroundedStep hp

end IGBlueprint.Lib.N80_5FinMlf
