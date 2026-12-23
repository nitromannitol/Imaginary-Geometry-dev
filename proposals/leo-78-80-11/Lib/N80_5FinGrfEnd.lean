import IGBlueprint.Lib.N80_5FinGrfMkv
import IGBlueprint.Lib.N80_5FinGrfMnl
import IGBlueprint.Lib.N80_5FinMlfGap
import IGBlueprint.Lib.N80_5FinLch
import IGBlueprint.Lib.N80_5FinApf

/-!
# Node 80.5 from 79.1, 80.1, the two line pieces and `CutGroundedStep`

`n80_5_of_cutGrounded`: `n80_5_of_level_pieces` with `liftChoice`, `levelApproachF`, `gapStep` and `meanLimitE_of` put in.
`GroundedReadingF`, `MeanLimitF` and the banks of the closed pockets are not used.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N80_5FinGrf

open IGBlueprint IGBlueprint.Lib IGBlueprint.Root80_5 IGBlueprint.Lib.N80_5FinFix IGBlueprint.Lib.N80_5Fin

/-- **Node 80.5** from the nodes 79.1 and 80.1, the two line pieces of 79.1 and the deterministic piece `CutGroundedStep`. -/
theorem n80_5_of_cutGrounded (h791 : type_of% @IGBlueprint.n79_1) (h801 : type_of% @IGBlueprint.n80_1)
    (hN : ∀ p : PairParameters, p.good → QMeas.Nested p)
    (hD : ∀ p : PairParameters, p.good → QMeas.DrivenLines p)
    (hC : ∀ p : PairParameters, p.good → N80_5FinMlf.CutGroundedStep p) : Stm80_5 :=
  have hV : ∀ p : PairParameters, p.good → GrowthVersion p := fun p hp => growthVersion_of_lines p hp h791 (hN p hp) (hD p hp)
  n80_5_of_level_pieces h791 h801 hN hD (fun p hp => N80_5FinLch.liftChoice p hp h791)
    (fun p hp => N80_5FinApf.levelApproachF p hp h791 (hN p hp) (hD p hp) (hV p hp))
    (fun p hp => meanLimitE_of hp h791 (hN p hp) (hD p hp) (hV p hp) (hC p hp) (N80_5FinMlf.gapStep p))

end IGBlueprint.Lib.N80_5FinGrf

end
