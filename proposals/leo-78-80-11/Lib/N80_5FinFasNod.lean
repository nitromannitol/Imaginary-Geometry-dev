import IGBlueprint.Lib.N80_5FinFasExt
import IGBlueprint.Lib.N80_5FinFixAsm
import IGBlueprint.Lib.N80_5FinFixTw
import IGBlueprint.Lib.N80_5FinNod
import IGBlueprint.Lib.N80_5FinStb
import IGBlueprint.Lib.N80_5FinEdbTop
import IGBlueprint.Lib.N80_2Fin

/-!
# Node 80.5: the final theorem from the repaired pieces

`n80_5_of_pieces`: the frozen text of node 80.5 (`N80_5Fin.Stm80_5`) from
* the frozen texts of the nodes 79.1 and 80.1 (80.2 follows from them by `N80_2Fin.n80_2_of`);
* `QMeas.Nested`, `QMeas.DrivenLines` (the texts of `lines_nested`, `lines_driven` of 79.1);
* `LiftChoice`, `LevelApproachF`, `GroundedReadingF`, `MeanLimitF` at `T := TailCoupled p`.

Everything else is discharged by proved theorems: `growthAnalytic`, `edgeBorel`, `growthVersion`, `levelStubs`, `levelGrowth`,
`cutMeasurable_of`, `chainCoupling`, `levelReadingF_of`, `exteriorMarkovWithF_of`, `twistHarmonic`, `exteriorExit_of_coupledF`,
`exteriorRayUnique`, `cutField_of`, `driftRead`, `diskLimit`, `rayReading`.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N80_5FinFas

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib IGBlueprint.Root80_5
  IGBlueprint.Lib.N80_5FinFix IGBlueprint.Lib.N80_5Fin
open scoped NNReal ENNReal Real Classical

/-- `ExteriorExit` from `ChainCoupling`, `GrowthVersion` and the repaired level pieces. -/
theorem exteriorExit_of_pieces (p : PairParameters) (hp : p.good) (h79 : N79_1) (hC : ChainCoupling p)
    (hV : GrowthVersion p) (hS : LevelStubs p (TailCoupled p)) (hLift : LiftChoice p (TailCoupled p))
    (hA : LevelApproachF p (TailCoupled p)) (hG : GroundedReadingF p (TailCoupled p))
    (hL : MeanLimitF p (TailCoupled p)) : ExteriorExit p :=
  exteriorExit_of_coupledF p QMeas.edgeAngle_borel hC (twistHarmonic p) hLift
    (exteriorMarkovWithF_of p _ (cutMeasurable_of p (meanBorel p) markedNull) (levelGrowth h79 p hp hV)
      (levelReadingF_of p _ hS hA hG hL))

/-- **Node 80.5** (`Stm80_5` is its frozen text) from the nodes 79.1 and 80.1, the two line pieces of 79.1 and the four
repaired level pieces. -/
theorem n80_5_of_pieces (h791 : type_of% @IGBlueprint.n79_1) (h801 : type_of% @IGBlueprint.n80_1)
    (hN : ∀ p : PairParameters, p.good → QMeas.Nested p)
    (hD : ∀ p : PairParameters, p.good → QMeas.DrivenLines p)
    (hLift : ∀ p : PairParameters, p.good → LiftChoice p (TailCoupled p))
    (hA : ∀ p : PairParameters, p.good → LevelApproachF p (TailCoupled p))
    (hG : ∀ p : PairParameters, p.good → GroundedReadingF p (TailCoupled p))
    (hL : ∀ p : PairParameters, p.good → MeanLimitF p (TailCoupled p)) : Stm80_5 :=
  n80_5_of_exteriorExit h791 (fun p hp =>
    have hV : GrowthVersion p := growthVersion_of_lines p hp h791 (hN p hp) (hD p hp)
    exteriorExit_of_pieces p hp h791 (chainCoupling h791 h801 (N80_2Fin.n80_2_of h791 h801) p hp hV) hV
      (N80_5FinStb.levelStubs p hp h791 (hN p hp) (hD p hp) hV) (hLift p hp) (hA p hp) (hG p hp) (hL p hp)) QMeas.growthAnalytic

end IGBlueprint.Lib.N80_5FinFas

end
