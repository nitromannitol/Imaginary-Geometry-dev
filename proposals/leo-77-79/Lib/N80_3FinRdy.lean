import IGBlueprint.Lib.N80_3FinUnt
import IGBlueprint.Lib.N80_3FinRibTop
import IGBlueprint.Lib.N80_3FinCht
import IGBlueprint.Lib.N80_3FinLoc
import IGBlueprint.Lib.N80_3FinLocMrk
import IGBlueprint.Lib.N80_3FinColUni
import IGBlueprint.Lib.N79_1PosAll

/-!
# Node 80.3 from the open parts only

Put in: `tubeStep`, `topStep` (step 1a of 79.1), `unitTubeStep`, `edgeStep`, `clockStep`, `radialGap`, and of `CollarStep` the parts `chartStep`, `localStep`,
`markStep`, `uniqueStep_of`. The namespace ends with `Rdy`, because `N80_3Fin.n80_3_of_tubes` with more hypotheses is in `N80_3FinRibTop`.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N80_3Fin.Rdy

open IGBlueprint

/-- The disk angle is ordered along the outer edge of every marked cut, without a bound on the modulus. -/
theorem edgeOrd {I : AnnularCut} (hI : I.marked) : EdgeOrd I :=
  ⟨N79_1Pos.edge_zero hI, N79_1Pos.edge_turn hI, AnnularCut.edgeAngle_mono I hI⟩

/-- `RibbonStep`, for all moduli, from what is open in step 1a of 79.1. -/
theorem ribbonStep_of_tubes (hL : LinesStep) (hF : N79_1Pos.FieldStep) (hCo : N79_1Pos.CodeStep) (hSt : N79_1Pos.StartStep)
    (hIn : N79_1Pos.InsideStep) (hOp : N79_1Pos.OpeningStep) (hLa : N79_1Pos.LandStep) : RibbonStep :=
  ribbonStep_of_open (fun _ hI => edgeOrd hI) hL unitTubeStep hF hCo hSt hIn hOp hLa

/-- `CollarStep` from its open parts. -/
theorem collarStep_of_tubes (h79 : Open79_1) (hL : LinesStep) (hCF : Col.FieldStep) (hFo : Col.FollowStep) (hGr : Col.GrowStep) : CollarStep :=
  Col.collarStep_of_lines h79 hL Cht.chartStep hCF Loc.localStep hFo Loc.markStep hGr

/-- **Node 80.3** from 79.1, 80.1, 80.2, the lines of 79.1 (`hL`), the open parts of step 1a of 79.1 (`hF` to `hLa`) and the open parts of
`CollarStep` (`hCF`, `hFo`, `hGr`). -/
theorem n80_3_of_tubes (h79 : Open79_1) (h801 : Open80_1) (h802 : Open80_2) (hL : LinesStep) (hF : N79_1Pos.FieldStep) (hCo : N79_1Pos.CodeStep)
    (hSt : N79_1Pos.StartStep) (hIn : N79_1Pos.InsideStep) (hOp : N79_1Pos.OpeningStep) (hLa : N79_1Pos.LandStep) (hCF : Col.FieldStep)
    (hFo : Col.FollowStep) (hGr : Col.GrowStep) : Target :=
  N80_3Fin.n80_3_of_tubes h79 h801 h802 hL unitTubeStep hF (N79_1Pos.ident_of N79_1Pos.tubeStep hF hCo hSt hIn hOp) hLa
    (collarStep_of_tubes h79 hL hCF hFo hGr)

/-- Step 1a of 79.1 from its open parts. -/
theorem crossing_positive_of_tubes (hF : N79_1Pos.FieldStep) (hCo : N79_1Pos.CodeStep) (hSt : N79_1Pos.StartStep) (hIn : N79_1Pos.InsideStep)
    (hOp : N79_1Pos.OpeningStep) (hLa : N79_1Pos.LandStep) : type_of% @IGBlueprint.crossing_positive :=
  N79_1Pos.crossing_positive_of N79_1Pos.bandsStep N79_1Pos.tubeStep hF (N79_1Pos.ident_of N79_1Pos.tubeStep hF hCo hSt hIn hOp) hLa N79_1Pos.topStep

end IGBlueprint.Lib.N80_3Fin.Rdy
