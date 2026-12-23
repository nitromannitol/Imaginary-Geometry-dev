import IGBlueprint.Lib.N80_3FinRibEnd
import IGBlueprint.Lib.N80_3FinTop
import IGBlueprint.Lib.N80_3FinClk
import IGBlueprint.Lib.N79_1PosIdn
import IGBlueprint.Lib.N79_1PosLanTop

/-!
# Node 80.3 without `RibbonStep`

`tube_of`: `TubeStep` of step 1a of 79.1 follows from `UnitTubeStep`. `n80_3_of_tubes`: 80.3 with `RibbonStep1` and `EdgeStep` replaced by the
parts of step 1a of 79.1.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N80_3Fin

open IGBlueprint

/-- `TubeStep` from the unit tube, if the disk angle is increasing along the outer edge for all moduli. -/
theorem tube_of (hE : ∀ I : AnnularCut, I.marked → EdgeOrd I) (hU : UnitTubeStep) : N79_1Pos.TubeStep := by
  intro p I m η hp hI _ hm hη hR j
  obtain ⟨c, hc, h⟩ := right_const hm j
  obtain ⟨T, hT⟩ := hU p hp j (m j) η c hη hc
  exact ⟨place I j T, fits_place hη hI.2.2.2.1 hR (h I m η rfl (hE I hI) hR) hT⟩

/-- **`RibbonStep`** from what is open in step 1a of 79.1. `hE` is `edge_zero`, `edge_turn` (`N79_1PosTubEdg`) and `edgeAngle_mono`. -/
theorem ribbonStep_of_open (hE : ∀ I : AnnularCut, I.marked → EdgeOrd I) (hL : LinesStep) (hU : UnitTubeStep) (hF : N79_1Pos.FieldStep)
    (hCo : N79_1Pos.CodeStep) (hSt : N79_1Pos.StartStep) (hIn : N79_1Pos.InsideStep) (hOp : N79_1Pos.OpeningStep)
    (hLa : N79_1Pos.LandStep) : RibbonStep :=
  ribbonStep hE hU hF (N79_1Pos.ident_of (tube_of hE hU) hF hCo hSt hIn hOp) hLa N79_1Pos.topStep hL

/-- **Node 80.3** from 79.1, 80.1, 80.2, the lines of 79.1, the open parts of step 1a, `UnitTubeStep` and `CollarStep`. -/
theorem n80_3_of_tubes (h79 : Open79_1) (h801 : Open80_1) (h802 : Open80_2) (hL : LinesStep) (hU : UnitTubeStep) (hF : N79_1Pos.FieldStep)
    (hId : N79_1Pos.IdentStep) (hLa : N79_1Pos.LandStep) (hC : CollarStep) : Target :=
  n80_3_of h79 h801 h802 Edg.edgeStep (ribbonStep1 hU hF hId hLa N79_1Pos.topStep hL) hC radialGap Clk.clockStep

end IGBlueprint.Lib.N80_3Fin
