import IGBlueprint.Lib.N79_1PosTop
import IGBlueprint.Lib.N79_1PosFldTop
import IGBlueprint.Lib.N79_1PosSta
import IGBlueprint.Lib.N79_1PosStaCod
import IGBlueprint.Lib.N79_1PosTub
import IGBlueprint.Lib.N79_1PosLanFin
import IGBlueprint.Lib.N79_1PosLanTop
import IGBlueprint.Lib.N79_1PosOpn
import IGBlueprint.Lib.N79_1PosSho

/-!
# Step 1a of 79.1 from the opening step alone

`startStep` without hypotheses, and `crossing_positive_of_opening`: the crossing has positive probability, from `OpeningStep`.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N79_1Pos

theorem startStep : StartStep := N79_1PosSta.startStep tubeStep fieldStep

/-- **The crossing has positive probability**, from the opening step. -/
theorem crossing_positive_of_opening (hOp : OpeningStep) : type_of% @IGBlueprint.crossing_positive :=
  crossing_positive_of_parts bandsStep tubeStep fieldStep N79_1PosSta.codeStep startStep insideStep hOp landStep topStep

/-- **The crossing has positive probability**, from the covering of one line near its contacts with the edge. -/
theorem crossing_positive_of_cover (hC : CoverStep) : type_of% @IGBlueprint.crossing_positive :=
  crossing_positive_of_opening (openingStep_of fieldStep hC N79_1PosSho.shortStep)

end IGBlueprint.Lib.N79_1Pos
