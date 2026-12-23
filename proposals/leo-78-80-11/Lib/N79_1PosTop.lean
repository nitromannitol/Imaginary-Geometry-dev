import IGBlueprint.Steps79
import IGBlueprint.Lib.N79_1PosAll
import IGBlueprint.Lib.N79_1PosIdn

/-!
# Step 1a of 79.1 from the nine open parts
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N79_1Pos

/-- `Steps79.crossing_positive` from the parts. -/
theorem crossing_positive_of_parts (hB : BandsStep) (hTu : TubeStep) (hF : FieldStep) (hCo : CodeStep) (hSt : StartStep)
    (hIn : InsideStep) (hOp : OpeningStep) (hLa : LandStep) (hTop : TopStep) : type_of% @IGBlueprint.crossing_positive :=
  crossing_positive_of hB hTu hF (ident_of hTu hF hCo hSt hIn hOp) hLa hTop

end IGBlueprint.Lib.N79_1Pos
