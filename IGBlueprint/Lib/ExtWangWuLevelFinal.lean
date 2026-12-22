import IGBlueprint.Lib.ExtWangWuLevelImage
import IGBlueprint.Lib.N4_1Image

/-! # Reversal of level lines, with the image law of node 4.1 filled in -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtWangWuLevel

open IGBlueprint

theorem level_line_reversal {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (b b' : Steps) (hb : b.valid) (hb' : b'.valid) (h : Ω → HField) (X Y : Ω → Curve)
    (hX : BoundaryLine 4 b 0 0 P h X)
    (hY : BoundaryLine 4 b' 0 0 P (fun ω => pullAdd hWin (fun z => -z⁻¹) (fun _ => 0) (-(h ω))) Y) :
    ∀ᵐ ω ∂P, (X ω).finish = pole → (Y ω).finish = pole → (X ω).trace = ((Y ω).map exchange).trace :=
  level_line_reversal_of_imageLaw N4_1Image.main P b b' hb hb' h X Y hX hY

end IGBlueprint.Lib.ExtWangWuLevel
