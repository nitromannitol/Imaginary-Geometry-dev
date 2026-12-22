import IGBlueprint.Lib.ExtWangWuLevelReversal
import IGBlueprint.Lib.N4_1Parts
import IGBlueprint.Lib.N4_1Chain
import IGBlueprint.Lib.N4_1Adapt
import IGBlueprint.Lib.N4_1Kernel
import IGBlueprint.Lib.N4_1Diff
import IGBlueprint.Lib.N4_1Gap
import IGBlueprint.Lib.N4_1Field

/-! # Reversal of level lines from the image law

Six of the seven facts behind node 4.1 are proved. `level_line_reversal_of_imageLaw` is the reversal
with the remaining fact `ImageLaw` as its only hypothesis. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtWangWuLevel

open IGBlueprint

/-- The first clause of node 4.1 at every parameter, from the image law. -/
theorem local41_of_imageLaw (h3 : N4_1Parts.ImageLaw) {q : ℝ} (hq : 0 < q) : N5_2Fin.Local41 q :=
  (N4_1Parts.n4_1_of_parts N4_1Chain.main N4_1Adapt.main h3 N4_1Kernel.main N4_1Diff.main
    N4_1Gap.main N4_1Field.main q hq).1

/-- **Reversal of level lines** from the image law of node 4.1. -/
theorem level_line_reversal_of_imageLaw (h3 : N4_1Parts.ImageLaw) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (b b' : Steps) (hb : b.valid) (hb' : b'.valid)
    (h : Ω → HField) (X Y : Ω → Curve) (hX : BoundaryLine 4 b 0 0 P h X)
    (hY : BoundaryLine 4 b' 0 0 P
      (fun ω => pullAdd hWin (fun z => -z⁻¹) (fun _ => 0) (-(h ω))) Y) :
    ∀ᵐ ω ∂P, (X ω).finish = pole → (Y ω).finish = pole →
      (X ω).trace = ((Y ω).map exchange).trace :=
  level_line_reversal_of (local41_of_imageLaw h3 (by norm_num)) P b b' hb hb' h X Y hX hY

end IGBlueprint.Lib.ExtWangWuLevel
