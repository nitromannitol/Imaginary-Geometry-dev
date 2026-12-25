import IGBlueprint.Lib.PrintedR4AGoOn
import IGBlueprint.Lib.PrintedR4AEndFinal
/-! # The singular line goes on: the end of the line before its lifetime is proved -/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open scoped NNReal ENNReal Real

open IGBlueprint IGBlueprint.PrintedIV IGBlueprint.PrintedIV.R4A

namespace IGBlueprint.R4AOff

/-- **The line goes on** and is covered by lines off `z`. The one premise is `OffLineEnds`, on where those lines end:
that the singular line has a limit at a finite lifetime and goes to infinity are theorems. -/
theorem goes_on_of_offLineEnds (hoff : OffLineEnds) (k α β x θ : ℝ) (z : ℂ)
    (hk : flowing k) (hα : -chi k < α) (hz : 0 < z.im) (b : Steps) (hb : b.valid) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (h : Ω → HField) (η : Ω → ℝ≥0 → ℂ) (ζ : Ω → ℝ≥0∞) (ξ : Ω → ℝ≥0 → ℂ) (T : Ω → ℝ≥0∞),
      Measurable h ∧ HasLawOn P h (gffLaw hWin (mirrorMean b α β z)) ∧
      SingularLine k α β b x θ z P h η ζ ∧ GoesOn k α β b θ z P h η ζ ξ T ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, ζ ω ≤ (t : ℝ≥0∞) → (t : ℝ≥0∞) < T ω → 0 < (ξ ω t).im) :=
  singular_line_goes_on_of_ends hoff k α β x θ z hk hα hz b hb
    (IGBlueprint.PrintedIV.EndFinal.singularLineToInfinity_holds k α β x θ z hk hα hz b hb)
    (IGBlueprint.PrintedIV.EndFinal.singularLineEndLimit_holds k α β x θ z hk hα hz b hb)

end IGBlueprint.R4AOff

#print axioms IGBlueprint.R4AOff.goes_on_of_offLineEnds
