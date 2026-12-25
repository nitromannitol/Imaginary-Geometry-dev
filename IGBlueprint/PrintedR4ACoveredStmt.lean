import IGBlueprint.Lib.PrintedP4CoveredBeforeCut

/-!
# Some singular line is covered before its cut

The existence form of the covering: one space carries the field, a singular line of it, and the
covering of that line off the real axis by ordinary lines from interior points, sheets recorded.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.PrintedIV

open IGBlueprint

def CoveredExists : Prop :=
  ∀ (k α β x θ : ℝ) (z : ℂ) (b : Steps), flowing k → -chi k < α → 0 < z.im → b.valid →
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (h : Ω → HField) (η : Ω → ℝ≥0 → ℂ) (ζ : Ω → ℝ≥0∞),
      Measurable h ∧ HasLawOn P h (gffLaw hWin (mirrorMean b α β z)) ∧
      SingularLine k α β b x θ z P h η ζ ∧ CoveredBeforeCut k α β b x θ z P h η ζ

end IGBlueprint.PrintedIV
