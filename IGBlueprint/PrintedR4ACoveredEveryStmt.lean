import IGBlueprint.PrintedR4ACoveredStmt
import IGBlueprint.PrintedR4AJointLawStmt

/-!
# Every singular line is covered before its cut

The covering of a singular line off the real axis by ordinary lines from interior points, with
sheets recorded, for every coupling of the field with a singular line.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.PrintedIV

open IGBlueprint

/-- **Every coupling is covered before the cut.** -/
def CoveredEvery : Prop :=
  ∀ (k α β x θ : ℝ) (z : ℂ) (b : Steps), flowing k → -chi k < α → 0 < z.im → b.valid →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : Ω → HField) (η : Ω → ℝ≥0 → ℂ) (ζ : Ω → ℝ≥0∞),
      Measurable h → HasLawOn P h (gffLaw hWin (mirrorMean b α β z)) →
      SingularLine k α β b x θ z P h η ζ → CoveredBeforeCut k α β b x θ z P h η ζ

/-- The covering of every coupling from the area rate of the curve. -/
def CoveredOfAreaStmt : Prop :=
  (∀ (k α β x θ : ℝ) (z : ℂ) (b : Steps), flowing k → -chi k < α → 0 < z.im → b.valid →
    AreaRate k α β x θ z b) → CoveredEvery

end IGBlueprint.PrintedIV
