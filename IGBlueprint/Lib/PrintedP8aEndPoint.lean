/-
Copyright (c) 2026 InteractingSLE contributors. All rights reserved.
-/
import IGBlueprint.Lib.PrintedP8aEnds

/-!
# A line does not pass through the end point of a line which it crosses

**Statement only.** A boundary flow line of finite lifetime ends on the real line.  The statement is
about that one point: after the first common point, the other line does not pass through it before
its own lifetime.  (The two lines may still end at the same point.)

The intended route: given one line, the other one should be, in the component of the complement
whose boundary carries that end point, a flow line with known boundary data, and it should then miss
that boundary point because of the weight there.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.PrintedIV

variable {Ω : Type} [MeasurableSpace Ω]

/-- After the first common point, neither line passes through the real end point of the other one. -/
theorem lines_miss_end_point (P : Measure Ω) [IsProbabilityMeasure P]
    (k x y θ φ : ℝ) (hk : 0 < k) (hk4 : k < 4) (b : Steps) (hb : b.valid)
    (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (η : Ω → ℝ≥0 → ℂ) (ζ : Ω → ℝ≥0∞)
    (hη : InteractingSLE.IsFlowLine k b.value b.changes x θ P h η ζ)
    (η' : Ω → ℝ≥0 → ℂ) (ζ' : Ω → ℝ≥0∞)
    (hη' : InteractingSLE.IsFlowLine k b.value b.changes y φ P h η' ζ')
    (hxy : x < y) (hθφ : θ < φ) (hφθ : φ < θ + Real.pi) :
    ∀ᵐ ω ∂P, ∀ s₀ t₀ : ℝ≥0,
      InteractingSLE.IsFirstContact (η' ω) (ζ' ω) (η ω) (ζ ω) t₀ s₀ →
        ((s₀ : ℝ≥0∞) < ζ ω → ∀ T : ℝ≥0, (T : ℝ≥0∞) = ζ ω →
            ∀ t : ℝ≥0, t₀ < t → (t : ℝ≥0∞) < ζ' ω → η' ω t ≠ η ω T) ∧
          ((t₀ : ℝ≥0∞) < ζ' ω → ∀ T : ℝ≥0, (T : ℝ≥0∞) = ζ' ω →
            ∀ s : ℝ≥0, s₀ < s → (s : ℝ≥0∞) < ζ ω → η ω s ≠ η' ω T) := by
  sorry

end IGBlueprint.PrintedIV
