/-
Copyright (c) 2026 InteractingSLE contributors. All rights reserved.
-/
import IGBlueprint.Lib.PrintedP8aEnds

/-!
# Two boundary flow lines which cross: the exceptional prime ends

`two_lines_finite_exceptional_ends` asks that the line which starts further to the left has the larger
or equal angle. The statement here is the same for lines which cross: the line on the left has the
smaller angle, and the angles differ by less than `π`, the range of the crossing theorem in
`InteractingSLE`. The case with the two lines exchanged follows by exchanging them.

The two alternatives speak only of the points of the traces in the closure of the component.

## Changes of statements

`EndsBetween` with the whole traces (`A ∩ ball p r ⊆ B` or `B ∩ ball p r ⊆ A`) is false for crossing
lines, as checked by hand: do not type it again. A crossing line may bounce off the other side of the
component. Only the traces inside `closure C` are to be compared, as below.

Example: `x < y` and `θ < φ < θ + π`, the second line `Y` crosses the first line `X` at
`X s₀ = Y t₀` and then bounces off `X` from the left. Let `C` be the component on the right of `X`
beyond `Y` up to time `t₀`. Every later bounce point `X r`, `r > s₀`, is on the frontier of `C`, and
near it neither trace lies inside the other, since `Y` leaves `X` on the other side. There are
infinitely many such points.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open QuantumZipper renaming H → uhp
open SupercriticalConformalCovariance (IsConformalBijection)
open scoped NNReal ENNReal Real

namespace IGBlueprint.PrintedIV

variable {Ω : Type} [MeasurableSpace Ω]

/-- **Crossing lines.** Every component of the complement of the two traces which is not a component of
the complement of one of them has finitely many exceptional prime ends: at every other one the map has
a limit, near which one of the traces, as far as it lies in the closure of the component, is inside the
other one. -/
theorem crossing_lines_finite_exceptional_ends (P : Measure Ω) [IsProbabilityMeasure P]
    (k x y θ φ : ℝ) (hk : 0 < k) (hk4 : k < 4) (b : Steps) (hb : b.valid)
    (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (η : Ω → ℝ≥0 → ℂ) (ζ : Ω → ℝ≥0∞)
    (hη : InteractingSLE.IsFlowLine k b.value b.changes x θ P h η ζ)
    (η' : Ω → ℝ≥0 → ℂ) (ζ' : Ω → ℝ≥0∞)
    (hη' : InteractingSLE.IsFlowLine k b.value b.changes y φ P h η' ζ')
    (hxy : x < y) (hθφ : θ < φ) (hφθ : φ < θ + Real.pi) :
    ∀ᵐ ω ∂P,
      let A : Set ℂ := η ω '' {t : ℝ≥0 | (t : ℝ≥0∞) ≤ ζ ω}
      let B : Set ℂ := η' ω '' {t : ℝ≥0 | (t : ℝ≥0∞) ≤ ζ' ω}
      ∀ z₀ ∈ H \ (A ∪ B),
        connectedComponentIn (H \ (A ∪ B)) z₀ ≠ connectedComponentIn (H \ A) z₀ →
        connectedComponentIn (H \ (A ∪ B)) z₀ ≠ connectedComponentIn (H \ B) z₀ →
        let C : Set ℂ := connectedComponentIn (H \ (A ∪ B)) z₀
        ∀ f : ℂ → ℂ, IsConformalBijection f (ball 0 1) C →
          ∃ E : Set ℂ, E.Finite ∧ ∀ q ∈ sphere (0 : ℂ) 1, q ∉ E →
            ∃ p : ℂ, Tendsto f (𝓝[ball 0 1] q) (𝓝 p) ∧
              ((p ∈ B ∪ {z : ℂ | z.im = 0} ∧ ∃ r > 0, A ∩ closure C ∩ ball p r ⊆ B) ∨
                (p ∈ A ∪ {z : ℂ | z.im = 0} ∧ ∃ r > 0, B ∩ closure C ∩ ball p r ⊆ A)) := by
  sorry

end IGBlueprint.PrintedIV
