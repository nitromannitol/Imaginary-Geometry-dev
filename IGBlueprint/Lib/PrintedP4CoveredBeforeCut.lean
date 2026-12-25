import IGBlueprint.Lib.PrintedR4A

/-!
The covering of a flow line from the real line, before it cuts off the singularity, by countably many
ordinary lines, with the sheet on which each stretch is read.

To be proved for every `SingularLine` (`k` flowing, `-chi k < α`, `0 < z.im`, `b` valid, the field with
the law `gffLaw hWin (mirrorMean b α β z)`).
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical NNReal ENNReal

namespace IGBlueprint.PrintedIV

open IGBlueprint

/-- `L` is the continuous logarithm of `η - z` before `ζ`, started from the principal one at time `0`.
Every compact stretch of positive times before `ζ` on which `η` is off the real line runs, under an
increasing change of clock, along one of countably many ordinary lines of the moved field, whose own
logarithm is `L` there. -/
def CoveredBeforeCut (κ α β : ℝ) (b : Steps) (x θ : ℝ) (z : ℂ) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (h : Ω → HField) (η : Ω → ℝ≥0 → ℂ) (ζ : Ω → ℝ≥0∞) : Prop :=
  let p := Seed.flow κ α β
  let V := around hWin z
  let moved : Background := .proper V (fun w => mirrorMean b α β z (w + z))
  ∃ u : ℕ → ℂ, (∀ i, Complex.exp (u i) ∈ points V) ∧
    ∀ᵐ ω ∂P,
      let C := fun i => offGraph moved p (u i) (θ * chi κ) (moveField V z 0 (h ω))
      ∃ L : ℝ → ℂ, ContinuousOn L {q | 0 ≤ q ∧ ENNReal.ofReal q < ζ ω} ∧
        L 0 = Complex.log ((x : ℂ) - z) ∧
        (∀ q : ℝ, 0 ≤ q → ENNReal.ofReal q < ζ ω → Complex.exp (L q) = η ω q.toNNReal - z) ∧
        ∀ s t : ℝ, 0 < s → s < t → ENNReal.ofReal t < ζ ω →
          (∀ q ∈ Icc s t, 0 < (η ω q.toNNReal).im) →
          ∃ (i : ℕ) (ψ : ℝ → ℝ), StrictMonoOn ψ (Icc s t) ∧ ContinuousOn ψ (Icc s t) ∧
            0 < ψ s ∧ ∀ q ∈ Icc s t, (C i).u (ψ q) = L q

end IGBlueprint.PrintedIV
