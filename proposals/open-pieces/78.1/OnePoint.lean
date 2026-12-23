import IGBlueprint.Couplings

/-! # 78.1: a one-point estimate for flow lines, uniform over the words

Used for the second moment of the change of the mean along a flow line (`flowMean`), uniformly over the chambers of a path. -/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.E3

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Real Classical

/-- The uniform interior one-point estimate, for any number of force points with bounded cumulative weights. -/
theorem flowLine_one_point (q : ℝ) (hq : q ∈ Ioo (0 : ℝ) 4) (M : ℝ) : ∃ K : ℝ≥0, ∀ w : Word, w.ready →
    (∀ s r, |w.cum s r| ≤ M) → ∀ S : Set Sph, IsClosed S → ∀ z ∈ QuantumZipper.H,
      ∫⁻ c, ENNReal.ofReal (Real.log (z.im / Metric.infDist z (pt ⁻¹' c.trace)))
        ∂(paired q w).map (fun x => x.1.through S) ≤ K := by
  sorry

end IGBlueprint.E3
