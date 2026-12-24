import IGBlueprint.Boundary
import InteractingSLE.Spec.Sec6.Prop61BExplored

/-!
# Two boundary flow lines which do not cross: the prime ends of a component between them

For two flow lines of one field from points of the real line, ordered so that they do not cross, a
component of the complement of the two traces which is not a component of the complement of either one
has only finitely many exceptional prime ends: at every other prime end the chart has a limit on one of
the traces or on the real line, and near that point the union of the two traces is that one trace.

The conclusion is the geometric part of the premise of
`InteractingSLE.Sec6.ae_eqOn_component_union_of_tendsto_global`. A component which is a component of the
complement of one trace needs no prime ends (`InteractingSLE.Sec6.ae_eqOn_of_union_of_components`).

Open: the proof is missing.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open QuantumZipper (H)
open SupercriticalConformalCovariance (IsConformalBijection)
open scoped NNReal ENNReal Real

namespace IGBlueprint.PrintedIV

variable {Ω : Type} [MeasurableSpace Ω]

/-- **Finitely many exceptional prime ends of a component between two flow lines.** `A` and `B` are the
whole traces of the two lines. The hypothesis `hord` orders the lines so that they do not cross: the line
starting further to the left has the larger or equal angle (from a common start point the angles are
arbitrary). `z₀` lies in a component of `ℍ ∖ (A ∪ B)` which is neither a component of `ℍ ∖ A` nor of
`ℍ ∖ B`. -/
theorem two_lines_finite_exceptional_ends (P : Measure Ω) [IsProbabilityMeasure P]
    (k x y θ φ : ℝ) (hk : 0 < k) (hk4 : k < 4) (b : Steps) (hb : b.valid)
    (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (η : Ω → ℝ≥0 → ℂ) (ζ : Ω → ℝ≥0∞)
    (hη : InteractingSLE.IsFlowLine k b.value b.changes x θ P h η ζ)
    (η' : Ω → ℝ≥0 → ℂ) (ζ' : Ω → ℝ≥0∞)
    (hη' : InteractingSLE.IsFlowLine k b.value b.changes y φ P h η' ζ')
    (hord : (x < y → φ ≤ θ) ∧ (y < x → θ ≤ φ)) :
    ∀ᵐ ω ∂P,
      let A : Set ℂ := η ω '' {t : ℝ≥0 | (t : ℝ≥0∞) ≤ ζ ω}
      let B : Set ℂ := η' ω '' {t : ℝ≥0 | (t : ℝ≥0∞) ≤ ζ' ω}
      ∀ z₀ ∈ H \ (A ∪ B),
        connectedComponentIn (H \ (A ∪ B)) z₀ ≠ connectedComponentIn (H \ A) z₀ →
        connectedComponentIn (H \ (A ∪ B)) z₀ ≠ connectedComponentIn (H \ B) z₀ →
        ∀ f : ℂ → ℂ,
          IsConformalBijection f (ball 0 1) (connectedComponentIn (H \ (A ∪ B)) z₀) →
          ∃ E : Set ℂ, E.Finite ∧ ∀ q ∈ sphere (0 : ℂ) 1, q ∉ E →
            ∃ p : ℂ, Tendsto f (𝓝[ball 0 1] q) (𝓝 p) ∧
              ((p ∈ B ∪ {z : ℂ | z.im = 0} ∧ ∃ r > 0, A ∩ ball p r ⊆ B) ∨
                (p ∈ A ∪ {z : ℂ | z.im = 0} ∧ ∃ r > 0, B ∩ ball p r ⊆ A)) := by
  sorry

end IGBlueprint.PrintedIV
