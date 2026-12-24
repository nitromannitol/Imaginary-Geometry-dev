import IGBlueprint.Lib.G19BankPoints
import IGBlueprint.Lib.PrintedG19Limits

/-!
Imaginary Geometry IV, node G19, unbounded components: all but countably many real points of the chart
of a component of the complement are points of an open bank of one requested line.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV

open IGBlueprint

variable {n m : ℕ} {Ω : Type} [MeasurableSpace Ω] {d : Survey n}

/-- All but countably many real points of the chart of a component are points of an open bank of one requested line:
there the hypotheses of `prescriptions` hold. -/
theorem bank_points (P : Measure Ω) (r : SurveyRun d m Ω) (hr : r.legal P) (hU : d.b.U = ⊤) (ho : d.ordinary)
    (hg : r.geometric P) (ha : r.allLabels P) :
    ∀ᵐ x ∂P.restrict r.positive, ∀ f : ℂ → ℂ, DifferentiableOn ℂ f H → InjOn f H →
      (∃ z ∈ points (r.complement x), f '' H = connectedComponentIn (points (r.complement x)) z) →
      ∃ E : Set ℝ, E.Countable ∧ ∀ u ∉ E, ∃ j : Fin m, ∃ t : ℚ, (r.s x j).atCut.containsTime t ∧
        let i := (r.s x j).label
        let U := around d.b.U (d.z i)
        let e := (Ray.atClock U (r.γ x i) t).addIndex (-r.origin x)
        Ray.live U (r.γ x i) t ∧ e.freshTip t ∧
          ∃ g : ℂ → ℂ, ∃ R > (0 : ℝ), ContinuousOn g (closure (halfDisk R)) ∧ InjOn g (closure (halfDisk R)) ∧
            DifferentiableOn ℂ g (halfDisk R) ∧ (∀ w ∈ halfDisk R, g w = f (w + u)) ∧
            ∀ y ∈ Ioo (-R) R, g y - d.z i ∈ e.trace t := by
  exact Lib.G19.bank_points_of_finite_limits
    (fun η hc ht f hfd hfi hV => by exact finite_limits η hc ht f hfd hfi hV)
    P r hr hU ho hg ha

end IGBlueprint.PrintedIV
