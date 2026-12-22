import IGBlueprint.Lib.N27_1Record
import IGBlueprint.Lib.N27_1History
import IGBlueprint.Lib.N27_1Bridge
import IGBlueprint.Lib.N27_1CollarRef

/-! 27.1: an individual stopping time is a measurable function of the ray. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

theorem StopFactor {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {V : Window} {X : Ω → Ray} {T : Ω → ℝ}
    (hc : ∀ᵐ x ∂P, ∀ i, X x i ∈ N20_0.planeCont)
    (ht : Ray.individual V P X T) :
    ∃ τ : Ray → ℝ, Measurable τ ∧ ∀ᵐ x ∂P, T x = τ (X x) := by

  obtain ⟨τ, hτ, he⟩ := exists_factor_of_recordStop (P := P) (X := X) (past := Ray.history V)
    (S := {r : Ray | ∀ i, r i ∈ N20_0.planeCont}) hc
    (p' := fun r t => historyReadW V (r, t))
    (fun t => (measurable_historyReadW V).comp (measurable_id.prodMk measurable_const))
    (fun r hr t => history_eq_historyReadW V hr t) ht.1
  exact ⟨τ, hτ, he⟩

end IGBlueprint.Lib.N27_1
