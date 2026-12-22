import IGBlueprint.Lib.N27_1_StopFactor

/-! 27.1: recovered marks are measurable functions of the ray. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

theorem MarkFactor {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {V : Window} {X : Ω → Ray} {T : Ω → ℝ}
    (hc : ∀ᵐ x ∂P, ∀ i, X x i ∈ N20_0.planeCont)
    (ht : Ray.individual V P X T)
    {s : Ω → ℝ} {i : Ω → ℕ → ℕ}
    (hr : Recovers P (Ray.markedRecord V X T) (fun x => (s x,i x))) :
    ∃ g : Ray → ℝ × (ℕ → ℕ), Measurable g ∧ ∀ᵐ x ∂P, (s x,i x) = g (X x) := by

  obtain ⟨τ, hτ, he⟩ := StopFactor hc ht
  exact exists_factor_of_recovers (P := P) (X := X) (T := T) (hist := Ray.history V)
    (Yv := fun x => (s x, i x)) hr hτ he (S := {r : Ray | ∀ i, r i ∈ N20_0.planeCont}) hc
    (h' := historyReadW V) (measurable_historyReadW V)
    (fun r hr' t => history_eq_historyReadW V hr' t)

end IGBlueprint.Lib.N27_1
