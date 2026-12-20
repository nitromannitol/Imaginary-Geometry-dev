import IGBlueprint.Lib.KoebeAreaBound

set_option autoImplicit false
noncomputable section

open MeasureTheory Set

namespace IGBlueprint.Lib.N20_0

/-- Existence of the stationary plane law yields the sharp exterior estimates on the
original capacity clock. -/
theorem ae_radius_of_planeLaw {q ρ μ : ℝ} (hLaw : ∃ P, PlaneLaw q ρ μ P) :
    ∀ᵐ a ∂wpLaw q ρ μ, ∀ t : ℝ,
      (∀ z : ℂ, pt z ∉ a.domain t → ‖z‖ ≤ 4 * Real.exp t) ∧
      (∀ z ∈ closure D, z ≠ 0 →
        ‖value (a.inv t (pt z)) - (Real.exp t : ℂ) / z‖ ≤ 5 * Real.exp t) := by
  have hwp : PlaneLaw q ρ μ (wpLaw q ρ μ) := Classical.epsilon_spec hLaw
  exact hwp.2.1.mono fun _ ha => KoebeAreaBound.generated_exterior_estimates ha.1

end IGBlueprint.Lib.N20_0
