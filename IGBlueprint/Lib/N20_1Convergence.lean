import IGBlueprint.Lib.N20_1P
import IGBlueprint.Lib.RMkFamily

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N20_1

open IGBlueprint

/-- The restart argument upgrades a uniform positive probability of a compact tip tail to
almost-sure convergence, for any initial sided gap. -/
theorem ae_tip_of_positive (q ρ μ : ℝ) (hq : 0 < q) (hρ : -2 < ρ)
    (hpositive : ∃ b : ℝ, 0 ≤ b ∧ b < 1 ∧ ∃ p : ℝ≥0∞, 0 < p ∧ ∃ M : Set Radial,
      MeasurableSet M ∧ (∀ r ∈ M, Continuous r.W → N20_1Z.TipSmall b r) ∧
        ∀ w x, x ∈ Icc (0 : ℝ) (2 * π) → p ≤ OneRadial q ρ μ w x M) :
    ∀ w x, x ∈ Icc (0 : ℝ) fullTurn → ∀ᵐ r ∂OneRadial q ρ μ w x,
      Tendsto r.tip atTop (𝓝 0) :=
  N20_1Z.ae_tendsto_tip q ρ μ (fun _ _ hx => N20_1G.prob hρ hx)
    (fun _ _ hx => RMk.radialMarkov_one hq hρ hx) (fun _ _ hx => N20_1G.good hq hρ hx) hpositive

/-- Convergence on both clocks, given the positive-probability radial events and existence
of the stationary whole-plane law. These are the remaining inputs to the frozen node. -/
theorem n20_1_of_positive (q ρ μ : ℝ) (hq : 0 < q) (hρ : -2 < ρ)
    (hpositive : ∀ μ' : ℝ, ∃ b : ℝ, 0 ≤ b ∧ b < 1 ∧ ∃ p : ℝ≥0∞, 0 < p ∧ ∃ M : Set Radial,
      MeasurableSet M ∧ (∀ r ∈ M, Continuous r.W → N20_1Z.TipSmall b r) ∧
        ∀ w x, x ∈ Icc (0 : ℝ) (2 * π) → p ≤ OneRadial q ρ μ' w x M)
    (hcompact : ρ < avoid q → ∃ p : ℝ≥0∞, 0 < p ∧ ∃ M : Set Radial, MeasurableSet M ∧
      (∀ r ∈ M, Continuous r.W → ∃ t : ℕ, closure (r.dom t) ⊆ D) ∧
        ∀ w x, x ∈ Icc (0 : ℝ) (2 * π) → p ≤ OneRadial q ρ μ w x M)
    (hplane : ∃ P, PlaneLaw q ρ μ P) :
    (∀ w x, x ∈ Icc (0 : ℝ) fullTurn → ∀ᵐ r ∂OneRadial q ρ μ w x,
      Tendsto r.tip atTop (𝓝 0) ∧
        (ρ < avoid q → ∃ t, IsCompact (closure (r.dom t)) ∧ closure (r.dom t) ⊆ D)) ∧
    ∀ᵐ a ∂wpLaw q ρ μ, Tendsto (pt ∘ a.η) atTop (𝓝 pole) := by
  have htip (μ' : ℝ) := ae_tip_of_positive q ρ μ' hq hρ (hpositive μ')
  constructor
  · intro w x hx
    by_cases h : ρ < avoid q
    · have hdom := N20_1Z.ae_compact q ρ μ (fun _ _ hx => N20_1G.prob hρ hx)
        (fun _ _ hx => RMk.radialMarkov_one hq hρ hx) (fun _ _ hx => N20_1G.good hq hρ hx)
        (hcompact h) w x hx
      filter_upwards [htip μ w x hx, hdom] with r hr hd
      exact ⟨hr, fun _ => hd⟩
    · exact (htip μ w x hx).mono fun _ hr => ⟨hr, fun h' => (h h').elim⟩
  · exact N20_1P.ray_of_disk hq hρ (Classical.epsilon_spec hplane) (htip (-μ))

end IGBlueprint.Lib.N20_1
