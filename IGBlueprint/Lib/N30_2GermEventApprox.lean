import IGBlueprint.Lib.N30_2JointContainment
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! A sequence of replayed joint record/window events which agrees
eventually almost surely with the germ event preserves its integral
against integrable conditional noise. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N30_2GermEventApprox

/-- Eventual agreement of indicators and dominated convergence give
the exact germ-event integral from joint-observation integrals. -/
theorem integral_zero_of_eventually_events {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y : Ω → ℝ} (hY : Integrable Y μ) {B : Set Ω} (hB : MeasurableSet B) {Bₙ : ℕ → Set Ω}
    (hBn : ∀ n, MeasurableSet (Bₙ n)) (hInt : ∀ n, ∫ ω in Bₙ n, Y ω ∂μ = 0)
    (hae : ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, ω ∈ Bₙ n ↔ ω ∈ B) : ∫ ω in B, Y ω ∂μ = 0 := by
  have hF : ∀ n, AEStronglyMeasurable ((Bₙ n).indicator Y) μ := fun n => hY.aestronglyMeasurable.indicator (hBn n)
  have hbound (n : ℕ) : ∀ᵐ ω ∂μ, ‖(Bₙ n).indicator Y ω‖ ≤ ‖Y ω‖ := ae_of_all _ fun ω => by
    by_cases hω : ω ∈ Bₙ n <;> simp [hω]
  have hlim : ∀ᵐ ω ∂μ, Tendsto (fun n => (Bₙ n).indicator Y ω) atTop (𝓝 (B.indicator Y ω)) := by
    filter_upwards [hae] with ω hω
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hω] with n hn
    by_cases hw : ω ∈ B <;> simp [hw,hn,hn.mpr]
  have ht := tendsto_integral_of_dominated_convergence (fun ω => ‖Y ω‖) hF hY.norm hbound hlim
  have he (n : ℕ) : ∫ ω, (Bₙ n).indicator Y ω ∂μ = 0 := by rw [integral_indicator (hBn n),hInt n]
  simp only [he,integral_indicator hB] at ht
  exact (tendsto_nhds_unique ht tendsto_const_nhds).trans rfl

end IGBlueprint.Lib.N30_2GermEventApprox
