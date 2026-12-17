import IGBlueprint.Lib.N1_1Escape
import IGBlueprint.Lib.N1_1Exit
import IGBlueprint.Lib.N1_1Localization

/-! Sampling a continuous process with local test martingales at the first of
a physical-time deadline, a control exit and a small gap. Only boundedness
up to the chosen stop is used, not a bound on its logarithmic time. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
namespace IGBlueprint.Lib.N1_1.GapCutoff

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} {M Y : ℝ≥0 → Ω → ℝ}

theorem centered_at_stop (hc : ∀ ω, Continuous (M · ω)) (h0 : ∀ ω, M 0 ω = 0)
    (hy : ∀ ω, Continuous (Y · ω))
    (hm : ∀ k : ℝ≥0, Martingale (fun t ω => M (min t (exitT Y k ω)) ω) 𝓕 P)
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime 𝓕 (fun ω => (τ ω : WithTop ℝ≥0)))
    {C : ℝ} (hb : ∀ᵐ ω ∂P, ∀ s ≤ τ ω, ‖M s ω‖ ≤ C) :
    Integrable (fun ω => M (τ ω) ω) P ∧ (∫ ω, M (τ ω) ω ∂P) = 0 := by
  let V (n : ℕ) (ω : Ω) := M (min (min (n : ℝ≥0) (τ ω)) (exitT Y n ω)) ω
  have hi (n : ℕ) : Integrable (V n) P ∧ (∫ ω, V n ω ∂P) = 0 := by
    have h := InteractingSLE.Martingale.stoppedProcess_of_rightContinuous (hm n)
      (fun ω t => ((hc ω).comp (continuous_id.min continuous_const)).continuousAt.continuousWithinAt) hτ
    have he : stoppedProcess (fun t ω => M (min t (exitT Y n ω)) ω)
        (fun ω => (τ ω : WithTop ℝ≥0)) n = V n :=
      funext fun ω => stoppedProcess_coe _ τ _ ω
    refine ⟨he ▸ h.integrable _,?_⟩
    have hmean := h.setIntegral_eq (show (0 : ℝ≥0) ≤ n from bot_le) MeasurableSet.univ
    rw [he] at hmean
    simpa only [setIntegral_univ,stoppedProcess_coe,zero_min,h0,integral_zero] using hmean.symm
  have hconv : ∀ ω, Tendsto (fun n => V n ω) atTop (𝓝 (M (τ ω) ω)) := by
    intro ω
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(tendsto_exitT hy ω).eventually (eventually_ge_atTop (τ ω)),
      (tendsto_natCast_atTop_atTop (R := ℝ≥0)).eventually (eventually_ge_atTop (τ ω))] with n h₁ h₂
    simp only [V,min_eq_right h₂,min_eq_left h₁]
  have hb' (n : ℕ) : ∀ᵐ ω ∂P, ‖V n ω‖ ≤ C :=
    hb.mono fun ω h => h _ ((min_le_left _ _).trans (min_le_right _ _))
  have hmeas : AEStronglyMeasurable (fun ω => M (τ ω) ω) P :=
    aestronglyMeasurable_of_tendsto_ae _ (fun n => (hi n).1.aestronglyMeasurable)
      (Eventually.of_forall hconv)
  refine ⟨Integrable.of_bound hmeas C (hb.mono fun ω h => h _ le_rfl),?_⟩
  have hl := tendsto_integral_of_dominated_convergence (μ := P) (fun _ => C)
    (fun n => (hi n).1.aestronglyMeasurable) (integrable_const _) hb' (Eventually.of_forall hconv)
  exact tendsto_nhds_unique hl (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (hi n).2.symm))

end IGBlueprint.Lib.N1_1.GapCutoff
