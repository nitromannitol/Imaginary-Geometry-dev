import IGBlueprint.Lib.N25_1FinSp
import InteractingSLE.Spec.Sec6.CutoffEnergy

/-!
# Node 25.1: finite sets are polar

With the logarithmic cutoffs: a test function may be changed by a small amount of energy so that it
vanishes near finitely many points (`finite_points`), and there are test functions of small energy
equal to one on a given disk (`exists_plateau`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric TopologicalSpace
open scoped Real ENNReal ContDiff

namespace IGBlueprint.Lib.N25_1Fin

open LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm InteractingSLE.Sec6

theorem contDiff_logCutoff {p : ℂ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ContDiff ℝ ∞ (logCutoff p r) := by
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  by_cases hz : z = p
  · have h1 : logCutoff p r =ᶠ[𝓝 z] fun _ => 1 := by
      filter_upwards [Metric.ball_mem_nhds z hr0] with w hw
      refine logCutoff_eq_one hr0 hr1 ?_
      rw [← hz, ← dist_eq_norm]; exact (mem_ball.1 hw).le
    exact contDiffAt_const.congr_of_eventuallyEq h1
  · have h1 : logCutoff p r =ᶠ[𝓝 z] fun w => cutProfile (logVar p r w) := by
      filter_upwards [isOpen_ne.mem_nhds hz] with w hw
      exact ite_eq_right hw
    refine ContDiffAt.congr_of_eventuallyEq ?_ h1
    have h2 : ContDiff ℝ ∞ cutProfile := by
      show ContDiff ℝ ∞ fun s : ℝ => Real.smoothTransition ((s - 1) / 3)
      exact Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
    have h3 : ContDiffAt ℝ ∞ (fun w : ℂ => ‖w - p‖ ^ 2) z :=
      ((contDiff_id.sub contDiff_const).norm_sq ℝ).contDiffAt
    have h4 : ‖z - p‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 hz))
    have h5 : ContDiffAt ℝ ∞ (logVar p r) z :=
      contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_const.mul (h3.log h4).neg))
    exact h2.contDiffAt.comp z h5

theorem logCutoff_eq_zero {p : ℂ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {z : ℂ}
    (hz : 1 ≤ ‖z - p‖) : logCutoff p r z = 0 := by
  have hne : z ≠ p := fun h => by rw [h, sub_self, norm_zero] at hz; linarith
  unfold logCutoff
  rw [ite_eq_right hne]
  exact cutProfile_eq_zero (logVar_le_one hr0 hr1 hz)

theorem compact_logCutoff {p : ℂ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    HasCompactSupport (logCutoff p r) :=
  HasCompactSupport.intro (isCompact_closedBall p 1) fun z hz =>
    logCutoff_eq_zero hr0 hr1 (by
      rw [mem_closedBall, dist_eq_norm] at hz; exact (not_le.1 hz).le)

/-- The energy integral of the cutoffs tends to zero. -/
theorem tendsto_energy (p : ℂ) :
    Tendsto (fun r => ∫ z, ‖fderiv ℝ (logCutoff p r) z‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨D, hD0, hD⟩ := exists_bound_deriv_cutProfile
  have h1 : Tendsto (fun r : ℝ => 18 * π * D ^ 2 / -Real.log r) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
  refine squeeze_zero' (Eventually.of_forall fun r => integral_nonneg fun z => sq_nonneg _) ?_ h1
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos)]
    with r hr0 hr1
  have hr0' : 0 < r := hr0
  have hr1' : r < 1 := hr1
  have hL : 0 < -Real.log r := neg_pos.2 (Real.log_neg hr0' hr1')
  have e : (fun z => ‖fderiv ℝ (logCutoff p r) z‖ ^ 2) = fun z => ‖logCutoffDeriv p r z‖ ^ 2 :=
    funext fun z => by rw [(hasFDerivAt_logCutoff hr0' hr1' z).fderiv]
  rw [e, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z => sq_nonneg _)
    ((continuous_logCutoffDeriv hr0' hr1').norm.pow 2).aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) (lintegral_logCutoffDeriv_le hD p hr0' hr1')

/-- Pointwise bound for the product with a cutoff. -/
theorem prod_bound {f g : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hg0 : ∀ z, 0 ≤ g z) {C C' : ℝ} (hC : ∀ z, ‖f z‖ ≤ C) (hC' : ∀ z, ‖fderiv ℝ f z‖ ≤ C') (z : ℂ) :
    ‖fderiv ℝ (fun w => f w * g w) z‖ ^ 2 ≤
      2 * C ^ 2 * ‖fderiv ℝ g z‖ ^ 2 + 2 * C' ^ 2 * g z ^ 2 := by
  have h5 : fderiv ℝ (fun w => f w * g w) z = f z • fderiv ℝ g z + g z • fderiv ℝ f z :=
    fderiv_fun_mul (hf.differentiable (by simp) z) (hg.differentiable (by simp) z)
  rw [h5]
  have h6 := norm_add_le (f z • fderiv ℝ g z) (g z • fderiv ℝ f z)
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (hg0 z)] at h6
  have a1 := mul_le_mul_of_nonneg_right (hC z) (norm_nonneg (fderiv ℝ g z))
  have a2 := mul_le_mul_of_nonneg_left (hC' z) (hg0 z)
  have a4 := pow_le_pow_left₀ (norm_nonneg _) (h6.trans (add_le_add a1 a2)) 2
  refine a4.trans ?_
  nlinarith [sq_nonneg (C * ‖fderiv ℝ g z‖ - g z * C')]

theorem small_radii : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ r < 1 := by
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos)]
    with r hr0 hr1 using ⟨hr0, hr1⟩

/-- The cutoffs tend to zero in mean square. -/
theorem tendsto_sq_cutoff (p : ℂ) :
    Tendsto (fun r => ∫ z, logCutoff p r z ^ 2) (𝓝[>] 0) (𝓝 0) := by
  have h3 : Tendsto (fun r => ∫ z, logCutoff p r z ^ 2) (𝓝[>] 0) (𝓝 (∫ _ : ℂ, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      ((closedBall p 1).indicator fun _ => 1) ?_ ?_ ?_ ?_
    · filter_upwards [small_radii] with r hr
      exact ((contDiff_logCutoff hr.1 hr.2).continuous.pow 2).aestronglyMeasurable
    · filter_upwards [small_radii] with r hr
      refine ae_of_all _ fun z => ?_
      by_cases hz : z ∈ closedBall p 1
      · rw [indicator_of_mem hz, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_one₀ (logCutoff_nonneg z) (logCutoff_le_one z)
      · rw [indicator_of_notMem hz, logCutoff_eq_zero hr.1 hr.2 (by
          rw [mem_closedBall, dist_eq_norm] at hz; exact (not_le.1 hz).le)]
        simp
    · exact (integrable_indicator_iff measurableSet_closedBall).2
        (integrableOn_const measure_closedBall_lt_top.ne)
    · have h0 : ∀ᵐ z : ℂ, z ≠ p := by simp [ae_iff, measure_singleton]
      filter_upwards [h0] with z hz
      simpa using (tendsto_logCutoff_zero hz).pow 2
  simpa using h3

theorem integrable_energy {g : ℂ → ℝ} (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    Integrable fun z => ‖fderiv ℝ g z‖ ^ 2 := by
  have h1 : Continuous fun z => ‖fderiv ℝ g z‖ ^ 2 := (hg.continuous_fderiv (by simp)).norm.pow 2
  refine h1.integrable_of_hasCompactSupport ?_
  have h2 : HasCompactSupport (fderiv ℝ g) := hgc.fderiv (𝕜 := ℝ)
  refine HasCompactSupport.intro h2.isCompact fun z hz => ?_
  rw [image_eq_zero_of_notMem_tsupport hz, norm_zero]
  exact zero_pow two_ne_zero

theorem integrable_sq {g : ℂ → ℝ} (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    Integrable fun z => g z ^ 2 := by
  have h1 : Continuous fun z => g z ^ 2 := hg.continuous.pow 2
  refine h1.integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.intro hgc.isCompact fun z hz => ?_
  rw [image_eq_zero_of_notMem_tsupport hz]
  exact zero_pow two_ne_zero

/-- The product with a cutoff is small. -/
theorem tendsto_prod {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (p : ℂ) :
    Tendsto (fun r => ∫ z, ‖fderiv ℝ (fun w => f w * logCutoff p r w) z‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, hC⟩ := hfc.exists_bound_of_continuous hf.continuous
  obtain ⟨C', hC'⟩ := (hfc.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    (hf.continuous_fderiv (by simp))
  have h4 : Tendsto (fun r => 2 * C ^ 2 * (∫ z, ‖fderiv ℝ (logCutoff p r) z‖ ^ 2) +
      2 * C' ^ 2 * ∫ z, logCutoff p r z ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have := ((tendsto_energy p).const_mul (2 * C ^ 2)).add
      ((tendsto_sq_cutoff p).const_mul (2 * C' ^ 2))
    rwa [mul_zero, mul_zero, add_zero] at this
  refine squeeze_zero' (Eventually.of_forall fun r => integral_nonneg fun z => sq_nonneg _) ?_ h4
  filter_upwards [small_radii] with r hr
  have hl := contDiff_logCutoff (p := p) hr.1 hr.2
  have hlc := compact_logCutoff (p := p) hr.1 hr.2
  have i1 := (integrable_energy hl hlc).const_mul (2 * C ^ 2)
  have i2 := (integrable_sq hl hlc).const_mul (2 * C' ^ 2)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add i1 i2]
  exact integral_mono_of_nonneg (ae_of_all _ fun z => sq_nonneg _) (i1.add i2)
    (ae_of_all _ (prod_bound hf hl logCutoff_nonneg hC hC'))

end IGBlueprint.Lib.N25_1Fin
