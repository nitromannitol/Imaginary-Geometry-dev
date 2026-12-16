import IGBlueprint.Lib.GapEqn

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

/-! # Strong existence for the radial gap equation

For a pre-Brownian motion `B` with continuous paths, `a > 0`, `x ∈ [0, 2π]` and any `m, e`, almost
surely the limit path `gLim a m e x B` takes values in `[0, 2π]`, has no collision time and solves
`X_t = x + e B_t + ∫₀ᵗ (a cot(X/2) - m)` for all `t` (`ae_gapSolution`). It is adapted to every
filtration to which `B` is adapted (`gLim_measurable`). -/

namespace IGBlueprint.Lib.GapSol

open InteractingSLE.Bessel IGBlueprint.Lib.GapPath IGBlueprint.Lib.GapTest
  IGBlueprint.Lib.GapEst IGBlueprint.Lib.GapLimit IGBlueprint.Lib.GapFatou
  IGBlueprint.Lib.GapProps IGBlueprint.Lib.GapEqn

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
variable {a m e x : ℝ}

theorem measurable_Yv (hBm : ∀ r, Measurable (B r)) (hBc : ∀ ω, Continuous (B · ω))
    (ha : 0 < a) (η : ℝ) (t : ℝ≥0) : Measurable (Yv a m e x B η t) := by
  have hpi := pi_gt_two
  exact Measurable.liminf fun n => (gJ_measurable hBm hBc ha.le (eps_pos ha n)
    (by linarith [eps_le_pi (m := m) (e := e) ha n]) η t).ennreal_ofReal

theorem lintegral_Yv_le (hB : IsPreBrownianReal B P) (hBc : ∀ ω, Continuous (B · ω))
    (hBm : ∀ r, Measurable (B r)) (ha : 0 < a) (hx : x ∈ Icc 0 (2 * π)) {η : ℝ} (hη0 : 0 < η)
    (hη : η ≤ gLvl a m e) (t : ℝ≥0) :
    ∫⁻ ω, Yv a m e x B η t ω ∂P
      ≤ ENNReal.ofReal (48 / gExp a e * (2 * η) ^ (1 - gExp a e) * gR P B a m e x t) := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have hpi := pi_gt_two
  refine (lintegral_liminf_le fun n => (gJ_measurable hBm hBc ha.le (eps_pos ha n)
    (by linarith [eps_le_pi (m := m) (e := e) ha n]) η t).ennreal_ofReal).trans ?_
  refine liminf_le_of_frequently_le' (Eventually.frequently ?_)
  filter_upwards [(tendsto_eps (m := m) (e := e) ha).eventually (ge_mem_nhds hη0)] with n hn
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_gJ hBm hBc ha.le (eps_pos ha n)
    (by linarith [eps_le_pi (m := m) (e := e) ha n]) η t)
    (ae_of_all _ fun ω => gJ_nonneg _ _ ω)]
  exact ENNReal.ofReal_le_ofReal (integral_gJ_le hB hBc hBm ha hx (eps_pos ha n) hn hη t)

theorem tendsto_bound (ha : 0 < a) (R : ℝ) :
    Tendsto (fun k => ENNReal.ofReal (48 / gExp a e * (2 * eps a m e k) ^ (1 - gExp a e) * R))
      atTop (𝓝 0) := by
  have hp1 := gExp_lt_one (e := e) ha
  have h2 : Tendsto (fun k => 2 * eps a m e k) atTop (𝓝 0) := by
    simpa using (tendsto_eps (m := m) (e := e) ha).const_mul 2
  have h3 := ((Real.continuousAt_rpow_const 0 (1 - gExp a e) (Or.inr (by linarith))).tendsto).comp
    h2
  rw [Real.zero_rpow (by linarith)] at h3
  have h4 := (h3.const_mul (48 / gExp a e)).mul_const R
  rw [mul_zero, zero_mul] at h4
  have h5 := (ENNReal.continuous_ofReal.tendsto 0).comp h4
  rw [ENNReal.ofReal_zero] at h5
  exact h5

theorem ae_liminf_Yv_eq_zero (hB : IsPreBrownianReal B P) (hBc : ∀ ω, Continuous (B · ω))
    (hBm : ∀ r, Measurable (B r)) (ha : 0 < a) (hx : x ∈ Icc 0 (2 * π)) :
    ∀ᵐ ω ∂P, ∀ N : ℕ, liminf (fun k => Yv a m e x B (eps a m e k) (N : ℝ≥0) ω) atTop = 0 := by
  rw [ae_all_iff]
  intro N
  have hm : Measurable fun ω => liminf (fun k => Yv a m e x B (eps a m e k) (N : ℝ≥0) ω) atTop :=
    Measurable.liminf fun k => measurable_Yv hBm hBc ha _ _
  have hle : ∫⁻ ω, liminf (fun k => Yv a m e x B (eps a m e k) (N : ℝ≥0) ω) atTop ∂P ≤ 0 := by
    refine (lintegral_liminf_le fun k => measurable_Yv hBm hBc ha _ _).trans ?_
    rw [← (tendsto_bound (m := m) (e := e) ha (gR P B a m e x N)).liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall fun k =>
      lintegral_Yv_le hB hBc hBm ha hx (eps_pos ha k) (eps_le ha k) _)
  exact (lintegral_eq_zero_iff hm).1 (le_antisymm hle bot_le)

theorem ae_fin0 (hB : IsPreBrownianReal B P) (hBc : ∀ ω, Continuous (B · ω))
    (hBm : ∀ r, Measurable (B r)) (ha : 0 < a) (hx : x ∈ Icc 0 (2 * π)) :
    ∀ᵐ ω ∂P, Fin0 a m e x B ω := by
  have hY : ∀ᵐ ω ∂P, ∀ N : ℕ, Yv a m e x B (eps a m e 0) (N : ℝ≥0) ω < ∞ := by
    rw [ae_all_iff]
    intro N
    refine ae_lt_top (measurable_Yv hBm hBc ha _ _) ?_
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (lintegral_Yv_le hB hBc hBm ha hx (eps_pos ha 0) (eps_le ha 0) _)
  filter_upwards [ae_summable hB hBc hBm ha hx, hY] with ω h1 h2
  exact ⟨h1, h2⟩

/-- **Strong existence for the radial gap equation.** -/
theorem ae_gapSolution (hB : IsPreBrownianReal B P) (hBc : ∀ ω, Continuous (B · ω))
    (hBm : ∀ r, Measurable (B r)) (ha : 0 < a) (hx : x ∈ Icc 0 (2 * π)) :
    ∀ᵐ ω ∂P, Fin0 a m e x B ω ∧ ∀ t : ℝ≥0, gLim a m e x B t ω = x + B t ω * e +
      ∫ r in (0 : ℝ)..t, (a * Real.cot (gLim a m e x B r.toNNReal ω / 2) - m) := by
  filter_upwards [ae_fin0 hB hBc hBm ha hx, ae_liminf_Yv_eq_zero hB hBc hBm ha hx]
    with ω h1 h2
  refine ⟨h1, fun t => ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (t : ℝ)
  have hD := ofReal_abs_defect_le hBc ha h1 t
  have hmono : liminf (fun k => Yv a m e x B (eps a m e k) t ω) atTop
      ≤ liminf (fun k => Yv a m e x B (eps a m e k) (N : ℝ≥0) ω) atTop :=
    liminf_le_liminf (Eventually.of_forall fun k => Yv_mono hBc ha _
      (show t ≤ (N : ℝ≥0) from by exact_mod_cast hN.le) ω)
  rw [h2 N] at hmono
  have h0 := hD.trans hmono
  rw [nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at h0
  have := abs_nonneg (gLim a m e x B t ω - x - B t ω * e -
    ∫ r in (0 : ℝ)..t, (a * Real.cot (gLim a m e x B r.toNNReal ω / 2) - m))
  have h3 : |gLim a m e x B t ω - x - B t ω * e -
      ∫ r in (0 : ℝ)..t, (a * Real.cot (gLim a m e x B r.toNNReal ω / 2) - m)| = 0 :=
    le_antisymm h0 this
  rw [abs_eq_zero] at h3
  linarith

end IGBlueprint.Lib.GapSol
