import IGBlueprint.Lib.N20_0GapMarginal
import IGBlueprint.Lib.N20_0GapAllCuts
import IGBlueprint.Lib.LbFin
import IGBlueprint.Lib.N20_0Generator

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped NNReal Real ENNReal

namespace IGBlueprint.Lib.N20_0

open OneRad OneLaw LbFin LbHit

/-- Common-noise contraction forces every continuous bounded observable of a
finite-start gap to approach the stationary expectation along any sequence of
observation times tending to infinity. -/
theorem tendsto_integral_gap_observable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {q ρ μ : ℝ} (hq : 0 < q) (hρ : -2 < ρ) {B : ℝ → Ω → ℝ}
    (hBm : ∀ t, Measurable (B t)) (hBc : ∀ ω, Continuous (fun t => B t ω))
    (hB : ∀ n, IsBrownianReal (entranceIncrement B n) P) (hB₀ : ∀ ω, B 0 ω = 0)
    {f : ℝ → ℝ} (hf : Continuous f) {u : ℕ → ℝ≥0} (hu : Tendsto u atTop atTop) :
    Tendsto (fun n => ∫ ω, f (Xg q ρ μ π (entranceFuture B 0) P (u n) ω) ∂P) atTop
      (𝓝 (∫ ω, f (entranceGap q ρ μ B ω 0) ∂P)) := by
  let C := entranceFuture B 0
  let Y := entranceGap q ρ μ B
  let X := Xg q ρ μ π C P
  have hπ : π ∈ Icc (0 : ℝ) (2 * π) := ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
  have hC := isBrownianReal_entranceFuture hB 0
  have hCm (t : ℝ≥0) : Measurable (C t) := (hBm _).sub (hBm _)
  have hCc (ω : Ω) : Continuous (C · ω) := by
    change Continuous (fun t : ℝ≥0 => B (0 + (t : ℝ)) ω - B 0 ω)
    rw [show (fun t : ℝ≥0 => B (0 + (t : ℝ)) ω - B 0 ω) = (fun t : ℝ≥0 => B (t : ℝ) ω) - (fun _ => B 0 ω) by funext t; simp]
    exact ((hBc ω).comp NNReal.continuous_coe).sub continuous_const
  have hC₀ (ω : Ω) : C 0 ω = 0 := by simp [C, entranceFuture]
  have hH := lbHyp (q := q) (μ := μ) hC hCm hCc hC₀ hρ hπ
  have hXgood : ∀ᵐ ω ∂P, ω ∈ Gd q ρ μ π C P := by
    rw [ae_iff]
    exact measure_compl_Gd hC hCm hCc hρ hπ
  have hYgood := ae_entranceGap_goodFrom (q := q) (μ := μ) hq hρ hBm hBc hB 0
  have hBoth : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, |X t ω - Y ω t| ≤ Real.exp (-((ρ + 2)/4) * (t : ℝ)) * (2 * π) := by
    filter_upwards [hXgood, hYgood] with ω hx hy t
    have hx' := goodGap_of_mem hCc hρ hx
    have hxEq := gapEq_of_goodGap hx' (hC₀ ω)
    have hyEq := gapEq_of_goodGap hy (hC₀ ω)
    have he := GapContraction.gapContraction q ρ μ hρ.le _ _ _ hxEq hyEq 0 t bot_le
    have h₁ := hx'.2.1 0
    have h₂ := hy.2.1 0
    have hb : |gapPath q ρ μ π C ω 0 - Y ω (0 + (0 : ℝ≥0))| ≤ 2 * π := abs_le.2
      ⟨by linarith [h₁.1, h₂.2], by linarith [h₁.2, h₂.1]⟩
    change |Xg q ρ μ π C P t ω - Y ω t| ≤ _
    rw [Xg_of_mem hx]
    exact (by simpa only [zero_add, NNReal.coe_zero, sub_zero] using he :
      |gapPath q ρ μ π C ω t - Y ω t| ≤ Real.exp (-((ρ + 2)/4) * (t : ℝ)) * |gapPath q ρ μ π C ω 0 - Y ω 0|).trans
        (mul_le_mul_of_nonneg_left (by simpa only [NNReal.coe_zero, add_zero] using hb) (Real.exp_pos _).le)
  have hYb := (ae_entranceGap_uniform (q := q) (μ := μ) hρ hBm hBc hB).mono fun _ h => h.2.1
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) (2 * π)) hf.continuousOn
  have hXm (t : ℝ≥0) : Measurable (X t) := (hH.hXm t).mono
    ((InteractingSLE.usualAugmentation (InteractingSLE.Bessel.natFilt hCm) P).le t) le_rfl
  have hYm (t : ℝ) : Measurable (fun ω => Y ω t) := (measurable_pi_apply _).comp (measurable_entranceGap hρ hBm hBc)
  have hI (t : ℝ≥0) : Integrable (fun ω => f (X t ω)) P :=
    Integrable.of_bound ((hf.measurable.comp (hXm t)).aestronglyMeasurable) K (ae_of_all _ fun ω => hK _ (hH.hXI ω t))
  have hJ (t : ℝ≥0) : Integrable (fun ω => f (Y ω t)) P := Integrable.of_bound
    ((hf.measurable.comp (hYm t)).aestronglyMeasurable) K (hYb.mono fun ω h => hK _ (h t))
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n => f (X (u n) ω) - f (Y ω (u n : ℝ))) atTop (𝓝 0) := by
    have huc := isCompact_Icc.uniformContinuousOn_of_continuous (f := f) (s := Icc (0 : ℝ) (2 * π)) hf.continuousOn
    have he : Tendsto (fun t : ℝ≥0 => Real.exp (-((ρ + 2)/4) * (t : ℝ)) * (2 * π)) atTop (𝓝 0) := by
      have ht : -((ρ + 2)/4) < 0 := by linarith
      have := (Real.tendsto_exp_atBot.comp
        ((NNReal.tendsto_coe_atTop.2 tendsto_id).const_mul_atTop_of_neg ht)).mul_const (2 * π)
      simpa only [zero_mul, Function.comp_apply, id_eq] using this
    filter_upwards [hBoth, hYb] with ω hb hy
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ, hδc⟩ := Metric.uniformContinuousOn_iff.1 huc ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.1 ((he.comp hu).eventually (Iio_mem_nhds hδ))
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero]
    have h := hδc _ (hH.hXI ω (u n)) _ (hy (u n)) (by rw [Real.dist_eq]; exact (hb _).trans_lt (hN n hn))
    rwa [Real.dist_eq] at h
  have ht := tendsto_integral_of_dominated_convergence (μ := P) (fun _ => 2 * K)
    (fun n => ((hI (u n)).sub (hJ (u n))).aestronglyMeasurable) (integrable_const _)
    (fun n => hYb.mono fun ω hy => (norm_sub_le _ _).trans (by linarith [hK _ (hH.hXI ω (u n)), hK _ (hy (u n))])) hlim
  have hstat (t : ℝ≥0) : (∫ ω, f (Y ω t) ∂P) = ∫ ω, f (Y ω 0) ∂P := by
    rw [← integral_map (hYm t).aemeasurable hf.measurable.aestronglyMeasurable,
      ← integral_map (hYm 0).aemeasurable hf.measurable.aestronglyMeasurable,
      map_entranceGap_eval_eq hq hρ hBm hBc hB hB₀ t]
  have heq (n : ℕ) : (∫ ω, f (X (u n) ω) - f (Y ω (u n : ℝ)) ∂P) =
      (∫ ω, f (X (u n) ω) ∂P) - (∫ ω, f (Y ω 0) ∂P) := by
    rw [integral_sub (hI _) (hJ _), hstat]
  change Tendsto (fun n : ℕ => ∫ ω, f (X (u n) ω) - f (Y ω (u n : ℝ)) ∂P) atTop (𝓝 (∫ _ : Ω, (0 : ℝ) ∂P)) at ht
  rw [show (fun n : ℕ => ∫ ω, f (X (u n) ω) - f (Y ω (u n : ℝ)) ∂P) = _ from funext heq, integral_zero] at ht
  simpa only [sub_add_cancel, zero_add] using ht.add_const (∫ ω, f (Y ω 0) ∂P)

end IGBlueprint.Lib.N20_0
