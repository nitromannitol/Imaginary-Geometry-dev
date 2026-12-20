import IGBlueprint.Lib.N28_3BankAlmostSure
import InteractingSLE.Spec.Sobolev.Duality

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal ContDiff
open LQGMetric InteractingSLE.Sobolev

namespace IGBlueprint.Lib.N28_3
open IGBlueprint

/-- Summable, frequency-uniform second moments of a sequence of local
distributions give a single full-measure event of vanishing negative
Sobolev norms. The frequency bound is suited to a rescaled boundary
strip, where every bounded test has small Dirichlet variance. -/
theorem ae_negSobolev_zero_of_summable_fourier {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {V : Window}
    (T : ℕ → Ω → Fld V) (hT : ∀ n, Measurable (T n)) (ζ : Test V)
    (a : ℕ → ℝ≥0∞) (ha : (∑' n, a n) ≠ ⊤)
    (hbound : ∀ n ξ, (∫⁻ sample, ENNReal.ofReal (fourierSq (T n sample) ζ ξ) ∂P) ≤ a n) :
    ∀ᵐ sample ∂P, Tendsto (fun n => negSobolevSq 2 (T n sample) ζ) atTop (𝓝 0) := by
  let W := fun ξ : ℂ => ENNReal.ofReal (sobWeight (-2) ξ)
  have hW : Measurable W := ENNReal.measurable_ofReal.comp (continuous_sobWeight _).measurable
  have hWi : (∫⁻ ξ, W ξ) ≠ ⊤ := by
    have h : Integrable (sobWeight (-2)) := by
      unfold sobWeight
      simpa only [show -(4 : ℝ)/2 = -2 by norm_num] using (integrable_rpow_neg_one_add_norm_sq (E := ℂ) (r := 4) (μ := volume) (by norm_num))
    exact h.lintegral_lt_top.ne
  let F := fun n (sample : Ω) (ξ : ℂ) => ENNReal.ofReal (fourierSq (T n sample) ζ ξ)
  have hF (n : ℕ) : Measurable (Function.uncurry (F n)) := by
    have hf : Measurable (Function.uncurry fun (ξ : ℂ) (sample : Ω) => fourierSq (T n sample) ζ ξ) :=
      measurable_uncurry_of_continuous_of_measurable (fun sample => continuous_fourierSq (T n sample) ζ)
        (fun ξ => (((N25_2.measurable_eval (cosTest ζ ξ)).comp (hT n)).pow_const 2).add
          (((N25_2.measurable_eval (sinTest ζ ξ)).comp (hT n)).pow_const 2))
    exact ENNReal.measurable_ofReal.comp (hf.comp measurable_swap)
  let N := fun n (sample : Ω) => negSobolevSq 2 (T n sample) ζ
  have hN (n : ℕ) (sample : Ω) : N n sample = ∫⁻ ξ, F n sample ξ * W ξ := by
    unfold N negSobolevSq
    congr 1
    funext ξ
    exact ENNReal.ofReal_mul (fourierSq_nonneg _ _ _)
  have hNm (n : ℕ) : Measurable (N n) := by
    rw [funext (hN n)]
    exact ((hF n).mul (hW.comp measurable_snd)).lintegral_prod_right'
  have hE (n : ℕ) : (∫⁻ sample, N n sample ∂P) ≤ a n * ∫⁻ ξ, W ξ := by
    simp_rw [hN]
    rw [lintegral_lintegral_swap ((hF n).mul (hW.comp measurable_snd)).aemeasurable]
    calc (∫⁻ ξ, ∫⁻ sample, F n sample ξ * W ξ ∂P)
        = ∫⁻ ξ, (∫⁻ sample, F n sample ξ ∂P) * W ξ := by
          congr 1
          funext ξ
          exact lintegral_mul_const _ ((hF n).comp measurable_prodMk_right)
      _ ≤ ∫⁻ ξ, a n * W ξ := lintegral_mono fun ξ => by gcongr <;> exact hbound n ξ
      _ = a n * ∫⁻ ξ, W ξ := lintegral_const_mul _ hW
  have hsum : (∫⁻ sample, ∑' n, N n sample ∂P) ≠ ⊤ := by
    rw [lintegral_tsum (fun n => (hNm n).aemeasurable)]
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hE)
    rw [ENNReal.tsum_mul_right]
    exact ENNReal.mul_ne_top ha hWi
  filter_upwards [ae_lt_top (Measurable.tsum hNm) hsum] with sample hsample
  exact ENNReal.tendsto_atTop_zero_of_tsum_ne_top hsample.ne

/-- A single deterministic vanishing negative Sobolev bound controls every
sequence of smooth test profiles with a uniform positive Sobolev bound.
This makes the assertion simultaneous even over uncountably many profiles. -/
theorem all_bounded_profiles_zero {V : Window} (T : ℕ → Fld V) (ζ : Test V)
    (hN : Tendsto (fun n => negSobolevSq 2 (T n) ζ) atTop (𝓝 0)) :
    ∀ (ψ : ℕ → ℂ → ℝ) (hs : ∀ n, ContDiff ℝ ∞ (ψ n))
      (hc : ∀ n, HasCompactSupport (ψ n)) (B : ℝ≥0∞), B ≠ ⊤ →
      (∀ n, sobolevSq 2 (ψ n) ≤ B) →
      Tendsto (fun n => T n (mulTest ζ (hs n))) atTop (𝓝 0) := by
  intro ψ hs hc B hB hnorm
  have hupper (n : ℕ) :
      ENNReal.ofReal (T n (mulTest ζ (hs n)) ^ 2) ≤ 4*negSobolevSq 2 (T n) ζ*B :=
    (sq_apply_mulTest_le (T n) ζ (hs n) (hc n) 2).trans (by gcongr; exact hnorm n)
  have hmul : Tendsto (fun n => 4*negSobolevSq 2 (T n) ζ*B) atTop (𝓝 (4*0*B)) := by
    exact ENNReal.Tendsto.mul_const (ENNReal.Tendsto.const_mul hN (by simp)) (Or.inr hB)
  rw [mul_zero,zero_mul] at hmul
  have hl : Tendsto (fun n => ENNReal.ofReal (T n (mulTest ζ (hs n)) ^ 2)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul (fun _ => bot_le) hupper
  have hreal := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hl
  have hsq : Tendsto (fun n => T n (mulTest ζ (hs n)) ^ 2) atTop (𝓝 0) := by
    change Tendsto (fun n => (ENNReal.ofReal (T n (mulTest ζ (hs n)) ^ 2)).toReal) atTop (𝓝 (0 : ℝ)) at hreal
    simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using hreal
  have ht : Tendsto (fun n => Real.sqrt (T n (mulTest ζ (hs n)) ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  exact tendsto_zero_iff_norm_tendsto_zero.2 (by simpa only [Real.sqrt_zero,Real.sqrt_sq_eq_abs,Real.norm_eq_abs] using ht)

end IGBlueprint.Lib.N28_3
