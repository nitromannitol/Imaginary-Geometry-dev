import IGBlueprint.Lib.N43_5FinJoi
import IGBlueprint.Lib.N43_5FinNea
import IGBlueprint.Lib.N30_2AmbientMean
import IGBlueprint.Lib.N27_3K1
import IGBlueprint.Lib.N21_1

/-!
# Node 78.1, `VanishStep`, 1: two records, one finer than the other

`agree_on`: on an event of the coarser record on which the two removed sets are the same, the two means are the same.
`inherit_chart`: if a mean is odd at the banks of the coarser set, then in a chart at the bank the difference of the two densities tends to zero.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Myr

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N43_5Fin (Kern)

variable {P : Measure HField} {Y Y' : Type} [MeasurableSpace Y] [MeasurableSpace Y'] {F : HField → Y} {S : Y → Set ℂ}
  {T : HField → HField} {F' : HField → Y'} {S' : Y' → Set ℂ} {M : HField → HField}

theorem cis_conj (x y : ℝ) (r : ℝ) : ((starRingEnd ℂ) (cis x * (r : ℂ)) * (cis y * (r : ℂ))).re = r ^ 2 * Real.cos (y - x) := by
  have h1 : (cis x).re = Real.cos x := Complex.exp_ofReal_mul_I_re x
  have h2 : (cis x).im = Real.sin x := Complex.exp_ofReal_mul_I_im x
  have h3 : (cis y).re = Real.cos y := Complex.exp_ofReal_mul_I_re y
  have h4 : (cis y).im = Real.sin y := Complex.exp_ofReal_mul_I_im y
  simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, h1, h2, h3, h4]
  rw [Real.cos_sub]; ring

/-- The characters agree on the event, for one test. -/
theorem cos_one [IsProbabilityMeasure P] (k : Kern P F S T) (k' : Kern P F' S' M) (hle : readSigma P F ≤ readSigma P F') {A : Set HField}
    (hA : MeasurableSet[readSigma P F] A) (hv : ∀ᵐ h ∂P, h ∈ A → H \ S (F h) = H \ S' (F' h)) (φ : HTest) :
    ∀ᵐ h ∂P, h ∈ A → Real.cos (M h φ - T h φ) = 1 := by
  have hG := N30_2Ker.readSigma_le (P := P) F
  have hG' := N30_2Ker.readSigma_le (P := P) F'
  have hcm : Measurable fun h : HField => cis (h φ) := (Complex.continuous_exp.comp ((Complex.continuous_ofReal).mul continuous_const)).measurable.comp
    (LQGMetric.measurable_distOn_apply φ)
  have hci : Integrable (fun h : HField => cis (h φ)) P := N42_1Fin.integrable_cis (LQGMetric.measurable_distOn_apply φ).aestronglyMeasurable
  set u : HField → ℂ := P[fun h : HField => cis (h φ) | readSigma P F'] with hu
  set u₂ : HField → ℂ := P[fun h : HField => cis (h φ) | readSigma P F] with hu₂
  have e1 : u =ᵐ[P] fun h => charGaussian (M h φ) (greenCov (H \ S' (F' h)) φ φ) := k'.green.2.2 φ
  have e2 : u₂ =ᵐ[P] fun h => charGaussian (T h φ) (greenCov (H \ S (F h)) φ φ) := k.green.2.2 φ
  have b2 : ∀ᵐ h ∂P, ‖u₂ h‖ ≤ 1 := by
    filter_upwards [e2, k.isOpen] with h a b
    rw [a, N42_1Fin.charGaussian_eq, norm_mul, show ‖cis (T h φ)‖ = 1 from Complex.norm_exp_ofReal_mul_I _, one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_one_iff.2 (by have := N42_1Fin.cov_nonneg b sdiff_subset φ; have : 0 ≤ greenCov (H \ S (F h)) φ φ := this; linarith)
  -- the factor known to the coarser record
  let G : HField → ℂ := A.indicator fun h => (starRingEnd ℂ) (u₂ h)
  have hGm : StronglyMeasurable[readSigma P F] G := (Complex.continuous_conj.comp_stronglyMeasurable stronglyMeasurable_condExp).indicator hA
  have hGb : ∀ᵐ h ∂P, ‖G h‖ ≤ 1 := by
    filter_upwards [b2] with h a
    by_cases hh : h ∈ A
    · show ‖A.indicator _ h‖ ≤ 1
      rw [indicator_of_mem hh, RCLike.norm_conj]; exact a
    · show ‖A.indicator _ h‖ ≤ 1
      rw [indicator_of_notMem hh, norm_zero]; exact zero_le_one
  have iu : Integrable u P := integrable_condExp
  have iu₂ : Integrable u₂ P := integrable_condExp
  have i1 : Integrable (fun h => G h * u h) P := iu.bdd_mul (hGm.mono hG).aestronglyMeasurable hGb
  have i2 : Integrable (fun h => G h * u₂ h) P := iu₂.bdd_mul (hGm.mono hG).aestronglyMeasurable hGb
  have htow : P[u | readSigma P F] =ᵐ[P] u₂ := condExp_condExp_of_le hle hG'
  have hint : ∫ h, G h * u h ∂P = ∫ h, G h * u₂ h ∂P := by
    have hp := condExp_bilin_of_stronglyMeasurable_left (m := readSigma P F) (μ := P) (ContinuousLinearMap.mul ℝ ℂ) hGm i1 iu
    have h1 : ∫ h, G h * u h ∂P = ∫ h, (P[fun h => G h * u h | readSigma P F]) h ∂P := (integral_condExp hG).symm
    rw [h1]
    refine integral_congr_ae (hp.trans ?_)
    filter_upwards [htow] with h a
    show G h * _ = _
    rw [a]
  -- the real part
  have hre : ∀ {v : HField → ℂ} {x : HField → ℝ}, (∀ᵐ h ∂P, h ∈ A → v h = cis (x h) * ((Real.exp (-greenCov (H \ S (F h)) φ φ / 2) : ℝ) : ℂ)) →
      ∀ᵐ h ∂P, (G h * v h).re = A.indicator (fun h => (Real.exp (-greenCov (H \ S (F h)) φ φ / 2)) ^ 2 * Real.cos (x h - T h φ)) h := fun {v x} hx => by
    filter_upwards [hx, e2] with h a b
    by_cases hh : h ∈ A
    · show (A.indicator _ h * v h).re = _
      rw [indicator_of_mem hh, indicator_of_mem hh, a hh, b, N42_1Fin.charGaussian_eq, cis_conj]
    · show (A.indicator _ h * v h).re = _
      rw [indicator_of_notMem hh, indicator_of_notMem hh, zero_mul, Complex.zero_re]
  have r1 := hre (v := u) (x := fun h => M h φ) (by
    filter_upwards [e1, hv] with h a b hh
    rw [a, ← b hh, N42_1Fin.charGaussian_eq])
  have r2 := hre (v := u₂) (x := fun h => T h φ) (by
    filter_upwards [e2] with h a _
    rw [a, N42_1Fin.charGaussian_eq])
  have hz : ∫ h, ((G h * u₂ h).re - (G h * u h).re) ∂P = 0 := by
    have h1 : ∫ h, (G h * u h).re ∂P = (∫ h, G h * u h ∂P).re := integral_re i1
    have h2 : ∫ h, (G h * u₂ h).re ∂P = (∫ h, G h * u₂ h ∂P).re := integral_re i2
    refine (integral_sub i2.re i1.re).trans ?_
    show ∫ h, (G h * u₂ h).re ∂P - ∫ h, (G h * u h).re ∂P = 0
    rw [h1, h2, hint, sub_self]
  have hnn : 0 ≤ᵐ[P] fun h => (G h * u₂ h).re - (G h * u h).re := by
    filter_upwards [r1, r2] with h a b
    show 0 ≤ (G h * u₂ h).re - (G h * u h).re
    rw [a, b]
    by_cases hh : h ∈ A
    · rw [indicator_of_mem hh, indicator_of_mem hh, sub_self, Real.cos_zero, ← mul_sub]
      exact mul_nonneg (sq_nonneg _) (sub_nonneg.2 (Real.cos_le_one _))
    · rw [indicator_of_notMem hh, indicator_of_notMem hh, sub_zero]
  have h0 := (integral_eq_zero_iff_of_nonneg_ae hnn (i2.re.sub i1.re)).1 hz
  filter_upwards [h0, r1, r2] with h a b c hh
  have a' : (G h * u₂ h).re - (G h * u h).re = 0 := a
  rw [b, c, indicator_of_mem hh, indicator_of_mem hh, sub_self, Real.cos_zero, ← mul_sub] at a'
  rcases mul_eq_zero.1 a' with h1 | h1
  · exact absurd h1 (pow_ne_zero 2 (Real.exp_ne_zero _))
  · linarith

/-- **Two means on an event where the removed sets agree.** -/
theorem agree_on [IsProbabilityMeasure P] (k : Kern P F S T) (k' : Kern P F' S' M) (hle : readSigma P F ≤ readSigma P F') {A : Set HField}
    (hA : MeasurableSet[readSigma P F] A) (hv : ∀ᵐ h ∂P, h ∈ A → H \ S (F h) = H \ S' (F' h)) : ∀ᵐ h ∂P, h ∈ A → M h = T h := by
  classical
  let N : HField → HField := fun h => if h ∈ A then M h else T h
  have hN : N =ᵐ[P] T := by
    refine N30_2AmbientMean.ae_eq_of_tests fun φ => ?_
    have h1 : ∀ᵐ h ∂P, ∀ n : ℕ, h ∈ A → Real.cos (M h ((1 / ((n : ℝ) + 1)) • φ) - T h ((1 / ((n : ℝ) + 1)) • φ)) = 1 :=
      ae_all_iff.2 fun n => cos_one k k' hle hA hv _
    filter_upwards [h1] with h a
    show (if h ∈ A then M h else T h) φ = T h φ
    by_cases hh : h ∈ A
    · rw [ite_eq_left hh]
      set d := M h φ - T h φ with hd
      obtain ⟨n, hn⟩ := exists_nat_gt |d|
      have hn0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have h2 := a n hh
      have e : M h ((1 / ((n : ℝ) + 1)) • φ) - T h ((1 / ((n : ℝ) + 1)) • φ) = d / ((n : ℝ) + 1) := by
        rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← mul_sub, ← hd]; ring
      rw [e] at h2
      have h3 : |d / ((n : ℝ) + 1)| < 1 := by
        rw [abs_div, abs_of_pos hn0, div_lt_one hn0]; linarith
      have hpi := Real.pi_gt_three
      obtain ⟨h4, h5⟩ := abs_lt.1 h3
      have h6 := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith) (by linarith)).1 h2
      rcases div_eq_zero_iff.1 h6 with h7 | h7
      · linarith
      · exact absurd h7 hn0.ne'
    · rw [ite_eq_right hh]
  filter_upwards [hN] with h a hh
  have : (if h ∈ A then M h else T h) = T h := a
  rwa [ite_eq_left hh] at this

/-- **A mean which is odd at the banks**, in one chart at the bank. -/
theorem inherit_chart {A B : Set ℂ} (hB : IsOpen B) (hBA : B ⊆ A) (hAH : A ⊆ H) {T M : HField} {g₀ g₁ : ℂ → ℝ} (h0 : Harmonic A g₀) (h1 : Harmonic B g₁)
    (r0 : ∀ φ : HTest, tsupport φ ⊆ A → T φ = ∫ z, g₀ z * φ z) (r1 : ∀ φ : HTest, tsupport φ ⊆ B → M φ = ∫ z, g₁ z * φ z)
    (h : inheritsOn A B T M) {r : ℝ} {f : ℂ → ℂ} (hf : bankChart A r f) (hm : MapsTo f (halfDisk r) B) :
    Tendsto (fun w => g₁ (f w) - g₀ (f w)) (𝓝[H] (0 : ℂ)) (𝓝 0) := by
  have hr : 0 < r := hf.1
  obtain ⟨u, u1, u2, u3⟩ := h r f hf hm (r / 2) ⟨by linarith, by linarith⟩
  have h2r : 0 < r / 2 := by linarith
  have hu0 : u 0 = 0 := by
    have := u3 0 (mem_ball_self h2r)
    rw [star_zero] at this
    linarith
  have hval : ∀ y ∈ B, hvalue (M - T) y = g₁ y - g₀ y := fun y hy =>
    N27_3K1.hvalue_sub (U := hWin) hB (hBA.trans hAH) h1 (fun y hy => h0 y (hBA hy)) r1 (fun φ hφ => r0 φ (hφ.trans hBA)) hy
  have hcu : ContinuousAt u 0 := (u1 0 (mem_ball_self h2r)).1.continuousAt
  have h5 := hcu.tendsto.mono_left (nhdsWithin_le_nhds (s := H))
  rw [hu0] at h5
  refine h5.congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : ℂ) h2r)] with y hy hy2
  have h6 := u2 (show y ∈ halfDisk (r / 2) from ⟨hy, hy2⟩)
  rw [h6, Function.comp_apply]
  exact hval _ (hm ⟨hy, ball_subset_ball (by linarith) hy2⟩)

end IGBlueprint.Lib.N78_Myr
