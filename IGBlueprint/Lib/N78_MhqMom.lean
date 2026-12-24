import IGBlueprint.Lib.N78_MvaRec

/-!
# Node 78.1, `flowMean_sq_log`: a second moment from characteristic functions

If the law with the random mean `Y` and the random variance `V ≤ G` has the characteristic function of the Gaussian law with mean `m` and variance `G`,
then the second moment of `Y - m` is at most the mean of `G - V`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Real ENNReal NNReal

namespace IGBlueprint.Lib.N78_Mhq

open IGBlueprint

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {Y V : α → ℝ} {m G : ℝ}

theorem norm_cg (m v : ℝ) : ‖charGaussian m v‖ = Real.exp (-(v / 2)) := by
  unfold charGaussian
  rw [Complex.norm_exp]
  congr 1
  simp

theorem cg_ne (m v : ℝ) : charGaussian m v ≠ 0 := Complex.exp_ne_zero _

theorem cg_int (h : ∀ t : ℝ, 0 < t → ∫ a, charGaussian (t * Y a) (t ^ 2 * V a) ∂μ = charGaussian (t * m) (t ^ 2 * G)) {t : ℝ} (ht : 0 < t) :
    Integrable (fun a => charGaussian (t * Y a) (t ^ 2 * V a)) μ := by
  by_contra hn
  exact cg_ne _ _ ((h t ht).symm.trans (integral_undef hn))

theorem var_meas (h : ∀ t : ℝ, 0 < t → ∫ a, charGaussian (t * Y a) (t ^ 2 * V a) ∂μ = charGaussian (t * m) (t ^ 2 * G)) : AEMeasurable V μ := by
  have h1 := (cg_int h one_pos).norm.aemeasurable
  have h2 : V = fun a => -2 * Real.log ‖charGaussian (1 * Y a) (1 ^ 2 * V a)‖ := by
    funext a; rw [norm_cg, Real.log_exp]; ring
  rw [h2]
  exact (Real.measurable_log.comp_aemeasurable h1).const_mul _

/-- The real part. -/
theorem cos_int (h : ∀ t : ℝ, 0 < t → ∫ a, charGaussian (t * Y a) (t ^ 2 * V a) ∂μ = charGaussian (t * m) (t ^ 2 * G)) {t : ℝ} (ht : 0 < t) :
    Integrable (fun a => Real.cos (t * (Y a - m)) * Real.exp (-(t ^ 2 * V a / 2))) μ ∧
      ∫ a, Real.cos (t * (Y a - m)) * Real.exp (-(t ^ 2 * V a / 2)) ∂μ = Real.exp (-(t ^ 2 * G / 2)) := by
  have e : ∀ y v : ℝ, Complex.exp (-(Complex.I * (t * m : ℝ))) * charGaussian (t * y) (t ^ 2 * v) =
      Complex.exp ((-(t ^ 2 * v / 2) : ℝ) + (t * (y - m) : ℝ) * Complex.I) := fun y v => by
    unfold charGaussian
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have er : ∀ y v : ℝ, (Complex.exp ((-(t ^ 2 * v / 2) : ℝ) + (t * (y - m) : ℝ) * Complex.I)).re =
      Real.cos (t * (y - m)) * Real.exp (-(t ^ 2 * v / 2)) := fun y v => by
    have : ∀ x θ : ℝ, (Complex.exp ((x : ℂ) + (θ : ℂ) * Complex.I)).re = Real.cos θ * Real.exp x := fun x θ => by
      rw [Complex.exp_re]; simp [mul_comm]
    exact this _ _
  have h1 := (cg_int h ht).const_mul (Complex.exp (-(Complex.I * (t * m : ℝ))))
  have h2 : ∫ a, Complex.exp (-(Complex.I * (t * m : ℝ))) * charGaussian (t * Y a) (t ^ 2 * V a) ∂μ =
      Complex.exp ((-(t ^ 2 * G / 2) : ℝ) + (t * (m - m) : ℝ) * Complex.I) := by
    rw [integral_const_mul, h t ht, e]
  simp only [e] at h1 h2
  have h3 := h1.re
  have h4 := integral_re h1
  rw [h2] at h4
  simp only [RCLike.re_eq_complex_re, er] at h3 h4
  refine ⟨h3, h4.trans ?_⟩
  simp

/-- **The second moment of the mean is at most the mean fall of the variance.** -/
theorem second_le [IsProbabilityMeasure μ] (hY : AEMeasurable Y μ) (hV0 : ∀ᵐ a ∂μ, 0 ≤ V a) (hVG : ∀ᵐ a ∂μ, V a ≤ G)
    (h : ∀ t : ℝ, 0 < t → ∫ a, charGaussian (t * Y a) (t ^ 2 * V a) ∂μ = charGaussian (t * m) (t ^ 2 * G)) :
    ∫⁻ a, ENNReal.ofReal ((Y a - m) ^ 2) ∂μ ≤ ∫⁻ a, ENNReal.ofReal (G - V a) ∂μ := by
  have hV := var_meas h
  have hGV : Integrable (fun a => G - V a) μ := by
    refine Integrable.of_bound (hV.const_sub G).aestronglyMeasurable G ?_
    filter_upwards [hV0, hVG] with a h1 h2
    rw [Real.norm_of_nonneg (by linarith)]; linarith
  set s : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hs
  have hs0 : ∀ n, 0 < s n := fun n => by positivity
  set q : ℕ → α → ℝ := fun n a => (Real.sin (s n * (Y a - m)) / s n) ^ 2 * Real.exp (-((2 * s n) ^ 2 * V a / 2)) with hq
  have hqm : ∀ n, AEMeasurable (fun a => ENNReal.ofReal (q n a)) μ := fun n =>
    ((((Real.measurable_sin.comp_aemeasurable ((hY.sub_const m).const_mul (s n))).div_const _).pow_const 2).mul
      (Real.measurable_exp.comp_aemeasurable (((hV.const_mul _).div_const _).neg))).ennreal_ofReal
  have hbd : ∀ n, ∫⁻ a, ENNReal.ofReal (q n a) ∂μ ≤ ∫⁻ a, ENNReal.ofReal (G - V a) ∂μ := fun n => by
    have ht : 0 < 2 * s n := mul_pos two_pos (hs0 n)
    obtain ⟨c1, c2⟩ := cos_int h ht
    have hEi : Integrable (fun a => Real.exp (-((2 * s n) ^ 2 * V a / 2))) μ := by
      refine Integrable.of_bound (Real.measurable_exp.comp_aemeasurable (((hV.const_mul _).div_const _).neg)).aestronglyMeasurable 1 ?_
      filter_upwards [hV0] with a h1
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.2 (by have : 0 ≤ (2 * s n) ^ 2 * V a / 2 := by positivity
                                      linarith)
    have e : ∀ a, q n a = (2 * s n ^ 2)⁻¹ * (Real.exp (-((2 * s n) ^ 2 * V a / 2)) -
        Real.cos (2 * s n * (Y a - m)) * Real.exp (-((2 * s n) ^ 2 * V a / 2))) := fun a => by
      have h1 : Real.cos (2 * s n * (Y a - m)) = 1 - 2 * Real.sin (s n * (Y a - m)) ^ 2 := by
        rw [show 2 * s n * (Y a - m) = 2 * (s n * (Y a - m)) by ring, Real.cos_two_mul, Real.cos_sq']; ring
      have h2 := (hs0 n).ne'
      simp only [hq]; rw [h1]; field_simp; ring
    have hqi : Integrable (q n) μ := by
      rw [show q n = _ from funext e]; exact (hEi.sub c1).const_mul _
    rw [← ofReal_integral_eq_lintegral_ofReal hqi (Eventually.of_forall fun a => by positivity),
      ← ofReal_integral_eq_lintegral_ofReal hGV (hVG.mono fun a h1 => sub_nonneg.2 h1)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e2 : ∫ a, q n a ∂μ = (2 * s n ^ 2)⁻¹ * ∫ a, (Real.exp (-((2 * s n) ^ 2 * V a / 2)) - Real.exp (-((2 * s n) ^ 2 * G / 2))) ∂μ := by
      simp only [e]
      rw [integral_const_mul, integral_sub hEi c1, c2, integral_sub hEi (integrable_const _)]; simp
    rw [e2, ← integral_const_mul]
    refine integral_mono_ae ((hEi.sub (integrable_const _)).const_mul _) hGV ?_
    filter_upwards [hV0, hVG] with a h1 h2
    set x := (2 * s n) ^ 2 * V a / 2 with hx
    set y := (2 * s n) ^ 2 * G / 2 with hy
    have hx0 : 0 ≤ x := by positivity
    have hxy : x ≤ y := by rw [hx, hy]; gcongr
    have k1 : Real.exp (-x) - Real.exp (-y) ≤ y - x := by
      have k2 := Real.add_one_le_exp (x - y)
      have k3 : Real.exp (-y) = Real.exp (-x) * Real.exp (x - y) := by rw [← Real.exp_add]; congr 1; ring
      have k4 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      have k5 := Real.exp_pos (-x)
      rw [k3]; nlinarith
    have k6 : y - x = 2 * s n ^ 2 * (G - V a) := by rw [hx, hy]; ring
    have k7 : 0 < 2 * s n ^ 2 := by have := hs0 n; positivity
    show (2 * s n ^ 2)⁻¹ * _ ≤ _
    rw [inv_mul_le_iff₀ k7, ← k6]; exact k1
  have hlim : ∀ a, Tendsto (fun n => ENNReal.ofReal (q n a)) atTop (𝓝 (ENNReal.ofReal ((Y a - m) ^ 2))) := fun a => by
    refine ENNReal.tendsto_ofReal ?_
    have s0 : Tendsto s atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have h1 : Tendsto (fun n => Real.sin (s n * (Y a - m)) / s n) atTop (𝓝 (Y a - m)) := by
      have d : HasDerivAt (fun x : ℝ => Real.sin (x * (Y a - m))) (Y a - m) 0 := by
        have := ((hasDerivAt_id (0 : ℝ)).mul_const (Y a - m)).sin
        simpa using this
      have := (hasDerivAt_iff_tendsto_slope_zero.1 d).comp (tendsto_nhdsWithin_iff.2 ⟨s0, Eventually.of_forall fun n => (hs0 n).ne'⟩)
      refine this.congr fun n => ?_
      simp only [Function.comp, zero_add, zero_mul, Real.sin_zero, sub_zero, smul_eq_mul]
      rw [div_eq_inv_mul]
    have h2 : Tendsto (fun n => Real.exp (-((2 * s n) ^ 2 * V a / 2))) atTop (𝓝 1) := by
      have : Tendsto (fun n => -((2 * s n) ^ 2 * V a / 2)) atTop (𝓝 (-((2 * 0) ^ 2 * V a / 2))) :=
        ((((s0.const_mul 2).pow 2).mul_const _).div_const _).neg
      have := (Real.continuous_exp.tendsto _).comp this
      simpa [Function.comp_def] using this
    have := (h1.pow 2).mul h2
    rwa [mul_one] at this
  calc ∫⁻ a, ENNReal.ofReal ((Y a - m) ^ 2) ∂μ = ∫⁻ a, liminf (fun n => ENNReal.ofReal (q n a)) atTop ∂μ :=
        lintegral_congr fun a => (hlim a).liminf_eq.symm
    _ ≤ liminf (fun n => ∫⁻ a, ENNReal.ofReal (q n a) ∂μ) atTop := lintegral_liminf_le' hqm
    _ ≤ _ := liminf_le_of_le (by isBoundedDefault) fun b hb => by
        obtain ⟨n, hn⟩ := hb.exists
        exact hn.trans (hbd n)

end IGBlueprint.Lib.N78_Mhq
