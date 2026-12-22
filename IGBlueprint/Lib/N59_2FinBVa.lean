import IGBlueprint.Lib.N59_2FinTest

/-!
# Node 59.2: preliminaries for the transport of boundary values

Comparison of the package norm `sobolevSq` with the Fourier norm, a bound of `∫ |φ|` on bounded
families, and positivity of `Im G` above the reals.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real ContDiff

namespace IGBlueprint.Lib.N59_2Fin

variable {G Ψ : ℂ → ℂ} {p q r ρ : ℝ}

theorem sob_le_ofReal {φ : ℂ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) {c : ℝ}
    (h : sobolevSq 3 φ ≤ c) : InteractingSLE.Sobolev.sobolevSq 3 φ ≤ ENNReal.ofReal c := by
  have h1 := N4_7Reg.sobolevSq_le_sobIG hφ hφc (s := 3) (by norm_num)
  have h2 : (1 : ENNReal) ≤ ENNReal.ofReal ((2 * π) ^ 2) := by
    rw [ENNReal.one_le_ofReal]
    nlinarith [Real.pi_gt_three]
  exact (le_mul_of_one_le_left zero_le h2).trans (h1.trans (ENNReal.ofReal_le_ofReal h))

theorem sob_ge_ofReal : ∃ A : NNReal, ∀ φ : ℂ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ∀ c : NNReal, InteractingSLE.Sobolev.sobolevSq 3 φ ≤ c → sobolevSq 3 φ ≤ A * c := by
  refine ⟨((2 * π) ^ 2 * (4 * π ^ 2) ^ (3 : ℝ)).toNNReal, fun φ hφ hφc c h => ?_⟩
  have h1 := N4_7.sobIG_le hφ hφc (s := 3) (by norm_num)
  have h2 : ENNReal.ofReal (sobolevSq 3 φ) ≤
      ENNReal.ofReal (((2 * π) ^ 2 * (4 * π ^ 2) ^ (3 : ℝ)).toNNReal * c) := by
    refine h1.trans ((mul_le_mul_right h _).trans_eq ?_)
    rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_coe_nnreal]
    rfl
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h2

theorem integral_abs_le {K : Set ℂ} (hK : IsCompact K) {f : ℂ → ℝ} (hf : Continuous f)
    (hfc : HasCompactSupport f) (hfK : tsupport f ⊆ K) :
    ∫ z, |f z| ≤ volume.real K + ∫ z, f z ^ 2 := by
  have hcs : HasCompactSupport fun z => f z ^ 2 := hfc.comp_left (g := fun x : ℝ => x ^ 2) (by simp)
  have hi2 : Integrable fun z => f z ^ 2 := (hf.pow 2).integrable_of_hasCompactSupport hcs
  have hi1 : Integrable fun z => |f z| :=
    hf.abs.integrable_of_hasCompactSupport (hfc.comp_left abs_zero)
  have hi3 : Integrable (K.indicator fun _ => (1 : ℝ)) :=
    (integrable_indicator_iff hK.measurableSet).2 (integrableOn_const hK.measure_lt_top.ne)
  calc ∫ z, |f z| ≤ ∫ z, (K.indicator (fun _ => (1 : ℝ)) z + f z ^ 2) := by
        refine integral_mono hi1 (hi3.add hi2) fun z => ?_
        by_cases hz : z ∈ K
        · simp only [indicator_of_mem hz]
          rw [← sq_abs (f z)]
          nlinarith [sq_nonneg (|f z| - 1), abs_nonneg (f z)]
        · have : f z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz (hfK h)
          simp [indicator_of_notMem hz, this]
    _ = volume.real K + ∫ z, f z ^ 2 := by
        rw [integral_add hi3 hi2, integral_indicator hK.measurableSet]
        simp

theorem integral_sq_le {f : ℂ → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) {B : ENNReal}
    (hB : B ≠ ⊤) (h : ∫⁻ x, ENNReal.ofReal (D3 f x ^ 2) ≤ B) : ∫ z, f z ^ 2 ≤ B.toReal := by
  have hcs : HasCompactSupport fun z => f z ^ 2 := hfc.comp_left (g := fun x : ℝ => x ^ 2) (by simp)
  have hi2 : Integrable fun z => f z ^ 2 := (hf.pow 2).integrable_of_hasCompactSupport hcs
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun z => sq_nonneg _)
    hi2.aestronglyMeasurable]
  refine ENNReal.toReal_mono hB (le_trans (lintegral_mono fun z => ENNReal.ofReal_le_ofReal ?_) h)
  have h3 := le_D3 f z (Nat.zero_le 3)
  rw [norm_iteratedFDeriv_zero] at h3
  show f z ^ 2 ≤ _
  rw [← sq_abs, ← Real.norm_eq_abs]
  exact pow_le_pow_left₀ (norm_nonneg _) h3 2

/-- The integrals of the absolute values of a bounded family on a compact set are bounded. -/
theorem integral_abs_bound {K : Set ℂ} (hK : IsCompact K) (c : ℝ) : ∃ B : ℝ, 0 ≤ B ∧
    ∀ φ : ℂ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ K → sobolevSq 3 φ ≤ c →
      ∫ z, |φ z| ≤ B := by
  obtain ⟨C, hC⟩ := lintegral_le
  refine ⟨volume.real K + (C * ENNReal.ofReal c).toReal,
    add_nonneg measureReal_nonneg ENNReal.toReal_nonneg, fun φ hφ hφc hφK hc => ?_⟩
  have h1 := (hC φ hφ hφc).trans (mul_le_mul_right (sob_le_ofReal hφ hφc hc) _)
  exact (integral_abs_le hK hφ.continuous hφc hφK).trans (add_le_add_right
    (integral_sq_le hφ.continuous hφc (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top)
      h1) _)

/-- `G` maps the upper half of the ball to the upper half plane. -/
theorem im_pos_of_re (h : RH G p r) (hre : ∀ z ∈ ball (p : ℂ) r, 0 < (deriv G z).re) {z : ℂ}
    (hz : z ∈ ball (p : ℂ) r) (hz0 : 0 < z.im) : 0 < (G z).im := by
  have hb : ∀ s ∈ Icc (0 : ℝ) 1, sq s z ∈ ball (p : ℂ) r := by
    intro s hs
    rw [mem_ball, Complex.dist_eq] at hz ⊢
    refine lt_of_le_of_lt ?_ hz
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, sq_re, sq_im, Complex.ofReal_im, sub_zero]
    have h1 : s * s ≤ 1 := by nlinarith [hs.1, hs.2]
    nlinarith [mul_self_nonneg z.im]
  have hc : ContinuousOn (fun s : ℝ => (deriv G (sq s z)).re) (Icc 0 1) := by
    refine Complex.continuous_re.comp_continuousOn (h.deriv.diff.continuousOn.comp ?_ hb)
    exact (continuous_sq_pair.comp (continuous_id.prodMk continuous_const)).continuousOn
  obtain ⟨a, ha0, ha⟩ := isCompact_Icc.exists_forall_le' (a := 0) hc fun s hs => hre _ (hb s hs)
  obtain ⟨b, hb'⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have h0 : (G (z.re : ℂ)).im = 0 := h.real _ (by
    have := hb 0 ⟨le_rfl, zero_le_one⟩
    rwa [sq_zero] at this)
  have h1 := (im_bounds (G := G) (a := a) (b := b) one_pos hz0
    (fun s hs => h.diff.differentiableAt (isOpen_ball.mem_nhds (hb s hs))) ha
    (fun s hs => (le_abs_self _).trans (hb' s hs)) h0).1
  have e : sq 1 z = z := by apply Complex.ext <;> simp
  rw [e, one_mul] at h1
  exact lt_of_lt_of_le (by positivity) h1

theorem RH.mono (h : RH G p r) {r' : ℝ} (hr : r' ≤ r) : RH G p r' :=
  ⟨h.diff.mono (ball_subset_ball hr), fun x hx => h.real x (ball_subset_ball hr hx)⟩

end IGBlueprint.Lib.N59_2Fin
