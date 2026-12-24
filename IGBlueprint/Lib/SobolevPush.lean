import IGBlueprint.S04Path
import IGBlueprint.Lib.N4_7Reg
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
`H^s` bound, `0 < s < 1`, for the push of a test function by a conformal map, through the
difference form `∫∫ |φ(x+h)-φ(x)|² |h|^{-2-2s}`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Function
open scoped NNReal ENNReal Real FourierTransform ContDiff

namespace IGBlueprint.Lib.SobolevPush

open IGBlueprint IGBlueprint.Lib.N4_7 IGBlueprint.Lib.N4_7Reg InteractingSLE.Sobolev LQGMetric

def l2 (φ : ℂ → ℝ) : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (φ x ^ 2)
def ker (s : ℝ) (h : ℂ) : ℝ≥0∞ := ENNReal.ofReal (‖h‖ ^ (-(2 + 2*s)))
def gag (s : ℝ) (φ : ℂ → ℝ) : ℝ≥0∞ :=
  ∫⁻ h : ℂ, ker s h * ∫⁻ x, ENNReal.ofReal ((φ (x+h) - φ x)^2)

theorem measurable_ker (s : ℝ) : Measurable (ker s) :=
  ENNReal.measurable_ofReal.comp (measurable_norm.pow_const _)

theorem lintegral_radial {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ h : ℂ, F ‖h‖ = ENNReal.ofReal (2*π) * ∫⁻ ρ in Ioi (0:ℝ), ENNReal.ofReal ρ * F ρ := by
  rw [← Complex.lintegral_comp_polarCoord_symm]
  have e : ∀ p ∈ polarCoord.target, ENNReal.ofReal p.1 • F ‖Complex.polarCoord.symm p‖ =
      (ENNReal.ofReal p.1 * F p.1) * 1 := by
    intro p hp
    rw [polarCoord_target] at hp
    rw [Complex.norm_polarCoord_symm, abs_of_pos (show (0:ℝ) < p.1 from hp.1), smul_eq_mul, mul_one]
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet e, polarCoord_target,
    Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod_mul (f := fun ρ => ENNReal.ofReal ρ * F ρ) (g := fun _ => (1:ℝ≥0∞))
      (ENNReal.measurable_ofReal.mul hF).aemeasurable aemeasurable_const,
    setLIntegral_const, one_mul, Real.volume_Ioo, mul_comm]
  congr 2
  ring

theorem near_fin {s r : ℝ} (hs1 : s < 1) (hr : 0 < r) :
    ∫⁻ h in ball (0:ℂ) r, ENNReal.ofReal (‖h‖ ^ (-(2*s))) < ⊤ := by
  have hF : Measurable ((Iio r).indicator fun ρ : ℝ => ENNReal.ofReal (ρ ^ (-(2*s)))) :=
    (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).indicator measurableSet_Iio
  have e : (ball (0:ℂ) r).indicator (fun h => ENNReal.ofReal (‖h‖ ^ (-(2*s)))) =
      fun h => (Iio r).indicator (fun ρ : ℝ => ENNReal.ofReal (ρ ^ (-(2*s)))) ‖h‖ := by
    funext h
    simp [indicator, mem_ball_zero_iff]
  rw [← lintegral_indicator measurableSet_ball, e, lintegral_radial hF]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  have e2 : ∀ ρ ∈ Ioi (0:ℝ),
      ENNReal.ofReal ρ * (Iio r).indicator (fun ρ : ℝ => ENNReal.ofReal (ρ ^ (-(2*s)))) ρ =
        (Iio r).indicator (fun ρ : ℝ => ENNReal.ofReal (ρ ^ (1 - 2*s))) ρ := by
    intro ρ hρ
    by_cases h : ρ ∈ Iio r
    · rw [indicator_of_mem h, indicator_of_mem h, ← ENNReal.ofReal_mul (le_of_lt hρ),
        sub_eq_add_neg, Real.rpow_add hρ, Real.rpow_one]
    · rw [indicator_of_notMem h, indicator_of_notMem h, mul_zero]
  rw [setLIntegral_congr_fun measurableSet_Ioi e2, setLIntegral_indicator measurableSet_Iio,
    inter_comm, Ioi_inter_Iio]
  have : IntegrableOn (fun ρ : ℝ => ρ ^ (1 - 2*s)) (Ioo 0 r) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff hr).2 (by linarith)
  exact this.lintegral_lt_top

theorem far_fin {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    ∫⁻ h in (ball (0:ℂ) r)ᶜ, ker s h < ⊤ := by
  have hF : Measurable ((Ici r).indicator fun ρ : ℝ => ENNReal.ofReal (ρ ^ (-(2 + 2*s)))) :=
    (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).indicator measurableSet_Ici
  have e : ((ball (0:ℂ) r)ᶜ).indicator (ker s) =
      fun h => (Ici r).indicator (fun ρ : ℝ => ENNReal.ofReal (ρ ^ (-(2 + 2*s)))) ‖h‖ := by
    funext h
    simp [indicator, mem_ball_zero_iff, ker, not_lt]
  rw [← lintegral_indicator measurableSet_ball.compl, e, lintegral_radial hF]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  have e2 : ∀ ρ ∈ Ioi (0:ℝ),
      ENNReal.ofReal ρ * (Ici r).indicator (fun ρ : ℝ => ENNReal.ofReal (ρ ^ (-(2 + 2*s)))) ρ =
        (Ici r).indicator (fun ρ : ℝ => ENNReal.ofReal (ρ ^ (-1 - 2*s))) ρ := by
    intro ρ hρ
    by_cases h : ρ ∈ Ici r
    · rw [indicator_of_mem h, indicator_of_mem h, ← ENNReal.ofReal_mul (le_of_lt hρ),
        show -1 - 2*s = 1 + -(2 + 2*s) by ring, Real.rpow_add hρ, Real.rpow_one]
    · rw [indicator_of_notMem h, indicator_of_notMem h, mul_zero]
  rw [setLIntegral_congr_fun measurableSet_Ioi e2, setLIntegral_indicator measurableSet_Ici,
    inter_eq_left.2 (show Ici r ⊆ Ioi 0 from fun x hx => lt_of_lt_of_le hr hx)]
  have : IntegrableOn (fun ρ : ℝ => ρ ^ (-1 - 2*s)) (Ici r) :=
    (integrableOn_Ici_iff_integrableOn_Ioi (hb := enorm_ne_top)).2 (integrableOn_Ioi_rpow_of_lt (by linarith) hr)
  exact this.lintegral_lt_top

theorem sq_ker (s : ℝ) (hs : 0 < s) (h : ℂ) :
    ENNReal.ofReal (‖h‖^2) * ker s h = ENNReal.ofReal (‖h‖ ^ (-(2*s))) := by
  unfold ker
  rw [← ENNReal.ofReal_mul (sq_nonneg _)]
  congr 1
  rcases eq_or_ne h 0 with h0 | h0
  · rw [h0, norm_zero, Real.zero_rpow (by linarith : -(2*s) ≠ 0)]
    simp
  have hn : 0 < ‖h‖ := norm_pos_iff.2 h0
  rw [← Real.rpow_natCast, ← Real.rpow_add hn]
  congr 1
  push_cast
  ring

/-! ### The Fourier side -/

def fsq (φ : ℂ → ℝ) (ξ : ℂ) : ℝ≥0∞ := ENNReal.ofReal (‖𝓕 (cplx φ) ξ‖ ^ 2)

def mult (t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (‖Complex.exp (((2*π*t : ℝ) : ℂ) * Complex.I) - 1‖ ^ 2)

def cst (s : ℝ) : ℝ≥0∞ := ∫⁻ u : ℂ, ker s u * mult u.re

theorem measurable_mult : Measurable mult := by
  refine ENNReal.measurable_ofReal.comp (Continuous.measurable ?_)
  fun_prop

theorem measurable_fsq {φ : ℂ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    Measurable (fsq φ) :=
  ENNReal.measurable_ofReal.comp ((continuous_fourier_cplx hφ hc).norm.pow 2).measurable

theorem planch {φ : ℂ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    l2 φ = ∫⁻ ξ, fsq φ ξ := by
  have hc2 : HasCompactSupport (fun x => φ x ^ 2) := hc.mono fun x hx h => hx (by simp [h])
  have hk2 : Continuous (fun x => φ x ^ 2) := hφ.continuous.pow 2
  have h1 : Integrable (fun x => φ x ^ 2) := hk2.integrable_of_hasCompactSupport hc2
  have h2 : Integrable fun ξ => ‖𝓕 (cplx φ) ξ‖ ^ 2 := by
    have := integrable_weight hφ hc (s := 0) le_rfl
    simpa using this
  unfold l2 fsq
  rw [← ofReal_integral_eq_lintegral_ofReal h1 (Eventually.of_forall fun _ => sq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal h2 (Eventually.of_forall fun _ => sq_nonneg _),
    fourier_cplx_eq hφ hc, SchwartzMap.integral_norm_sq_fourier]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change φ x ^ 2 = ‖((φ x : ℝ) : ℂ)‖ ^ 2
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem fourier_diff {φ : ℂ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (h ξ : ℂ) :
    𝓕 (cplx fun x => φ (x+h) - φ x) ξ =
      (Complex.exp (((2*π*inner ℝ h ξ : ℝ) : ℂ) * Complex.I) - 1) * 𝓕 (cplx φ) ξ := by
  have hi : Integrable (cplx φ) :=
    (Complex.continuous_ofReal.comp hφ.continuous).integrable_of_hasCompactSupport
      (hc.comp_left (g := fun t : ℝ => (t:ℂ)) (by norm_num))
  have ht : 𝓕 (fun x => cplx φ (x+h)) ξ =
      Complex.exp (((2*π*inner ℝ h ξ : ℝ) : ℂ) * Complex.I) * 𝓕 (cplx φ) ξ := by
    have := congrFun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar volume
      (innerₗ ℂ) (cplx φ) h) ξ
    refine this.trans ?_
    rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply]
    rfl
  have i1 : ∀ f : ℂ → ℂ, Integrable f →
      Integrable (fun v : ℂ => Real.fourierChar (-(inner ℝ v ξ)) • f v) :=
    fun f hf => (Real.fourierIntegral_convergent_iff ξ).2 hf
  have hs : 𝓕 (cplx fun x => φ (x+h) - φ x) ξ =
      𝓕 (fun x => cplx φ (x+h)) ξ - 𝓕 (cplx φ) ξ := by
    rw [Real.fourier_eq, Real.fourier_eq, Real.fourier_eq,
      ← integral_sub (i1 _ (hi.comp_add_right h)) (i1 _ hi)]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    change _ • (((φ (v+h) - φ v : ℝ)) : ℂ) = _
    rw [Complex.ofReal_sub, smul_sub]
    rfl
  rw [hs, ht]
  ring

theorem diff_eq {φ : ℂ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (h : ℂ) :
    ∫⁻ x, ENNReal.ofReal ((φ (x+h) - φ x)^2) = ∫⁻ ξ, mult (inner ℝ h ξ) * fsq φ ξ := by
  have hd : ContDiff ℝ ∞ (fun x => φ (x+h) - φ x) :=
    (hφ.comp (contDiff_id.add contDiff_const)).sub hφ
  have hdc : HasCompactSupport (fun x => φ (x+h) - φ x) :=
    (hc.comp_homeomorph (Homeomorph.addRight h)).sub hc
  change l2 (fun x => φ (x+h) - φ x) = _
  rw [planch hd hdc]
  refine lintegral_congr fun ξ => ?_
  unfold fsq mult
  rw [fourier_diff hφ hc, norm_mul, mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]

/-! ### Change of variables -/

theorem lintegral_conf {V : Set ℂ} (hV : IsOpen V) {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g V)
    (hi : InjOn g V) {A : Set ℂ} (hA : MeasurableSet A) (hAV : A ⊆ V) (F : ℂ → ℝ≥0∞) :
    ∫⁻ y in g '' A, F y = ∫⁻ x in A, ENNReal.ofReal (‖deriv g x‖^2) * F (g x) := by
  have hf : ∀ x ∈ A, HasFDerivWithinAt g
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv g x)).restrictScalars ℝ) A x :=
    fun x hx => (((hg.differentiableAt (hV.mem_nhds (hAV hx))).hasDerivAt.hasFDerivAt
      ).restrictScalars ℝ).hasFDerivWithinAt
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hA hf (hi.mono hAV)]
  refine lintegral_congr fun x => ?_
  have e : ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv g x)).restrictScalars ℝ).det =
      ‖deriv g x‖^2 := by
    change LinearMap.det (LinearMap.restrictScalars ℝ
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv g x)) : ℂ →ₗ[ℂ] ℂ)) = _
    rw [LinearMap.det_restrictScalars, Algebra.norm_complex_apply]
    change Complex.normSq (ContinuousLinearMap.det
      (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv g x))) = _
    rw [ContinuousLinearMap.det_smulRight]
    simp [Complex.normSq_eq_norm_sq]
  rw [e, abs_of_nonneg (sq_nonneg _)]

/-! ### The difference form is the weighted Fourier integral -/

theorem inner_int {s : ℝ} (hs : 0 < s) (ξ : ℂ) :
    ∫⁻ h : ℂ, ker s h * mult (inner ℝ h ξ) = cst s * ENNReal.ofReal (‖ξ‖ ^ (2*s)) := by
  rcases eq_or_ne ξ 0 with h0 | h0
  · subst h0
    simp [mult, Real.zero_rpow (by positivity : (2*s) ≠ 0)]
  set a : ℂ := ξ / (‖ξ‖^2 : ℝ) with ha
  have hn : 0 < ‖ξ‖ := norm_pos_iff.2 h0
  have ha0 : a ≠ 0 := div_ne_zero h0 (by exact_mod_cast (pow_ne_zero 2 hn.ne'))
  have hna : ‖a‖ = ‖ξ‖⁻¹ := by
    rw [ha, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (pow_pos hn 2)]
    field_simp
  have hsur : (fun u => a * u) '' univ = univ := by
    rw [image_univ]
    exact (mul_left_surjective₀ ha0).range_eq
  have hcv := lintegral_conf isOpen_univ (g := fun u => a * u)
    (differentiable_id.const_mul a).differentiableOn (mul_right_injective₀ ha0).injOn
    MeasurableSet.univ subset_rfl (fun h => ker s h * mult (inner ℝ h ξ))
  rw [hsur, Measure.restrict_univ] at hcv
  rw [hcv]
  have e : ∀ u : ℂ, ENNReal.ofReal (‖deriv (fun u => a * u) u‖^2) *
      (ker s (a*u) * mult (inner ℝ (a*u) ξ)) =
        ENNReal.ofReal (‖ξ‖ ^ (2*s)) * (ker s u * mult u.re) := by
    intro u
    have h1 : deriv (fun u => a * u) u = a := by
      simp [deriv_const_mul_field]
    have h2 : inner ℝ (a*u) ξ = u.re := by
      have h3 : ξ * (starRingEnd ℂ) ξ = ((‖ξ‖^2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have h4 : ξ * (starRingEnd ℂ) (a*u) = (starRingEnd ℂ) u := by
        have hq : ((‖ξ‖^2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (pow_ne_zero 2 hn.ne')
        rw [map_mul, ha, map_div₀, Complex.conj_ofReal]
        rw [show ξ * ((starRingEnd ℂ) ξ / ((‖ξ‖^2 : ℝ) : ℂ) * (starRingEnd ℂ) u) =
          (ξ * (starRingEnd ℂ) ξ) / ((‖ξ‖^2 : ℝ) : ℂ) * (starRingEnd ℂ) u by ring, h3,
          div_self hq, one_mul]
      rw [Complex.inner, h4, Complex.conj_re]
    have h5 : ENNReal.ofReal (‖a‖^2) * ker s (a*u) =
        ENNReal.ofReal (‖ξ‖ ^ (2*s)) * ker s u := by
      unfold ker
      rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _), hna,
        Real.inv_rpow (norm_nonneg _), ← Real.rpow_neg (norm_nonneg _), neg_neg,
        ← mul_assoc]
      congr 1
      rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hn.le, ← Real.rpow_add hn]
      congr 1
      push_cast
      ring
    rw [h1, h2, ← mul_assoc, h5, mul_assoc]
  rw [lintegral_congr e, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    mul_comm]
  rfl

theorem gag_eq {s : ℝ} (hs : 0 < s) {φ : ℂ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    gag s φ = cst s * ∫⁻ ξ, ENNReal.ofReal (‖ξ‖ ^ (2*s)) * fsq φ ξ := by
  have hm : Measurable fun p : ℂ × ℂ => ker s p.1 * (mult (inner ℝ p.1 p.2) * fsq φ p.2) :=
    ((measurable_ker s).comp measurable_fst).mul
      ((measurable_mult.comp (measurable_fst.inner measurable_snd)).mul
        ((measurable_fsq hφ hc).comp measurable_snd))
  have hm2 : ∀ h : ℂ, Measurable fun ξ : ℂ => mult (inner ℝ h ξ) * fsq φ ξ := fun h =>
    (measurable_mult.comp (measurable_const.inner measurable_id)).mul (measurable_fsq hφ hc)
  have h1 : gag s φ = ∫⁻ h : ℂ, ∫⁻ ξ : ℂ, ker s h * (mult (inner ℝ h ξ) * fsq φ ξ) := by
    refine lintegral_congr fun h => ?_
    rw [diff_eq hφ hc, lintegral_const_mul _ (hm2 h)]
  rw [h1, lintegral_lintegral_swap hm.aemeasurable,
    ← lintegral_const_mul'' _ (f := fun ξ => ENNReal.ofReal (‖ξ‖ ^ (2*s)) * fsq φ ξ)
      ((ENNReal.measurable_ofReal.comp (measurable_norm.pow_const _)).mul
        (measurable_fsq hφ hc)).aemeasurable]
  refine lintegral_congr fun ξ => ?_
  have e : ∀ h : ℂ, ker s h * (mult (inner ℝ h ξ) * fsq φ ξ) =
      (ker s h * mult (inner ℝ h ξ)) * fsq φ ξ := fun h => (mul_assoc _ _ _).symm
  have hk : Measurable fun h : ℂ => ker s h * mult (inner ℝ h ξ) := by
    have hin : Measurable fun h : ℂ => inner ℝ h ξ :=
      (continuous_id.inner continuous_const).measurable
    exact (measurable_ker s).mul (measurable_mult.comp hin)
  rw [lintegral_congr e, lintegral_mul_const (fsq φ ξ) hk, inner_int hs, mul_assoc]

theorem cst_ne_zero (s : ℝ) : cst s ≠ 0 := by
  unfold cst
  have hm : Measurable fun u : ℂ => ker s u * mult u.re :=
    (measurable_ker s).mul (measurable_mult.comp Complex.measurable_re)
  refine ne_of_gt ((lintegral_pos_iff_support hm).2 ?_)
  set O : Set ℂ := Complex.re ⁻¹' Ioo (1/4) (3/4) with hO
  have hOo : IsOpen O := isOpen_Ioo.preimage Complex.continuous_re
  have hne : O.Nonempty := ⟨((1/2 : ℝ) : ℂ), by
    change ((1/2 : ℝ) : ℂ).re ∈ Ioo (1/4 : ℝ) (3/4)
    rw [Complex.ofReal_re]; norm_num⟩
  refine lt_of_lt_of_le (hOo.measure_pos volume hne) (measure_mono fun u hu => ?_)
  have hu0 : u ≠ 0 := fun c => by
    rw [c] at hu
    have h1 : (1/4 : ℝ) < 0 := by simpa using hu.1
    linarith
  refine mul_ne_zero ?_ ?_
  · exact (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos (norm_pos_iff.2 hu0) _)).ne'
  · refine (ENNReal.ofReal_pos.2 (pow_pos (norm_pos_iff.2 (sub_ne_zero.2 fun c => ?_)) 2)).ne'
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 c
    have h2 : 2*π*u.re = n * (2*π) := by
      have := congrArg Complex.im hn
      simpa using this
    have h3 : u.re = n := by
      have hπ : (0:ℝ) < 2*π := by positivity
      exact mul_left_cancel₀ hπ.ne' (by rw [h2]; ring)
    have h4 : (0:ℝ) < n := by
      have : (1/4 : ℝ) < n := h3 ▸ hu.1
      linarith
    have h5 : (n:ℝ) < 1 := by
      have : (n:ℝ) < 3/4 := h3 ▸ hu.2
      linarith
    have h6 : 0 < n := by exact_mod_cast h4
    have h7 : n < 1 := by exact_mod_cast h5
    omega

theorem cst_ne_top {s : ℝ} (hs : 0 < s) (hs1 : s < 1) : cst s ≠ ⊤ := by
  unfold cst
  rw [← lintegral_add_compl _ (measurableSet_ball (x := (0:ℂ)) (ε := 1))]
  refine ENNReal.add_ne_top.2 ⟨?_, ?_⟩
  · have h1 : ∫⁻ u in ball (0:ℂ) 1, ker s u * mult u.re ≤
        ∫⁻ u in ball (0:ℂ) 1, ENNReal.ofReal ((2*π)^2) * ENNReal.ofReal (‖u‖ ^ (-(2*s))) := by
      refine lintegral_mono fun u => ?_
      have h2 : mult u.re ≤ ENNReal.ofReal ((2*π)^2) * ENNReal.ofReal (‖u‖^2) := by
        unfold mult
        rw [← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow]
        refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
        rw [mul_comm ((_ : ℝ) : ℂ)]
        refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2*π)]
        exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm u) (by positivity)
      calc ker s u * mult u.re
          ≤ ker s u * (ENNReal.ofReal ((2*π)^2) * ENNReal.ofReal (‖u‖^2)) := by gcongr
        _ = ENNReal.ofReal ((2*π)^2) * (ENNReal.ofReal (‖u‖^2) * ker s u) := by ring
        _ = _ := by rw [sq_ker s hs]
    refine ne_top_of_le_ne_top ?_ h1
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (near_fin hs1 one_pos).ne
  · have h1 : ∫⁻ u in (ball (0:ℂ) 1)ᶜ, ker s u * mult u.re ≤
        ∫⁻ u in (ball (0:ℂ) 1)ᶜ, ENNReal.ofReal 4 * ker s u := by
      refine lintegral_mono fun u => ?_
      have h2 : mult u.re ≤ ENNReal.ofReal 4 := by
        unfold mult
        refine ENNReal.ofReal_le_ofReal ?_
        have h3 : ‖Complex.exp (((2*π*u.re : ℝ) : ℂ) * Complex.I) - 1‖ ≤ 2 := by
          refine (norm_sub_le _ _).trans ?_
          rw [Complex.norm_exp_ofReal_mul_I, norm_one]
          norm_num
        have := pow_le_pow_left₀ (norm_nonneg _) h3 2
        linarith
      rw [mul_comm (ENNReal.ofReal 4)]
      gcongr
    refine ne_top_of_le_ne_top ?_ h1
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (far_fin hs one_pos).ne

/-! ### Comparison with `sobolevSq` -/

def sobL (s : ℝ) (φ : ℂ → ℝ) : ℝ≥0∞ :=
  ∫⁻ ξ : ℂ, ENNReal.ofReal ((1 + ‖ξ‖^2)^s *
    ‖∫ z : ℂ, (φ z : ℂ) * cis (-(ξ.re*z.re + ξ.im*z.im))‖^2)

def wfs (s : ℝ) (φ : ℂ → ℝ) : ℝ≥0∞ :=
  ∫⁻ ξ, ENNReal.ofReal ((1 + ‖(2*π) • ξ‖^2)^s) * fsq φ ξ

theorem sobL_eq (s : ℝ) {φ : ℂ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : 0 ≤ s) :
    sobL s φ = ENNReal.ofReal ((2*π)^2) * wfs s φ := by
  have hπ : (0 : ℝ) < 2 * π := by positivity
  set G : ℂ → ℝ := fun η => (1 + ‖(2 * π) • η‖ ^ 2) ^ s * ‖𝓕 (cplx φ) η‖ ^ 2 with hG
  have hGc : Continuous G :=
    ((continuous_const.add ((continuous_const_smul _).norm.pow 2)).rpow_const
      fun _ => Or.inr hs).mul ((continuous_fourier_cplx hφ hc).norm.pow 2)
  have hm : Measurable fun η : ℂ => ENNReal.ofReal (G η) :=
    ENNReal.measurable_ofReal.comp hGc.measurable
  have e1 : sobL s φ = ∫⁻ ξ : ℂ, ENNReal.ofReal (G ((2 * π)⁻¹ • ξ)) := by
    refine lintegral_congr fun ξ => ?_
    simp only [hG, inner_eq_fourier, smul_inv_smul₀ hπ.ne']
  have e2 : wfs s φ = ∫⁻ η, ENNReal.ofReal (G η) := by
    refine lintegral_congr fun η => ?_
    unfold fsq
    rw [← ENNReal.ofReal_mul (by positivity)]
  rw [e1, e2]
  have hcv := lintegral_conf isOpen_univ (g := fun u : ℂ => ((2*π : ℝ) : ℂ) * u)
    (differentiable_id.const_mul _).differentiableOn
    (mul_right_injective₀ (by exact_mod_cast hπ.ne')).injOn
    MeasurableSet.univ subset_rfl (fun ξ => ENNReal.ofReal (G ((2 * π)⁻¹ • ξ)))
  have hsur : (fun u : ℂ => ((2*π : ℝ) : ℂ) * u) '' univ = univ := by
    rw [image_univ]
    exact (mul_left_surjective₀ (by exact_mod_cast hπ.ne')).range_eq
  rw [hsur, setLIntegral_univ, setLIntegral_univ] at hcv
  rw [hcv, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun u => ?_
  have h1 : deriv (fun u : ℂ => ((2*π : ℝ) : ℂ) * u) u = ((2*π : ℝ) : ℂ) := by
    simp [deriv_const_mul_field]
  have h2 : (2 * π)⁻¹ • (((2*π : ℝ) : ℂ) * u) = u := by
    rw [← Complex.real_smul, inv_smul_smul₀ hπ.ne']
  rw [h1, h2, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hπ]

theorem w_upper {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (ξ : ℂ) :
    (1 + ‖(2*π) • ξ‖^2)^s ≤ (2*π)^2 * (1 + ‖ξ‖^(2*s)) := by
  have hπ : (0 : ℝ) < 2 * π := by positivity
  have h1 : (1:ℝ) ≤ (2*π)^2 := by nlinarith [Real.pi_gt_three]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hπ, mul_pow]
  refine (Real.rpow_add_le_add_rpow zero_le_one (by positivity) hs.le hs1).trans ?_
  rw [Real.one_rpow, Real.mul_rpow (by positivity) (by positivity), mul_add, mul_one]
  refine add_le_add h1 (mul_le_mul ?_ ?_ (by positivity) (by positivity))
  · calc ((2*π)^2)^s ≤ ((2*π)^2)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le h1 hs1
      _ = _ := Real.rpow_one _
  · rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    exact le_of_eq (by norm_num)

theorem w_lower {s : ℝ} (hs : 0 < s) (ξ : ℂ) :
    1 + ‖ξ‖^(2*s) ≤ 2 * (1 + ‖(2*π) • ξ‖^2)^s := by
  have hπ : (0 : ℝ) < 2 * π := by positivity
  have h1 : (1:ℝ) ≤ (1 + ‖(2*π) • ξ‖^2)^s :=
    Real.one_le_rpow (le_add_of_nonneg_right (sq_nonneg _)) hs.le
  have h2 : ‖ξ‖^(2*s) ≤ (1 + ‖(2*π) • ξ‖^2)^s := by
    have e : ‖ξ‖^(2*s) = (‖ξ‖^2)^s := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
      norm_num
    rw [e]
    refine Real.rpow_le_rpow (sq_nonneg _) ?_ hs.le
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hπ, mul_pow]
    have : (1:ℝ) ≤ (2*π)^2 := by nlinarith [Real.pi_gt_three]
    nlinarith [mul_le_mul_of_nonneg_right this (sq_nonneg ‖ξ‖)]
  linarith

/-- `l2 + ∫ |ξ|^{2s} |φ̂|²`. -/
def hom (s : ℝ) (φ : ℂ → ℝ) : ℝ≥0∞ :=
  l2 φ + ∫⁻ ξ, ENNReal.ofReal (‖ξ‖ ^ (2*s)) * fsq φ ξ

theorem hom_eq {s : ℝ} {φ : ℂ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    hom s φ = ∫⁻ ξ, ENNReal.ofReal (1 + ‖ξ‖ ^ (2*s)) * fsq φ ξ := by
  unfold hom
  rw [planch hφ hc, ← lintegral_add_left (measurable_fsq hφ hc)]
  refine lintegral_congr fun ξ => ?_
  rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one, add_mul, one_mul]

theorem wfs_le_hom {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) {φ : ℂ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) : wfs s φ ≤ ENNReal.ofReal ((2*π)^2) * hom s φ := by
  rw [hom_eq hφ hc, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ξ => ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _)]
  gcongr
  exact w_upper hs hs1 ξ

theorem hom_le_wfs {s : ℝ} (hs : 0 < s) {φ : ℂ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) : hom s φ ≤ 2 * wfs s φ := by
  unfold wfs
  rw [hom_eq hφ hc, ← lintegral_const_mul' _ _ (by norm_num)]
  refine lintegral_mono fun ξ => ?_
  rw [← mul_assoc, show (2:ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    ← ENNReal.ofReal_mul zero_le_two]
  gcongr
  exact w_lower hs ξ

/-! ### The push -/

theorem push_energy {s : ℝ} (hs : 0 < s) (hs1 : s < 1) {V : Set ℂ} (hV : IsOpen V) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g V) (hi : InjOn g V) (hd : ∀ z ∈ V, deriv g z ≠ 0) {L : Set ℂ}
    (hL : IsCompact L) (hLV : L ⊆ V) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ φ ψ : ℂ → ℝ, Continuous φ → Continuous ψ → tsupport ψ ⊆ L →
      (∀ y ∈ V, ψ y = ‖deriv g y‖^2 * φ (g y)) →
      l2 ψ + gag s ψ ≤ C * (l2 φ + gag s φ) := by
  classical
  set G : ℂ → ℂ := V.piecewise g (fun _ => 0) with hGdef
  have hGm : Measurable G :=
    hg.continuousOn.measurable_piecewise continuousOn_const hV.measurableSet
  have hGg : ∀ x ∈ V, G x = g x := fun x hx => piecewise_eq_of_mem _ _ _ hx
  obtain ⟨r0, hr0, hsub⟩ := hL.exists_cthickening_subset_open hV hLV
  set r := r0/2 with hr
  have hrp : 0 < r := by positivity
  set N := cthickening r L with hN
  set M := cthickening r0 L with hM
  have hMc : IsCompact M := hL.cthickening
  have hMV : M ⊆ V := hsub
  have hNM : N ⊆ M := cthickening_mono (by rw [hr]; linarith) L
  have han : AnalyticOnNhd ℂ g V := hg.analyticOnNhd hV
  have hdan : AnalyticOnNhd ℂ (deriv g) V := han.deriv
  set J : ℂ → ℝ := fun y => ‖deriv g y‖^2 with hJ
  have hJs : ∀ x ∈ V, ContDiffAt ℝ 1 J x := fun x hx =>
    ((hdan x hx).contDiffAt.restrict_scalars ℝ).norm_sq ℝ
  have hJc : ContinuousOn J V := fun x hx => (hJs x hx).continuousAt.continuousWithinAt
  obtain ⟨B1, hB1⟩ : ∃ B, ∀ x ∈ M, ‖deriv g x‖ ≤ B :=
    hMc.exists_bound_of_continuousOn (hdan.continuousOn.mono hMV)
  obtain ⟨B2, hB2⟩ : ∃ B, ∀ x ∈ M, ‖fderiv ℝ J x‖ ≤ B := by
    have : ContDiffOn ℝ 1 J V := fun x hx => (hJs x hx).contDiffWithinAt
    exact hMc.exists_bound_of_continuousOn
      ((this.continuousOn_fderiv_of_isOpen hV le_rfl).mono hMV)
  obtain ⟨δ, hδ, hδJ⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ M, δ ≤ J x := by
    rcases M.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun x hx => by rw [h] at hx; exact hx.elim⟩
    obtain ⟨x0, hx0, hmin⟩ := hMc.exists_isMinOn h (hJc.mono hMV)
    exact ⟨J x0, pow_pos (norm_pos_iff.2 (hd x0 (hMV hx0))) 2, fun x hx => hmin hx⟩
  set B := max B1 1 with hB
  have hB0 : 0 < B := lt_of_lt_of_le one_pos (le_max_right _ _)
  set cn := ∫⁻ h in ball (0:ℂ) r, ENNReal.ofReal (‖h‖ ^ (-(2*s))) with hcn
  set cf := ∫⁻ h in (ball (0:ℂ) r)ᶜ, ker s h with hcf
  set a1 := ENNReal.ofReal (2 * (B^2)^2) *
    (ENNReal.ofReal (B ^ (2+2*s)) * ENNReal.ofReal ((δ^2)⁻¹)) with ha1
  set a2 := ENNReal.ofReal (2 * B2^2) * (cn * ENNReal.ofReal δ⁻¹) with ha2
  set a3 := ENNReal.ofReal (B^2) with ha3
  set a4 := 4 * cf with ha4
  refine ⟨a3 + a4 * a3 + a2 + a1, ?_, fun φ ψ hφ hψ hψL hrel => ?_⟩
  · have h1 : cn ≠ ⊤ := (near_fin hs1 hrp).ne
    have h2 : cf ≠ ⊤ := (far_fin hs hrp).ne
    have h3 : a4 ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) h2
    refine ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2
      ⟨ENNReal.ofReal_ne_top, ENNReal.mul_ne_top h3 ENNReal.ofReal_ne_top⟩, ?_⟩, ?_⟩
    · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top h1 ENNReal.ofReal_ne_top)
    · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
  have hMm : MeasurableSet M := isClosed_cthickening.measurableSet
  have hNm : MeasurableSet N := isClosed_cthickening.measurableSet
  have ψ0 : ∀ x ∉ L, ψ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun c => hx (hψL c)
  -- `J` on `M`
  have hJB : ∀ x ∈ M, J x ≤ B^2 := fun x hx =>
    pow_le_pow_left₀ (norm_nonneg _) ((hB1 x hx).trans (le_max_left _ _)) 2
  have hgV : ∀ A : Set ℂ, MeasurableSet A → A ⊆ V → ∀ F : ℂ → ℝ≥0∞,
      ∫⁻ x in A, ENNReal.ofReal (J x) * F (G x) ≤ ∫⁻ y, F y := by
    intro A hA hAV F
    have e : ∀ x ∈ A, ENNReal.ofReal (J x) * F (G x) = ENNReal.ofReal (‖deriv g x‖^2) * F (g x) :=
      fun x hx => by rw [hGg x (hAV hx)]
    rw [setLIntegral_congr_fun hA e, ← lintegral_conf hV hg hi hA hAV F]
    exact setLIntegral_le_lintegral _ _
  have hl2 : l2 ψ ≤ a3 * l2 φ := by
    have h1 : l2 ψ = ∫⁻ x in L, ENNReal.ofReal (ψ x ^ 2) := by
      refine (setLIntegral_eq_of_support_subset fun x hx => ?_).symm
      by_contra c
      exact hx (show ENNReal.ofReal (ψ x ^ 2) = 0 by rw [ψ0 x c]; simp)
    have h2 : ∫⁻ x in L, ENNReal.ofReal (ψ x ^ 2) ≤
        ∫⁻ x in L, a3 * (ENNReal.ofReal (J x) * ENNReal.ofReal (φ (G x) ^ 2)) := by
      refine setLIntegral_mono' hL.measurableSet fun x hx => ?_
      have hxM : x ∈ M := self_subset_cthickening L hx
      have hJ0 : 0 ≤ J x := sq_nonneg _
      rw [ha3, ← ENNReal.ofReal_mul hJ0, ← ENNReal.ofReal_mul (sq_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hrel x (hLV hx), hGg x (hLV hx)]
      change (J x * φ (g x))^2 ≤ B^2 * (J x * φ (g x)^2)
      rw [mul_pow, sq (J x), mul_assoc]
      exact mul_le_mul_of_nonneg_right (hJB x hxM) (mul_nonneg hJ0 (sq_nonneg _))
    rw [h1]
    refine h2.trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    gcongr
    exact hgV L hL.measurableSet hLV fun y => ENNReal.ofReal (φ y ^ 2)
  set D2 : ℂ → ℂ → ℝ≥0∞ := fun x h => ENNReal.ofReal ((φ (G (x+h)) - φ (G x))^2) with hD2
  have hD2m : Measurable (uncurry D2) :=
    ENNReal.measurable_ofReal.comp
      (((hφ.measurable.comp (hGm.comp (measurable_fst.add measurable_snd))).sub
        (hφ.measurable.comp (hGm.comp measurable_fst))).pow_const 2)
  set E2 : ℂ → ℝ≥0∞ := fun x => ENNReal.ofReal (φ (G x) ^ 2) with hE2
  have hE2m : Measurable E2 :=
    ENNReal.measurable_ofReal.comp ((hφ.measurable.comp hGm).pow_const 2)
  have hE : ∫⁻ x in N, E2 x ≤ ENNReal.ofReal δ⁻¹ * l2 φ := by
    have h1 : ∫⁻ x in N, E2 x ≤
        ∫⁻ x in N, ENNReal.ofReal δ⁻¹ * (ENNReal.ofReal (J x) * E2 x) := by
      refine setLIntegral_mono' hNm fun x hx => ?_
      rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hδ.le)]
      refine le_mul_of_one_le_left zero_le (ENNReal.one_le_ofReal.2 ?_)
      rw [inv_mul_eq_div, one_le_div hδ]
      exact hδJ x (hNM hx)
    refine h1.trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    gcongr
    exact hgV N hNm (hNM.trans hMV) fun y => ENNReal.ofReal (φ y ^ 2)
  -- the near part, pointwise
  have near : ∀ h ∈ ball (0:ℂ) r, ∫⁻ x, ENNReal.ofReal ((ψ (x+h) - ψ x)^2) ≤
      ENNReal.ofReal (2 * (B^2)^2) * (∫⁻ x in N, D2 x h) +
      ENNReal.ofReal (2 * B2^2) * (ENNReal.ofReal (‖h‖^2) * ∫⁻ x in N, E2 x) := by
    intro h hh
    rw [mem_ball_zero_iff] at hh
    have h1 : ∫⁻ x, ENNReal.ofReal ((ψ (x+h) - ψ x)^2) =
        ∫⁻ x in N, ENNReal.ofReal ((ψ (x+h) - ψ x)^2) := by
      refine (setLIntegral_eq_of_support_subset fun x hx => ?_).symm
      by_contra c
      have c1 : x ∉ L := fun k => c (self_subset_cthickening L k)
      have c2 : x + h ∉ L := fun k => c (mem_cthickening_of_dist_le x (x+h) r L k (by
        rw [dist_self_add_right]; exact hh.le))
      exact hx (show ENNReal.ofReal ((ψ (x+h) - ψ x)^2) = 0 by rw [ψ0 _ c1, ψ0 _ c2]; simp)
    rw [h1, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' (ENNReal.ofReal (‖h‖^2)) _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' (ENNReal.ofReal (2 * B2^2)) _ ENNReal.ofReal_ne_top,
      ← lintegral_add_left (show Measurable fun a => ENNReal.ofReal (2 * (B^2)^2) * D2 a h from
        (hD2m.comp (measurable_id.prodMk measurable_const)).const_mul _)]
    refine setLIntegral_mono' hNm fun x hx => ?_
    have hseg : segment ℝ x (x+h) ⊆ M := by
      intro z hz
      obtain ⟨y, hy, hxy⟩ : ∃ y ∈ L, dist x y ≤ r := by
        have := hL.cthickening_eq_biUnion_closedBall hrp.le
        rw [hN, this] at hx
        obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 hx
        exact ⟨y, hy, hxy⟩
      refine mem_cthickening_of_dist_le z y r0 L hy ?_
      have h3 : dist z x ≤ r := by
        have := (convex_closedBall x r).segment_subset (mem_closedBall_self hrp.le)
          (show x + h ∈ closedBall x r by
            rw [mem_closedBall, dist_self_add_left]; exact hh.le) hz
        exact this
      have := dist_triangle z x y
      rw [hr] at h3 hxy
      linarith
    have hxM : x ∈ M := hseg (left_mem_segment ℝ _ _)
    have hxhM : x + h ∈ M := hseg (right_mem_segment ℝ _ _)
    have hΔ : ‖J (x+h) - J x‖ ≤ B2 * ‖(x+h) - x‖ :=
      (convex_segment x (x+h)).norm_image_sub_le_of_norm_fderiv_le
        (fun z hz => (hJs z (hMV (hseg hz))).differentiableAt one_ne_zero)
        (fun z hz => hB2 z (hseg hz)) (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
    rw [add_sub_cancel_left, Real.norm_eq_abs] at hΔ
    have hB20 : 0 ≤ B2 := (norm_nonneg _).trans (hB2 x hxM)
    change _ ≤ ENNReal.ofReal (2 * (B^2)^2) * D2 x h +
      ENNReal.ofReal (2 * B2^2) * (ENNReal.ofReal (‖h‖^2) * E2 x)
    rw [hD2, hE2]
    dsimp only
    rw [← ENNReal.ofReal_mul (sq_nonneg ‖h‖), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hrel _ (hMV hxM), hrel _ (hMV hxhM), hGg _ (hMV hxM), hGg _ (hMV hxhM)]
    change (J (x+h) * φ (g (x+h)) - J x * φ (g x))^2 ≤ _
    have hsplit : J (x+h) * φ (g (x+h)) - J x * φ (g x) =
        J (x+h) * (φ (g (x+h)) - φ (g x)) + (J (x+h) - J x) * φ (g x) := by ring
    rw [hsplit]
    have h4 : ∀ p q : ℝ, (p+q)^2 ≤ 2*p^2 + 2*q^2 := fun p q => by nlinarith [sq_nonneg (p-q)]
    refine (h4 _ _).trans (add_le_add ?_ ?_)
    · rw [mul_pow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (sq_nonneg _) (hJB _ hxhM) 2) zero_le_two) (sq_nonneg _)
    · have h5 : (J (x+h) - J x)^2 ≤ (B2 * ‖h‖)^2 := by
        rw [← sq_abs (J (x+h) - J x)]
        exact pow_le_pow_left₀ (abs_nonneg _) hΔ 2
      calc 2 * ((J (x+h) - J x) * φ (g x))^2
          = 2 * (J (x+h) - J x)^2 * φ (g x)^2 := by ring
        _ ≤ 2 * (B2 * ‖h‖)^2 * φ (g x)^2 := by gcongr
        _ = _ := by ring
  have far : ∀ h : ℂ, ∫⁻ x, ENNReal.ofReal ((ψ (x+h) - ψ x)^2) ≤ 4 * l2 ψ := by
    intro h
    have h1 : ∫⁻ x, ENNReal.ofReal ((ψ (x+h) - ψ x)^2) ≤
        ∫⁻ x, (2 * ENNReal.ofReal (ψ (x+h) ^ 2) + 2 * ENNReal.ofReal (ψ x ^ 2)) := by
      refine lintegral_mono fun x => ?_
      rw [show (2:ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul zero_le_two,
        ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (ψ (x+h) + ψ x)])
    refine h1.trans (le_of_eq ?_)
    have hm : Measurable fun x => ENNReal.ofReal (ψ x ^ 2) :=
      ENNReal.measurable_ofReal.comp (hψ.measurable.pow_const 2)
    rw [lintegral_add_left (f := fun x => 2 * ENNReal.ofReal (ψ (x+h) ^ 2))
        ((hm.comp (measurable_add_const h)).const_mul 2),
      lintegral_const_mul' 2 _ (by norm_num), lintegral_const_mul' 2 _ (by norm_num),
      lintegral_add_right_eq_self (fun x => ENNReal.ofReal (ψ x ^ 2)) h]
    unfold l2
    ring
  -- the double integral of the first near term
  have T1 : ∫⁻ h in ball (0:ℂ) r, ker s h * ∫⁻ x in N, D2 x h ≤
      (ENNReal.ofReal (B ^ (2+2*s)) * ENNReal.ofReal ((δ^2)⁻¹)) * gag s φ := by
    set Φ : ℂ → ℂ → ℝ≥0∞ := fun u v => ker s (v-u) * ENNReal.ofReal ((φ v - φ u)^2) with hΦ
    have hΦm : Measurable (uncurry Φ) :=
      ((measurable_ker s).comp (measurable_snd.sub measurable_fst)).mul
        (ENNReal.measurable_ofReal.comp
          (((hφ.measurable.comp measurable_snd).sub
            (hφ.measurable.comp measurable_fst)).pow_const 2))
    have hgag : ∫⁻ u, ∫⁻ v, Φ u v = gag s φ := by
      have h1 : ∀ u, ∫⁻ v, Φ u v = ∫⁻ h, Φ u (u+h) := fun u =>
        (lintegral_add_left_eq_self (fun v => Φ u v) u).symm
      simp only [h1]
      rw [lintegral_lintegral_swap]
      · refine lintegral_congr fun h => ?_
        simp only [hΦ, add_sub_cancel_left]
        rw [lintegral_const_mul' _ _ (show ker s h ≠ ⊤ from ENNReal.ofReal_ne_top)]
      · exact (hΦm.comp (measurable_fst.prodMk (measurable_fst.add measurable_snd))).aemeasurable
    have s1 : ∫⁻ h in ball (0:ℂ) r, ker s h * ∫⁻ x in N, D2 x h =
        ∫⁻ x in N, ∫⁻ h in ball (0:ℂ) r, ker s h * D2 x h := by
      have e : ∀ h : ℂ, ker s h * ∫⁻ x in N, D2 x h = ∫⁻ x in N, ker s h * D2 x h := fun h =>
        (lintegral_const_mul' _ _ (show ker s h ≠ ⊤ from ENNReal.ofReal_ne_top)).symm
      simp only [e]
      refine lintegral_lintegral_swap ?_
      exact (((measurable_ker s).comp measurable_fst).mul
        (hD2m.comp measurable_swap)).aemeasurable
    have s2 : ∀ x ∈ N, ∫⁻ h in ball (0:ℂ) r, ker s h * D2 x h ≤
        (ENNReal.ofReal (B ^ (2+2*s)) * ENNReal.ofReal ((δ^2)⁻¹)) *
          (ENNReal.ofReal (J x) * ∫⁻ y in V, ENNReal.ofReal (J y) * Φ (G x) (G y)) := by
      intro x hx
      have hxM := hNM hx
      have e1 : ∫⁻ h in ball (0:ℂ) r, ker s h * D2 x h =
          ∫⁻ y in ball x r, ker s (y - x) * ENNReal.ofReal ((φ (G y) - φ (G x))^2) := by
        have := (measurePreserving_add_left volume x).setLIntegral_comp_preimage_emb
          (MeasurableEquiv.addLeft x).measurableEmbedding
          (fun y => ker s (y - x) * ENNReal.ofReal ((φ (G y) - φ (G x))^2)) (ball x r)
        rw [← this, preimage_add_ball, sub_self]
        simp only [add_sub_cancel_left, hD2]
      rw [e1]
      have hbM : ball x r ⊆ M := by
        intro y hy
        obtain ⟨y0, hy0, hxy⟩ : ∃ y0 ∈ L, dist x y0 ≤ r := by
          have := hL.cthickening_eq_biUnion_closedBall hrp.le
          rw [hN, this] at hx
          obtain ⟨y0, hy0, hxy⟩ := mem_iUnion₂.1 hx
          exact ⟨y0, hy0, hxy⟩
        refine mem_cthickening_of_dist_le y y0 r0 L hy0 ?_
        have := dist_triangle y x y0
        rw [mem_ball] at hy
        rw [hr] at hy hxy
        linarith
      have e2 : ∀ y ∈ ball x r, ker s (y - x) * ENNReal.ofReal ((φ (G y) - φ (G x))^2) ≤
          (ENNReal.ofReal (B ^ (2+2*s)) * ENNReal.ofReal ((δ^2)⁻¹)) *
            (ENNReal.ofReal (J x) * (ENNReal.ofReal (J y) * Φ (G x) (G y))) := by
        intro y hy
        have hyM := hbM hy
        have hk : ker s (y - x) ≤ ENNReal.ofReal (B ^ (2+2*s)) * ker s (G y - G x) := by
          rcases eq_or_ne y x with c | c
          · rw [c]
            unfold ker
            rw [sub_self, norm_zero, Real.zero_rpow (by linarith : -(2+2*s) ≠ 0),
              ENNReal.ofReal_zero]
            exact zero_le
          have hxy : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 c)
          have hgg : 0 < ‖g y - g x‖ := norm_pos_iff.2 (sub_ne_zero.2 fun k =>
            c (hi (hMV hyM) (hMV hxM) k))
          have hLip : ‖g y - g x‖ ≤ B * ‖y - x‖ := by
            have hseg : segment ℝ x y ⊆ M := by
              refine ((convex_ball x r).segment_subset (mem_ball_self hrp) hy).trans hbM
            exact (convex_segment x y).norm_image_sub_le_of_norm_deriv_le
              (fun z hz => hg.differentiableAt (hV.mem_nhds (hMV (hseg hz))))
              (fun z hz => (hB1 z (hseg hz)).trans (le_max_left _ _))
              (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
          unfold ker
          rw [← ENNReal.ofReal_mul (by positivity), hGg _ (hMV hyM), hGg _ (hMV hxM)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [Real.rpow_neg (norm_nonneg _), Real.rpow_neg (norm_nonneg _), ← div_eq_mul_inv,
            inv_eq_one_div, div_le_div_iff₀ (Real.rpow_pos_of_pos hxy _)
              (Real.rpow_pos_of_pos hgg _), one_mul, ← Real.mul_rpow hB0.le (norm_nonneg _)]
          exact Real.rpow_le_rpow (norm_nonneg _) hLip (by linarith)
        have hone : (1:ℝ≥0∞) ≤ ENNReal.ofReal ((δ^2)⁻¹) *
            (ENNReal.ofReal (J x) * ENNReal.ofReal (J y)) := by
          rw [← ENNReal.ofReal_mul (show 0 ≤ J x from sq_nonneg _),
            ← ENNReal.ofReal_mul (by positivity), ENNReal.one_le_ofReal, inv_mul_eq_div,
            one_le_div (by positivity), sq]
          exact mul_le_mul (hδJ x hxM) (hδJ y hyM) hδ.le (sq_nonneg _)
        calc ker s (y - x) * ENNReal.ofReal ((φ (G y) - φ (G x))^2)
            ≤ (ENNReal.ofReal (B ^ (2+2*s)) * ker s (G y - G x)) *
                ENNReal.ofReal ((φ (G y) - φ (G x))^2) := by gcongr
          _ = ENNReal.ofReal (B ^ (2+2*s)) * Φ (G x) (G y) * 1 := by
              rw [hΦ, mul_one, mul_assoc]
          _ ≤ ENNReal.ofReal (B ^ (2+2*s)) * Φ (G x) (G y) *
                (ENNReal.ofReal ((δ^2)⁻¹) * (ENNReal.ofReal (J x) * ENNReal.ofReal (J y))) := by
              gcongr
          _ = _ := by ring
      refine (setLIntegral_mono' measurableSet_ball e2).trans ?_
      rw [lintegral_const_mul' _ _
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),
        lintegral_const_mul' (ENNReal.ofReal (J x)) _ ENNReal.ofReal_ne_top]
      gcongr
      exact hbM.trans hMV
    rw [s1]
    refine (setLIntegral_mono' hNm s2).trans ?_
    rw [lintegral_const_mul' _ _
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top), ← hgag]
    refine mul_le_mul' le_rfl ?_
    refine le_trans (setLIntegral_mono' hNm fun x _ => ?_)
      (hgV N hNm (hNM.trans hMV) fun u => ∫⁻ v, Φ u v)
    refine mul_le_mul' le_rfl ?_
    exact hgV V hV.measurableSet subset_rfl fun v => Φ (G x) v
  have hgagψ : gag s ψ ≤ a1 * gag s φ + a2 * l2 φ + a4 * l2 ψ := by
    unfold gag
    rw [← lintegral_add_compl _ (measurableSet_ball (x := (0:ℂ)) (ε := r))]
    refine add_le_add ?_ ?_
    · have h1 : ∫⁻ h in ball (0:ℂ) r, ker s h * ∫⁻ x, ENNReal.ofReal ((ψ (x+h) - ψ x)^2) ≤
          ∫⁻ h in ball (0:ℂ) r, (ENNReal.ofReal (2 * (B^2)^2) * (ker s h * ∫⁻ x in N, D2 x h) +
            (ENNReal.ofReal (2 * B2^2) * ∫⁻ x in N, E2 x) *
              ENNReal.ofReal (‖h‖ ^ (-(2*s)))) := by
        refine setLIntegral_mono' measurableSet_ball fun h hh => ?_
        refine (mul_le_mul' le_rfl (near h hh)).trans (le_of_eq ?_)
        rw [← sq_ker s hs h]
        ring
      refine h1.trans ?_
      have hm : Measurable fun h : ℂ => ENNReal.ofReal (‖h‖ ^ (-(2*s))) :=
        ENNReal.measurable_ofReal.comp (measurable_norm.pow_const _)
      have hfin : ENNReal.ofReal (2 * B2^2) * ∫⁻ x in N, E2 x ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by
          have hN2 : IsCompact N := hL.cthickening
          have : ContinuousOn (fun x => φ (g x) ^ 2) N :=
            ((hφ.comp_continuousOn (hg.continuousOn.mono (hNM.trans hMV))).pow 2)
          have h2 := (this.integrableOn_compact (μ := volume) hN2).lintegral_lt_top
          have e : ∫⁻ x in N, E2 x = ∫⁻ x in N, ENNReal.ofReal (φ (g x) ^ 2) :=
            setLIntegral_congr_fun hNm fun x hx => by
              rw [hE2]; dsimp only; rw [hGg x (hMV (hNM hx))]
          rw [e]
          exact h2.ne)
      rw [lintegral_add_right _ (hm.const_mul _),
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ hfin]
      refine add_le_add ?_ ?_
      · rw [ha1, mul_assoc]
        exact mul_le_mul' le_rfl T1
      · rw [ha2]
        calc ENNReal.ofReal (2 * B2^2) * (∫⁻ x in N, E2 x) * cn
            ≤ ENNReal.ofReal (2 * B2^2) * (ENNReal.ofReal δ⁻¹ * l2 φ) * cn := by gcongr
          _ = _ := by ring
    · have h1 : ∫⁻ h in (ball (0:ℂ) r)ᶜ, ker s h * ∫⁻ x, ENNReal.ofReal ((ψ (x+h) - ψ x)^2) ≤
          ∫⁻ h in (ball (0:ℂ) r)ᶜ, ker s h * (4 * l2 ψ) :=
        lintegral_mono fun h => mul_le_mul' le_rfl (far h)
      refine h1.trans (le_of_eq ?_)
      rw [lintegral_mul_const _ (measurable_ker s), ha4, hcf]
      ring
  calc l2 ψ + gag s ψ ≤ l2 ψ + (a1 * gag s φ + a2 * l2 φ + a4 * l2 ψ) := by gcongr
    _ ≤ a3 * l2 φ + (a1 * gag s φ + a2 * l2 φ + a4 * (a3 * l2 φ)) := by gcongr
    _ = (a3 + a4 * a3 + a2) * l2 φ + a1 * gag s φ := by ring
    _ ≤ (a3 + a4 * a3 + a2 + a1) * l2 φ + (a3 + a4 * a3 + a2 + a1) * gag s φ := by
        exact add_le_add (mul_le_mul' le_self_add le_rfl) (mul_le_mul' le_add_self le_rfl)
    _ = _ := by ring

/-- **The push of tests by a conformal map is bounded in `H^s`, `0 < s < 1`.** -/
theorem sobolevSq_push {s : ℝ} (hs : 0 < s) (hs1 : s < 1) {V : Set ℂ} (hV : IsOpen V) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g V) (hi : InjOn g V) (hd : ∀ z ∈ V, deriv g z ≠ 0) {L : Set ℂ}
    (hL : IsCompact L) (hLV : L ⊆ V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ φ ψ : ℂ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ContDiff ℝ ∞ ψ →
      tsupport ψ ⊆ L → (∀ y ∈ V, ψ y = ‖deriv g y‖^2 * φ (g y)) →
      IGBlueprint.sobolevSq s ψ ≤ C * IGBlueprint.sobolevSq s φ := by
  obtain ⟨C, hC, h⟩ := push_energy hs hs1 hV hg hi hd hL hLV
  set c := cst s with hc
  have c0 : c ≠ 0 := cst_ne_zero s
  have ct : c ≠ ⊤ := cst_ne_top hs hs1
  set K : ℝ≥0∞ := ENNReal.ofReal ((2*π)^2) * (ENNReal.ofReal ((2*π)^2) *
    ((1 + c⁻¹) * (C * ((1 + c) * 2)))) with hK
  have hKt : K ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.inv_ne_top.2 c0⟩)
        (ENNReal.mul_ne_top hC (ENNReal.mul_ne_top
          (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ct⟩) (by norm_num)))))
  refine ⟨K.toReal, ENNReal.toReal_nonneg, fun φ ψ hφ hφc hψ hψL hrel => ?_⟩
  have hψc : HasCompactSupport ψ :=
    IsCompact.of_isClosed_subset hL (isClosed_tsupport ψ) hψL
  -- the two forms
  have low : gag s φ = c * ∫⁻ ξ, ENNReal.ofReal (‖ξ‖ ^ (2*s)) * fsq φ ξ := gag_eq hs hφ hφc
  have lowψ : gag s ψ = c * ∫⁻ ξ, ENNReal.ofReal (‖ξ‖ ^ (2*s)) * fsq ψ ξ := gag_eq hs hψ hψc
  have E1 : l2 φ + gag s φ ≤ (1 + c) * hom s φ := by
    rw [low]
    unfold hom
    rw [add_mul, one_mul, mul_add]
    exact add_le_add le_self_add le_add_self
  have E2 : hom s ψ ≤ (1 + c⁻¹) * (l2 ψ + gag s ψ) := by
    unfold hom
    rw [add_mul, one_mul]
    refine add_le_add le_self_add ?_
    calc ∫⁻ ξ, ENNReal.ofReal (‖ξ‖ ^ (2*s)) * fsq ψ ξ = c⁻¹ * gag s ψ := by
          rw [lowψ, ← mul_assoc, ENNReal.inv_mul_cancel c0 ct, one_mul]
      _ ≤ c⁻¹ * (l2 ψ + gag s ψ) := by gcongr; exact le_add_self
  have main : sobL s ψ ≤ K * sobL s φ := by
    rw [sobL_eq s hψ hψc hs.le, sobL_eq s hφ hφc hs.le, hK]
    have h2 : hom s φ ≤ 2 * wfs s φ := hom_le_wfs hs hφ hφc
    have h3 : wfs s φ ≤ ENNReal.ofReal ((2*π)^2) * wfs s φ :=
      le_mul_of_one_le_left zero_le
        (ENNReal.one_le_ofReal.2 (by nlinarith [Real.pi_gt_three]))
    calc ENNReal.ofReal ((2*π)^2) * wfs s ψ
        ≤ ENNReal.ofReal ((2*π)^2) * (ENNReal.ofReal ((2*π)^2) * hom s ψ) :=
          mul_le_mul' le_rfl (wfs_le_hom hs hs1.le hψ hψc)
      _ ≤ ENNReal.ofReal ((2*π)^2) * (ENNReal.ofReal ((2*π)^2) *
            ((1 + c⁻¹) * (C * ((1 + c) * (2 * wfs s φ))))) := by
          refine mul_le_mul' le_rfl (mul_le_mul' le_rfl (E2.trans (mul_le_mul' le_rfl ?_)))
          exact (h φ ψ hφ.continuous hψ.continuous hψL hrel).trans
            (mul_le_mul' le_rfl (E1.trans (mul_le_mul' le_rfl h2)))
      _ = ENNReal.ofReal ((2*π)^2) * (ENNReal.ofReal ((2*π)^2) *
            ((1 + c⁻¹) * (C * ((1 + c) * 2)))) * wfs s φ := by ring
      _ ≤ _ := by
          refine (mul_le_mul' le_rfl h3).trans (le_of_eq ?_)
          rfl
  have hsob : ∀ χ : ℂ → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ →
      IGBlueprint.sobolevSq s χ = (sobL s χ).toReal := by
    intro χ hχ hχc
    unfold IGBlueprint.sobolevSq sobL
    refine integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun ξ => mul_nonneg (by positivity) (sq_nonneg _)) ?_
    have e : (fun ξ : ℂ => (1 + ‖ξ‖^2)^s *
        ‖∫ z : ℂ, (χ z : ℂ) * cis (-(ξ.re*z.re + ξ.im*z.im))‖^2) =
        fun ξ : ℂ => (1 + ‖ξ‖^2)^s * ‖𝓕 (cplx χ) ((2*π)⁻¹ • ξ)‖^2 := by
      funext ξ
      rw [inner_eq_fourier]
    rw [e]
    exact (((continuous_const.add (continuous_norm.pow 2)).rpow_const fun _ => Or.inr hs.le).mul
      (((continuous_fourier_cplx hχ hχc).comp (continuous_const_smul _)).norm.pow 2)
      ).aestronglyMeasurable
  have hfinφ : sobL s φ ≠ ⊤ := by
    rw [sobL_eq s hφ hφc hs.le]
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
    have hw : Integrable fun η : ℂ => (1 + ‖(2*π) • η‖^2)^s * ‖𝓕 (cplx φ) η‖^2 := by
      have hπ : (0 : ℝ) < 2 * π := by positivity
      refine ((integrable_weight hφ hφc hs.le).const_mul ((4 * π ^ 2) ^ s)).mono'
        (((continuous_const.add ((continuous_const_smul _).norm.pow 2)).rpow_const
          fun _ => Or.inr hs.le).mul
          ((continuous_fourier_cplx hφ hφc).norm.pow 2)).aestronglyMeasurable
        (Eventually.of_forall fun η => ?_)
      have h9 : (1 + ‖(2 * π) • η‖ ^ 2) ^ s ≤ (4 * π ^ 2) ^ s * (1 + ‖η‖ ^ 2) ^ s := by
        rw [← Real.mul_rpow (by positivity) (by positivity)]
        apply Real.rpow_le_rpow (by positivity) _ hs.le
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hπ]
        nlinarith [Real.pi_gt_three, sq_nonneg ‖η‖]
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right h9 (sq_nonneg _)
    have e : wfs s φ = ∫⁻ η : ℂ, ENNReal.ofReal ((1 + ‖(2*π) • η‖^2)^s * ‖𝓕 (cplx φ) η‖^2) := by
      refine lintegral_congr fun η => ?_
      unfold fsq
      rw [← ENNReal.ofReal_mul (by positivity)]
    rw [e]
    exact hw.lintegral_lt_top.ne
  rw [hsob ψ hψ hψc, hsob φ hφ hφc, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hKt hfinφ) main

end IGBlueprint.Lib.SobolevPush
