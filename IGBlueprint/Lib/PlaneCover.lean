import IGBlueprint.Bands
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.Analysis.Complex.ExponentialBounds

noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped Real Convolution

/-! The plane covering lemma: superlevel sets of continuous `H¹` functions of small
energy are covered by disks with exponentially small sums of powers of radii. -/

namespace IGBlueprint.Lib.PlaneCover

/-! ### Polar coordinates around a point -/

/-- The unit vector of angle `θ`. -/
def ee (θ : ℝ) : ℂ := Real.cos θ + Real.sin θ * Complex.I

/-- The point of polar coordinates `(r, θ)` around `x`. -/
def P (x : ℂ) (r θ : ℝ) : ℂ := x + r * ee θ

/-- The annulus `t < ‖z‖ ≤ s` around `0`. -/
def ann (t s : ℝ) : Set ℂ := {z | t < ‖z‖ ∧ ‖z‖ ≤ s}

/-- The circle mean of `u` around `x` at radius `r`. -/
def cmean (u : ℂ → ℝ) (x : ℂ) (r : ℝ) : ℝ := (2 * π)⁻¹ * ∫ θ in Ioo (-π) π, u (P x r θ)

/-- The squared gradient through the two partial derivatives. -/
def gsq (u : ℂ → ℝ) (q : ℂ) : ℝ := (fderiv ℝ u q 1) ^ 2 + (fderiv ℝ u q Complex.I) ^ 2

theorem norm_ee (θ : ℝ) : ‖ee θ‖ = 1 := by
  have h := Complex.norm_polarCoord_symm (1, θ)
  simp only [Complex.polarCoord_symm_apply, Complex.ofReal_one, one_mul, abs_one] at h
  simpa [ee] using h

theorem polar_eq (x : ℂ) (p : ℝ × ℝ) : x + Complex.polarCoord.symm p = P x p.1 p.2 := by
  simp [P, ee]

theorem norm_P_sub (x : ℂ) {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : ‖P x r θ - x‖ = r := by
  simp [P, norm_ee, abs_of_nonneg hr]

theorem continuous_ee : Continuous ee := by unfold ee; fun_prop

theorem continuous_P (x : ℂ) : Continuous (fun p : ℝ × ℝ => P x p.1 p.2) := by
  unfold P; have := continuous_ee; fun_prop

theorem measurableSet_ann (t s : ℝ) : MeasurableSet (ann t s) :=
  (measurableSet_lt measurable_const measurable_norm).inter
    (measurableSet_le measurable_norm measurable_const)

theorem ann_subset_closedBall (t s : ℝ) : ann t s ⊆ closedBall 0 s := fun z hz => by
  simpa using hz.2

/-- The rectangle of polar coordinates of the annulus. -/
def rect (t s : ℝ) : Set (ℝ × ℝ) := Ioc t s ×ˢ Ioo (-π) π

theorem measurableSet_rect (t s : ℝ) : MeasurableSet (rect t s) :=
  measurableSet_Ioc.prod measurableSet_Ioo

theorem rect_subset_K (t s : ℝ) : rect t s ⊆ Icc t s ×ˢ Icc (-π) π :=
  prod_mono Ioc_subset_Icc_self Ioo_subset_Icc_self

theorem integrableOn_rect {f : ℝ × ℝ → ℝ} {t s : ℝ}
    (hf : ContinuousOn f (Icc t s ×ˢ Icc (-π) π)) : IntegrableOn f (rect t s) :=
  (hf.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set (rect_subset_K t s)

/-- Change to polar coordinates on an annulus. -/
theorem polar_integral {F : ℂ → ℝ} (x : ℂ) {t s : ℝ} (ht : 0 < t) :
    ∫ p in rect t s, p.1 * F (P x p.1 p.2) = ∫ z in ann t s, F (x + z) := by
  have h := Complex.integral_comp_polarCoord_symm ((ann t s).indicator (fun z => F (x + z)))
  rw [integral_indicator (measurableSet_ann t s), polarCoord_target] at h
  rw [← h]
  have hsub : rect t s ⊆ Ioi 0 ×ˢ Ioo (-π) π :=
    prod_mono (fun r hr => lt_trans ht hr.1) subset_rfl
  have hmeas : MeasurableSet (Ioi (0 : ℝ) ×ˢ Ioo (-π) π) := measurableSet_Ioi.prod measurableSet_Ioo
  calc ∫ p in rect t s, p.1 * F (P x p.1 p.2)
      = ∫ p in Ioi 0 ×ˢ Ioo (-π) π ∩ rect t s, p.1 * F (P x p.1 p.2) := by
        rw [inter_eq_right.mpr hsub]
    _ = ∫ p in Ioi 0 ×ˢ Ioo (-π) π,
          (rect t s).indicator (fun p : ℝ × ℝ => p.1 * F (P x p.1 p.2)) p := by
        rw [setIntegral_indicator (measurableSet_rect t s)]
    _ = _ := by
        refine setIntegral_congr_fun hmeas (fun p hp => ?_)
        have hp1 : 0 < p.1 := hp.1
        have hn : ‖Complex.polarCoord.symm p‖ = p.1 := by
          rw [Complex.norm_polarCoord_symm, abs_of_pos hp1]
        by_cases hr : p ∈ rect t s
        · have ha : Complex.polarCoord.symm p ∈ ann t s := by
            rw [ann, mem_setOf_eq, hn]; exact hr.1
          rw [indicator_of_mem hr, indicator_of_mem ha, polar_eq, smul_eq_mul]
        · have ha : Complex.polarCoord.symm p ∉ ann t s := by
            rw [ann, mem_setOf_eq, hn]
            exact fun h => hr ⟨h, hp.2⟩
          rw [indicator_of_notMem hr, indicator_of_notMem ha, smul_zero]

/-! ### The circle-mean estimate for `C¹` functions -/

theorem hasDerivAt_radial {u : ℂ → ℝ} (hu : Differentiable ℝ u) (x : ℂ) (θ r : ℝ) :
    HasDerivAt (fun r => u (P x r θ)) (fderiv ℝ u (P x r θ) (ee θ)) r := by
  have h1 : HasDerivAt (fun r : ℝ => P x r θ) (ee θ) r := by
    have := (((hasDerivAt_id r).ofReal_comp).mul_const (ee θ)).const_add x
    simpa [P] using this
  exact (hu (P x r θ)).hasFDerivAt.comp_hasDerivAt r h1

theorem sq_fderiv_ee_le (L : ℂ →L[ℝ] ℝ) (θ : ℝ) :
    (L (ee θ)) ^ 2 ≤ (L 1) ^ 2 + (L Complex.I) ^ 2 := by
  have e : ee θ = Real.cos θ • (1 : ℂ) + Real.sin θ • Complex.I := by
    simp [ee, Complex.real_smul]
  rw [e, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  nlinarith [sq_nonneg (Real.cos θ * L Complex.I - Real.sin θ * L 1), Real.cos_sq_add_sin_sq θ]

/-- Optimizing a family of bounds `B ≤ l X + Y / l`. -/
theorem sq_le_of_forall {B X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (hB : 0 ≤ B)
    (h : ∀ l : ℝ, 0 < l → B ≤ l * X + Y / l) : B ^ 2 ≤ 4 * X * Y := by
  rcases eq_or_lt_of_le hX with hX0 | hXp
  · -- `X = 0`
    have : B ≤ 0 := by
      refine le_of_forall_pos_le_add fun η hη => ?_
      have := h ((Y + 1) / η) (by positivity)
      rw [← hX0, mul_zero, zero_add, div_div_eq_mul_div] at this
      have h2 : Y * η / (Y + 1) ≤ η := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      linarith
    nlinarith
  rcases eq_or_lt_of_le hY with hY0 | hYp
  · have : B ≤ 0 := by
      refine le_of_forall_pos_le_add fun η hη => ?_
      have := h (η / (X + 1)) (by positivity)
      rw [← hY0, zero_div, add_zero] at this
      have h2 : η / (X + 1) * X ≤ η := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith
      linarith
    nlinarith
  set l := Real.sqrt Y / Real.sqrt X with hl
  have hsX := Real.sqrt_pos.mpr hXp
  have hsY := Real.sqrt_pos.mpr hYp
  have hl0 : 0 < l := div_pos hsY hsX
  have h1 := h l hl0
  have hXX : X = Real.sqrt X * Real.sqrt X := (Real.mul_self_sqrt hX).symm
  have hYY : Y = Real.sqrt Y * Real.sqrt Y := (Real.mul_self_sqrt hY).symm
  have e1 : l * X = Real.sqrt X * Real.sqrt Y := by
    calc l * X = Real.sqrt Y / Real.sqrt X * (Real.sqrt X * Real.sqrt X) := by rw [hl, ← hXX]
      _ = Real.sqrt X * Real.sqrt Y := by field_simp
  have e2 : Y / l = Real.sqrt X * Real.sqrt Y := by
    calc Y / l = (Real.sqrt Y * Real.sqrt Y) / (Real.sqrt Y / Real.sqrt X) := by rw [hl, ← hYY]
      _ = Real.sqrt X * Real.sqrt Y := by field_simp
  rw [e1, e2] at h1
  have : B ^ 2 ≤ (2 * (Real.sqrt X * Real.sqrt Y)) ^ 2 := pow_le_pow_left₀ hB (by linarith) 2
  calc B ^ 2 ≤ (2 * (Real.sqrt X * Real.sqrt Y)) ^ 2 := this
    _ = 4 * X * Y := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hX, Real.sq_sqrt hY]; ring

theorem integral_rect_inv {t s : ℝ} (ht : 0 < t) (hts : t ≤ s) :
    ∫ p in rect t s, 1 / p.1 = 2 * π * Real.log (s / t) := by
  have hint : IntegrableOn (fun p : ℝ × ℝ => 1 / p.1) (rect t s) := by
    apply integrableOn_rect
    refine ContinuousOn.div continuousOn_const continuous_fst.continuousOn ?_
    intro p hp; exact (lt_of_lt_of_le ht hp.1.1).ne'
  rw [rect, Measure.volume_eq_prod, setIntegral_prod _ hint]
  simp only [setIntegral_const, smul_eq_mul]
  rw [integral_const_mul]
  have hv : (volume : Measure ℝ).real (Ioo (-π) π) = 2 * π := by
    rw [Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos])]; ring
  rw [hv, ← intervalIntegral.integral_of_le hts, integral_one_div_of_pos ht (by linarith)]


theorem continuous_gsq {u : ℂ → ℝ} (hu : ContDiff ℝ 1 u) : Continuous (gsq u) := by
  have h := hu.continuous_fderiv one_ne_zero
  unfold gsq
  have h1 : Continuous fun q => fderiv ℝ u q 1 := h.clm_apply continuous_const
  have h2 : Continuous fun q => fderiv ℝ u q Complex.I := h.clm_apply continuous_const
  fun_prop

theorem am_gm_bound {D G r l : ℝ} (hDG : D ^ 2 ≤ G) (hr : 0 < r) (hl : 0 < l) :
    |D| ≤ l / 2 * (r * G) + 1 / (2 * l) * (1 / r) := by
  have hk : 0 < l * r := mul_pos hl hr
  have h1 : 2 * |D| * (l * r) ≤ (l * r) ^ 2 * G + 1 := by
    have := sq_abs D
    nlinarith [sq_nonneg (l * r * |D| - 1), mul_le_mul_of_nonneg_left hDG (sq_nonneg (l * r))]
  have e : l / 2 * (r * G) + 1 / (2 * l) * (1 / r) = ((l * r) ^ 2 * G + 1) / (2 * (l * r)) := by
    field_simp
  rw [e, le_div_iff₀ (by positivity)]
  linarith

/-- The circle-mean estimate for `C¹` functions (radial Cauchy–Schwarz). -/
theorem smooth_est {u : ℂ → ℝ} (hu : ContDiff ℝ 1 u) (x : ℂ) {t s : ℝ} (ht : 0 < t)
    (hts : t ≤ s) :
    (cmean u x s - cmean u x t) ^ 2 ≤
      (2 * π)⁻¹ * Real.log (s / t) * ∫ z in ann t s, gsq u (x + z) := by
  set D : ℝ × ℝ → ℝ := fun p => fderiv ℝ u (P x p.1 p.2) (ee p.2) with hDdef
  have hfd := hu.continuous_fderiv one_ne_zero
  have hDc : Continuous D :=
    (hfd.comp (continuous_P x)).clm_apply (continuous_ee.comp continuous_snd)
  have hdiff : Differentiable ℝ u := hu.differentiable one_ne_zero
  have hftc : ∀ θ, u (P x s θ) - u (P x t θ) = ∫ r in Ioc t s, D (r, θ) := by
    intro θ
    rw [← intervalIntegral.integral_of_le hts]
    symm
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r _ => hasDerivAt_radial hdiff x θ r)
      ((hDc.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)
  have hPc : ∀ r, Continuous fun θ => u (P x r θ) := fun r =>
    hu.continuous.comp ((continuous_P x).comp (continuous_const.prodMk continuous_id))
  have hcirc : ∀ r, IntegrableOn (fun θ => u (P x r θ)) (Ioo (-π) π) := fun r =>
    ((hPc r).integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hDint : IntegrableOn D (rect t s) := integrableOn_rect hDc.continuousOn
  have hΔ : cmean u x s - cmean u x t = (2 * π)⁻¹ * ∫ p in rect t s, D p := by
    unfold cmean
    rw [← mul_sub, ← integral_sub (hcirc s) (hcirc t)]
    congr 1
    simp_rw [hftc]
    have hsw : IntegrableOn (fun z : ℝ × ℝ => D z.swap) (Ioo (-π) π ×ˢ Ioc t s)
        (volume.prod volume) := by
      have : ContinuousOn (fun z : ℝ × ℝ => D z.swap) (Icc (-π) π ×ˢ Icc t s) :=
        (hDc.comp continuous_swap).continuousOn
      exact (this.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (prod_mono Ioo_subset_Icc_self Ioc_subset_Icc_self)
    rw [rect, Measure.volume_eq_prod, ← setIntegral_prod_swap, setIntegral_prod _ hsw]
    rfl
  -- the bound for each parameter
  set G : ℝ × ℝ → ℝ := fun p => gsq u (P x p.1 p.2) with hGdef
  have hGc : Continuous G := (continuous_gsq hu).comp (continuous_P x)
  set A := ∫ z in ann t s, gsq u (x + z) with hA
  have hA' : ∫ p in rect t s, p.1 * G p = A := polar_integral (F := gsq u) x ht
  have hAnn : 0 ≤ A := setIntegral_nonneg (measurableSet_ann t s) (fun z _ => by
    unfold gsq; positivity)
  have hL : 0 ≤ Real.log (s / t) := Real.log_nonneg (by rw [le_div_iff₀ ht]; linarith)
  have hpos : ∀ p ∈ Icc t s ×ˢ Icc (-π) π, p.1 ≠ 0 := fun p hp =>
    (lt_of_lt_of_le ht hp.1.1).ne'
  have hrG : IntegrableOn (fun p : ℝ × ℝ => p.1 * G p) (rect t s) :=
    integrableOn_rect (continuous_fst.mul hGc).continuousOn
  have hinv : IntegrableOn (fun p : ℝ × ℝ => 1 / p.1) (rect t s) :=
    integrableOn_rect (ContinuousOn.div continuousOn_const continuous_fst.continuousOn hpos)
  have hbound : ∀ l : ℝ, 0 < l →
      |∫ p in rect t s, D p| ≤ l * A + (π * Real.log (s / t) / 2) / l := by
    intro l hl
    calc |∫ p in rect t s, D p| ≤ ∫ p in rect t s, |D p| := abs_integral_le_integral_abs
      _ ≤ ∫ p in rect t s, ((2 * l) / 2 * (p.1 * G p) + 1 / (2 * (2 * l)) * (1 / p.1)) := by
          refine setIntegral_mono_on hDint.abs ((hrG.const_mul _).add (hinv.const_mul _))
            (measurableSet_rect t s) (fun p hp => ?_)
          exact am_gm_bound (sq_fderiv_ee_le _ _) (lt_trans ht hp.1.1) (by linarith)
      _ = l * A + (π * Real.log (s / t) / 2) / l := by
          rw [integral_add (hrG.const_mul _) (hinv.const_mul _), integral_const_mul,
            integral_const_mul, hA', integral_rect_inv ht hts]
          field_simp
  have hsq := sq_le_of_forall hAnn (by positivity) (abs_nonneg _) hbound
  rw [hΔ, mul_pow, inv_pow]
  have hpi : 0 < π := Real.pi_pos
  rw [sq_abs] at hsq
  calc ((2 * π) ^ 2)⁻¹ * (∫ p in rect t s, D p) ^ 2
      ≤ ((2 * π) ^ 2)⁻¹ * (4 * A * (π * Real.log (s / t) / 2)) :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = (2 * π)⁻¹ * Real.log (s / t) * A := by field_simp; ring


/-! ### Mollification -/

open scoped Distributions in
/-- The test function `y ↦ ρ (p - y)`. -/
def tst {ρ : ℂ → ℝ} (hρ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ρ) (hc : HasCompactSupport ρ)
    (p : ℂ) : Test (⊤ : Window) :=
  ⟨fun y => ρ (p - y), hρ.comp (contDiff_const.sub contDiff_id),
    hc.comp_homeomorph (Homeomorph.subLeft p), by
      rw [TopologicalSpace.Opens.coe_top]; exact subset_univ _⟩

theorem tst_apply {ρ : ℂ → ℝ} (hρ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ρ)
    (hc : HasCompactSupport ρ) (p y : ℂ) : tst hρ hc p y = ρ (p - y) := rfl

theorem fderiv_tst {ρ : ℂ → ℝ} (hρ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ρ)
    (hc : HasCompactSupport ρ) (p y w : ℂ) :
    fderiv ℝ (⇑(tst hρ hc p)) y w = -(fderiv ℝ ρ (p - y) w) := by
  have hd : Differentiable ℝ ρ := hρ.differentiable (by simp)
  have h1 : HasFDerivAt (fun y : ℂ => p - y) (-ContinuousLinearMap.id ℝ ℂ) y :=
    (hasFDerivAt_id y).const_sub p
  have h2 := (hd (p - y)).hasFDerivAt.comp y h1
  have e : (⇑(tst hρ hc p)) = (ρ ∘ fun y : ℂ => p - y) := rfl
  rw [e, h2.fderiv]
  simp

/-- The weak partial derivative identity for the mollified function. -/
theorem weak_conv {v g : ℂ → ℝ} {w : ℂ} (hg : WeakPartial (⊤ : Window) v g w)
    {ρ : ℂ → ℝ} (hρ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ρ) (hc : HasCompactSupport ρ) (p : ℂ) :
    ∫ y, fderiv ℝ ρ (p - y) w * v y = ∫ y, g y * ρ (p - y) := by
  have h := hg.2 (tst hρ hc p)
  simp only [fderiv_tst, tst_apply, mul_neg, integral_neg, neg_inj] at h
  rw [← h]
  congr 1; ext y; ring

theorem fderiv_conv_apply {v : ℂ → ℝ} (hv : Continuous v)
    {ρ : ℂ → ℝ} (hρ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ρ) (hc : HasCompactSupport ρ)
    (p w : ℂ) :
    fderiv ℝ (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] v) p w =
      ∫ y, fderiv ℝ ρ (p - y) w * v y := by
  have hρ1 : ContDiff ℝ 1 ρ := hρ.of_le (by exact_mod_cast le_top)
  have hD := hc.hasFDerivAt_convolution_left (μ := (volume : Measure ℂ))
    (ContinuousLinearMap.lsmul ℝ ℝ) hρ1 (hv.locallyIntegrable (μ := volume)) p
  rw [hD.fderiv, convolution_def]
  have hfc : Continuous (fderiv ℝ ρ) := hρ1.continuous_fderiv one_ne_zero
  have hint : Integrable (fun t => ((ContinuousLinearMap.lsmul ℝ ℝ).precompL ℂ)
      (fderiv ℝ ρ t) (v (p - t))) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact (((ContinuousLinearMap.lsmul ℝ ℝ).precompL ℂ).continuous₂.comp
        (hfc.prodMk (hv.comp (continuous_const.sub continuous_id))))
    · refine hc.fderiv (𝕜 := ℝ) |>.mono ?_
      intro t ht
      by_contra h0
      apply ht
      simp only [Function.mem_support, not_not] at h0
      simp [h0]
  rw [ContinuousLinearMap.integral_apply hint]
  simp only [ContinuousLinearMap.precompL_apply, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  have := integral_sub_left_eq_self (fun y => fderiv ℝ ρ (p - y) w * v y) (volume : Measure ℂ) p
  simp only [sub_sub_cancel] at this
  exact this

/-- Weighted Cauchy–Schwarz for a probability weight. -/
theorem sq_integral_le {g w : ℂ → ℝ} (hw0 : ∀ y, 0 ≤ w y) (hwi : Integrable w)
    (hw1 : ∫ y, w y = 1) (hgw : Integrable (fun y => g y ^ 2 * w y)) :
    (∫ y, g y * w y) ^ 2 ≤ ∫ y, g y ^ 2 * w y := by
  have hnn : 0 ≤ ∫ y, g y ^ 2 * w y := integral_nonneg fun y => mul_nonneg (sq_nonneg _) (hw0 y)
  by_cases hi : Integrable (fun y => g y * w y)
  · set c := ∫ y, g y * w y
    have h0 : 0 ≤ ∫ y, (g y - c) ^ 2 * w y :=
      integral_nonneg fun y => mul_nonneg (sq_nonneg _) (hw0 y)
    have e : (fun y => (g y - c) ^ 2 * w y) =
        fun y => (g y ^ 2 * w y - (2 * c) * (g y * w y)) + c ^ 2 * w y := by
      ext y; ring
    have i1 : Integrable (fun y => g y ^ 2 * w y - (2 * c) * (g y * w y)) :=
      hgw.sub (hi.const_mul _)
    have i2 : Integrable (fun y => c ^ 2 * w y) := hwi.const_mul _
    have i3 : Integrable (fun y => (2 * c) * (g y * w y)) := hi.const_mul _
    rw [e, integral_add i1 i2, integral_sub hgw i3, integral_const_mul, integral_const_mul,
      hw1] at h0
    nlinarith
  · rw [integral_undef hi]; simpa using hnn


theorem integrable_of_weak {v g : ℂ → ℝ} {w : ℂ} (hg : WeakPartial (⊤ : Window) v g w) :
    Integrable (fun z => g z ^ 2) := by
  have := hg.1
  rwa [points, TopologicalSpace.Opens.coe_top, integrableOn_univ] at this

/-- The mollified gradient is bounded by the mollified energy density. -/
theorem gsq_conv_le {v g h : ℂ → ℝ} (hv : Continuous v) (hg : WeakPartial (⊤ : Window) v g 1)
    (hh : WeakPartial (⊤ : Window) v h Complex.I) (φ : ContDiffBump (0 : ℂ)) (q : ℂ) :
    gsq (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] v) q ≤
      ∫ y, (g y ^ 2 + h y ^ 2) * φ.normed volume (q - y) := by
  set ρ := φ.normed volume with hρdef
  have hρ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ρ := φ.contDiff_normed
  have hc : HasCompactSupport ρ := φ.hasCompactSupport_normed
  have hρc : Continuous ρ := hρ.continuous
  have hw0 : ∀ y, 0 ≤ ρ (q - y) := fun y => φ.nonneg_normed _
  have hwi : Integrable (fun y => ρ (q - y)) := φ.integrable_normed.comp_sub_left q
  have hw1 : ∫ y, ρ (q - y) = 1 := by
    rw [integral_sub_left_eq_self (fun y => ρ y) volume q]; exact φ.integral_normed
  obtain ⟨C, hC⟩ := hρc.bounded_above_of_compact_support hc
  have hwm : AEStronglyMeasurable (fun y => ρ (q - y)) volume :=
    (hρc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  have hbd : ∀ᵐ y ∂(volume : Measure ℂ), ‖ρ (q - y)‖ ≤ C := Eventually.of_forall fun y => hC _
  have hg2 : Integrable (fun y => g y ^ 2 * ρ (q - y)) := (integrable_of_weak hg).mul_bdd hwm hbd
  have hh2 : Integrable (fun y => h y ^ 2 * ρ (q - y)) := (integrable_of_weak hh).mul_bdd hwm hbd
  have e1 : fderiv ℝ (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] v) q 1 =
      ∫ y, g y * ρ (q - y) := by
    rw [fderiv_conv_apply hv hρ hc, weak_conv hg hρ hc]
  have e2 : fderiv ℝ (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] v) q Complex.I =
      ∫ y, h y * ρ (q - y) := by
    rw [fderiv_conv_apply hv hρ hc, weak_conv hh hρ hc]
  unfold gsq
  rw [e1, e2]
  have := sq_integral_le hw0 hwi hw1 hg2
  have := sq_integral_le hw0 hwi hw1 hh2
  have e3 : ∫ y, (g y ^ 2 + h y ^ 2) * ρ (q - y) =
      (∫ y, g y ^ 2 * ρ (q - y)) + ∫ y, h y ^ 2 * ρ (q - y) := by
    have e : (fun y => (g y ^ 2 + h y ^ 2) * ρ (q - y)) =
        fun y => g y ^ 2 * ρ (q - y) + h y ^ 2 * ρ (q - y) := by ext y; ring
    rw [e]; exact integral_add hg2 hh2
  rw [e3]
  linarith

/-- The mollified energy on an annulus is bounded by the energy on a larger ball. -/
theorem moll_bound {v g h : ℂ → ℝ} (hv : Continuous v) (hg : WeakPartial (⊤ : Window) v g 1)
    (hh : WeakPartial (⊤ : Window) v h Complex.I) (φ : ContDiffBump (0 : ℂ)) (x : ℂ)
    {t s : ℝ} (hs : φ.rOut ≤ s) :
    ∫ z in ann t s, gsq (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] v) (x + z) ≤
      ∫ z in ball x (2 * s), (g z ^ 2 + h z ^ 2) := by
  set ρ := φ.normed volume with hρdef
  set u := ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] v with hudef
  set G : ℂ → ℝ := fun y => g y ^ 2 + h y ^ 2 with hGdef
  have hG : Integrable G := (integrable_of_weak hg).add (integrable_of_weak hh)
  set GB := (ball x (2 * s)).indicator G with hGB
  have hGBi : Integrable GB := hG.indicator measurableSet_ball
  set Φ := GB ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ρ with hΦdef
  have hΦ : ∀ q, Φ q = ∫ y, GB y * ρ (q - y) := fun q => by
    rw [hΦdef, convolution_lsmul]; rfl
  have hΦi : Integrable Φ := hGBi.integrable_convolution _ φ.integrable_normed
  have hΦ0 : ∀ q, 0 ≤ Φ q := fun q => by
    rw [hΦ]
    refine integral_nonneg fun y => mul_nonneg ?_ (φ.nonneg_normed _)
    simp only [hGB, indicator]
    split_ifs
    · exact add_nonneg (sq_nonneg _) (sq_nonneg _)
    · exact le_rfl
  have hΦint : ∫ q, Φ q = ∫ z in ball x (2 * s), G z := by
    rw [hΦdef, integral_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hGBi φ.integrable_normed,
      φ.integral_normed,
      ContinuousLinearMap.lsmul_apply, smul_eq_mul, mul_one, integral_indicator measurableSet_ball]
  have hpt : ∀ z ∈ ann t s, gsq u (x + z) ≤ Φ (x + z) := by
    intro z hz
    refine (gsq_conv_le hv hg hh φ (x + z)).trans (le_of_eq ?_)
    rw [hΦ]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [hGB, indicator]
    split_ifs with hy
    · rfl
    · have : ρ (x + z - y) = 0 := by
        rw [← Function.notMem_support, hρdef, φ.support_normed_eq, mem_ball_zero_iff]
        rw [mem_ball, not_lt] at hy
        have hz' : ‖z‖ ≤ s := hz.2
        have : dist y x ≤ ‖x + z - y‖ + ‖z‖ := by
          rw [dist_eq_norm]
          calc ‖y - x‖ = ‖-(x + z - y) + z‖ := by congr 1; ring
            _ ≤ ‖-(x + z - y)‖ + ‖z‖ := norm_add_le _ _
            _ = ‖x + z - y‖ + ‖z‖ := by rw [norm_neg]
        linarith
      rw [zero_mul]; exact mul_eq_zero_of_right _ this
  have hu1 : ContDiff ℝ 1 u :=
    φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed
      (hv.locallyIntegrable (μ := volume))
  have hgi : IntegrableOn (fun z => gsq u (x + z)) (ann t s) := by
    have hc : Continuous fun z => gsq u (x + z) :=
      (continuous_gsq hu1).comp (continuous_const.add continuous_id)
    exact (hc.continuousOn.integrableOn_compact (isCompact_closedBall 0 s)).mono_set
      (ann_subset_closedBall t s)
  have hΦx : Integrable (fun z => Φ (x + z)) := hΦi.comp_add_left x
  calc ∫ z in ann t s, gsq u (x + z) ≤ ∫ z in ann t s, Φ (x + z) :=
        setIntegral_mono_on hgi hΦx.integrableOn (measurableSet_ann t s) hpt
    _ ≤ ∫ z, Φ (x + z) := setIntegral_le_integral hΦx (Eventually.of_forall fun z => hΦ0 _)
    _ = ∫ q, Φ q := integral_add_left_eq_self (fun q => Φ q) x
    _ = _ := hΦint


theorem cmean_sub_le {u v : ℂ → ℝ} (hu : Continuous u) (hv : Continuous v) (x : ℂ) (r η : ℝ)
    (h : ∀ θ, |u (P x r θ) - v (P x r θ)| ≤ η) : |cmean u x r - cmean v x r| ≤ η := by
  have hP : Continuous fun θ => P x r θ := (continuous_P x).comp (continuous_const.prodMk continuous_id)
  have hiu : IntegrableOn (fun θ => u (P x r θ)) (Ioo (-π) π) :=
    ((hu.comp hP).integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hiv : IntegrableOn (fun θ => v (P x r θ)) (Ioo (-π) π) :=
    ((hv.comp hP).integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hpi : 0 < π := Real.pi_pos
  unfold cmean
  rw [← mul_sub, ← integral_sub hiu hiv, abs_mul, abs_of_pos (by positivity)]
  have h1 : |∫ θ in Ioo (-π) π, (u (P x r θ) - v (P x r θ))| ≤ ∫ θ in Ioo (-π) π, η := by
    refine (abs_integral_le_integral_abs).trans ?_
    exact setIntegral_mono_on (hiu.sub hiv).abs (integrableOn_const (by simp))
      measurableSet_Ioo (fun θ _ => h θ)
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le (by linarith)] at h1
  calc (2 * π)⁻¹ * |∫ θ in Ioo (-π) π, (u (P x r θ) - v (P x r θ))|
      ≤ (2 * π)⁻¹ * ((π - -π) * η) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = η := by field_simp; ring

/-- The circle-mean estimate for continuous functions with weak gradient. -/
theorem weak_est {v g h : ℂ → ℝ} (hv : Continuous v) (hg : WeakPartial (⊤ : Window) v g 1)
    (hh : WeakPartial (⊤ : Window) v h Complex.I) (x : ℂ) {t s : ℝ} (ht : 0 < t)
    (hts : t ≤ s) :
    (cmean v x s - cmean v x t) ^ 2 ≤
      (2 * π)⁻¹ * Real.log (s / t) * ∫ z in ball x (2 * s), (g z ^ 2 + h z ^ 2) := by
  set K := (2 * π)⁻¹ * Real.log (s / t) * ∫ z in ball x (2 * s), (g z ^ 2 + h z ^ 2)
  have hL : 0 ≤ Real.log (s / t) := Real.log_nonneg (by rw [le_div_iff₀ ht]; linarith)
  have hK : 0 ≤ K := by
    have : 0 ≤ ∫ z in ball x (2 * s), (g z ^ 2 + h z ^ 2) :=
      setIntegral_nonneg measurableSet_ball fun z _ => by positivity
    have := Real.pi_pos
    positivity
  have hs : 0 < s := lt_of_lt_of_le ht hts
  suffices hmain : |cmean v x s - cmean v x t| ≤ Real.sqrt K by
    have := pow_le_pow_left₀ (abs_nonneg _) hmain 2
    rwa [sq_abs, Real.sq_sqrt hK] at this
  refine le_of_forall_pos_le_add fun η hη => ?_
  -- uniform continuity on a compact ball
  have huc := (isCompact_closedBall x (2 * s)).uniformContinuousOn_of_continuous hv.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hδv⟩ := huc (η / 2) (by positivity)
  set r0 := min δ s with hr0
  have hr0p : 0 < r0 := lt_min hδ hs
  let φ : ContDiffBump (0 : ℂ) := ⟨r0 / 2, r0, by positivity, by linarith⟩
  set u := φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] v with hudef
  have hu1 : ContDiff ℝ 1 u :=
    φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed
      (hv.locallyIntegrable (μ := volume))
  have happ : ∀ q ∈ closedBall x s, |u q - v q| ≤ η / 2 := by
    intro q hq
    have := φ.dist_normed_convolution_le (μ := volume) (x₀ := q) (ε := η / 2)
      hv.aestronglyMeasurable (fun y hy => by
        have hy' : dist y q < r0 := hy
        have hq2 : q ∈ closedBall x (2 * s) := by
          rw [mem_closedBall] at hq ⊢; linarith
        have hy2 : y ∈ closedBall x (2 * s) := by
          rw [mem_closedBall] at hq ⊢
          have := dist_triangle y q x
          have : r0 ≤ s := min_le_right _ _
          linarith
        exact (hδv y hy2 q hq2 (lt_of_lt_of_le hy' (min_le_left _ _))).le)
    rwa [Real.dist_eq] at this
  have hcm : ∀ r, 0 ≤ r → r ≤ s → |cmean u x r - cmean v x r| ≤ η / 2 := by
    intro r hr0 hrs
    refine cmean_sub_le hu1.continuous hv x r _ (fun θ => happ _ ?_)
    rw [mem_closedBall, dist_eq_norm, norm_P_sub x hr0]; exact hrs
  have hsm := smooth_est hu1 x ht hts
  have hmb := moll_bound hv hg hh φ x (t := t) (show φ.rOut ≤ s from min_le_right _ _)
  have hKu : (cmean u x s - cmean u x t) ^ 2 ≤ K := by
    refine hsm.trans ?_
    have := Real.pi_pos
    exact mul_le_mul_of_nonneg_left hmb (by positivity)
  have hu : |cmean u x s - cmean u x t| ≤ Real.sqrt K := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hKu
  have h1 := hcm s hs.le le_rfl
  have h2 := hcm t ht.le hts
  rw [abs_sub_comm] at h1
  calc |cmean v x s - cmean v x t|
      ≤ |cmean u x s - cmean u x t| + |cmean v x s - cmean u x s| +
          |cmean u x t - cmean v x t| := by
        have e : cmean v x s - cmean v x t = (cmean u x s - cmean u x t) +
            (cmean v x s - cmean u x s) + (cmean u x t - cmean v x t) := by ring
        rw [e]; exact abs_add_three _ _ _
    _ ≤ Real.sqrt K + η := by linarith


/-! ### Circle means of continuous functions -/

theorem volume_real_Ioo_pi : (volume : Measure ℝ).real (Ioo (-π) π) = 2 * π := by
  rw [Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos])]; ring

theorem cmean_const (c : ℝ) (x : ℂ) (r : ℝ) : cmean (fun _ => c) x r = c := by
  unfold cmean
  rw [setIntegral_const, smul_eq_mul, volume_real_Ioo_pi]
  have := Real.pi_pos
  field_simp

theorem cmean_near {v : ℂ → ℝ} (hv : Continuous v) (x : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r0 > 0, ∀ r, 0 ≤ r → r ≤ r0 → |cmean v x r - v x| ≤ ε := by
  obtain ⟨δ, hδ, hδv⟩ := Metric.continuous_iff.mp hv x ε hε
  refine ⟨δ / 2, by positivity, fun r hr0 hr => ?_⟩
  have := cmean_sub_le hv continuous_const x r ε (fun θ => by
    have hd : dist (P x r θ) x < δ := by
      rw [dist_eq_norm, norm_P_sub x hr0]; linarith
    have := hδv _ hd
    rw [Real.dist_eq] at this; exact this.le)
  rwa [cmean_const] at this

theorem continuous_circle (v : ℂ → ℝ) (hv : Continuous v) (x : ℂ) :
    Continuous (Function.uncurry fun r θ => v (P x r θ)) :=
  hv.comp (continuous_P x)

theorem continuous_cmean {v : ℂ → ℝ} (hv : Continuous v) (x : ℂ) : Continuous (cmean v x) := by
  have h : cmean v x = fun r => (2 * π)⁻¹ * ∫ θ in Icc (-π) π, v (P x r θ) := by
    ext r; unfold cmean; rw [integral_Icc_eq_integral_Ioo]
  rw [h]
  exact continuous_const.mul
    (continuous_parametric_integral_of_continuous (continuous_circle v hv x) isCompact_Icc)

/-- Jensen's inequality on a circle. -/
theorem cmean_sq_le {v : ℂ → ℝ} (hv : Continuous v) (x : ℂ) (r : ℝ) :
    (cmean v x r) ^ 2 ≤ (2 * π)⁻¹ * ∫ θ in Ioo (-π) π, v (P x r θ) ^ 2 := by
  have hpi := Real.pi_pos
  have hc : Continuous fun θ => v (P x r θ) :=
    hv.comp ((continuous_P x).comp (continuous_const.prodMk continuous_id))
  have i1 : IntegrableOn (fun θ => v (P x r θ)) (Ioo (-π) π) :=
    hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have i2 : IntegrableOn (fun θ => v (P x r θ) ^ 2) (Ioo (-π) π) :=
    (hc.pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  set c := cmean v x r with hcdef
  have hI1 : ∫ θ in Ioo (-π) π, v (P x r θ) = 2 * π * c := by
    rw [hcdef, cmean]; field_simp
  have h0 : 0 ≤ ∫ θ in Ioo (-π) π, (v (P x r θ) - c) ^ 2 :=
    setIntegral_nonneg measurableSet_Ioo fun θ _ => sq_nonneg _
  have e : (fun θ => (v (P x r θ) - c) ^ 2) =
      fun θ => (v (P x r θ) ^ 2 - (2 * c) * v (P x r θ)) + c ^ 2 := by ext θ; ring
  have i3 : IntegrableOn (fun θ => v (P x r θ) ^ 2 - (2 * c) * v (P x r θ)) (Ioo (-π) π) :=
    i2.sub (i1.const_mul _)
  rw [e, integral_add i3 (integrableOn_const (by simp)), integral_sub i2 (i1.const_mul _),
    integral_const_mul, hI1, setIntegral_const, smul_eq_mul, volume_real_Ioo_pi] at h0
  rw [le_inv_mul_iff₀ (by positivity)]
  nlinarith

theorem setIntegral_ball_translate (F : ℂ → ℝ) (x : ℂ) (r : ℝ) :
    ∫ z in ball (0 : ℂ) r, F (x + z) = ∫ z in ball x r, F z := by
  rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball]
  rw [← integral_add_left_eq_self (fun z => (ball x r).indicator F z) x]
  congr 1; ext z
  simp only [indicator, mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero]

/-- Some circle of radius in `[1, 2]` has a small mean. -/
theorem exists_small_circle {v : ℂ → ℝ} (hv : Continuous v)
    (hv2 : Integrable (fun z => v z ^ 2)) (x : ℂ) :
    ∃ s ∈ Icc (1 : ℝ) 2, (cmean v x s) ^ 2 ≤ ∫ z in ball x 4, v z ^ 2 := by
  have hpi := Real.pi_pos
  have hfc : Continuous fun s => (cmean v x s) ^ 2 := (continuous_cmean hv x).pow 2
  obtain ⟨s0, hs0, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (by norm_num : (1:ℝ) ≤ 2))
    hfc.continuousOn
  refine ⟨s0, hs0, ?_⟩
  set q : ℝ → ℝ := fun s => (2 * π)⁻¹ * ∫ θ in Ioo (-π) π, v (P x s θ) ^ 2 with hqdef
  have hqc : Continuous q := by
    have h : q = fun s => (2 * π)⁻¹ * ∫ θ in Icc (-π) π, v (P x s θ) ^ 2 := by
      ext s; simp only [hqdef]; rw [integral_Icc_eq_integral_Ioo]
    rw [h]
    exact continuous_const.mul (continuous_parametric_integral_of_continuous
      ((continuous_circle v hv x).pow 2) isCompact_Icc)
  have hq0 : ∀ s, 0 ≤ q s := fun s =>
    mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioo fun θ _ => sq_nonneg _)
  -- integrate over `(1, 2]`
  have hvol : (volume : Measure ℝ).real (Ioc 1 2) = 1 := by
    rw [Real.volume_real_Ioc_of_le (by norm_num)]; norm_num
  have step1 : (cmean v x s0) ^ 2 ≤ ∫ s in Ioc (1 : ℝ) 2, s * q s := by
    have h1 : (cmean v x s0) ^ 2 = ∫ s in Ioc (1 : ℝ) 2, (cmean v x s0) ^ 2 := by
      rw [setIntegral_const, smul_eq_mul, hvol, one_mul]
    rw [h1]
    refine setIntegral_mono_on (integrableOn_const (by simp))
      ((continuous_id.mul hqc).integrableOn_Icc.mono_set Ioc_subset_Icc_self) measurableSet_Ioc
      (fun s hs => ?_)
    have hsI : s ∈ Icc (1 : ℝ) 2 := Ioc_subset_Icc_self hs
    calc (cmean v x s0) ^ 2 ≤ (cmean v x s) ^ 2 := hmin hsI
      _ ≤ q s := cmean_sq_le hv x s
      _ ≤ s * q s := le_mul_of_one_le_left (hq0 s) hsI.1
  have hrect : ∫ s in Ioc (1 : ℝ) 2, s * q s =
      (2 * π)⁻¹ * ∫ p in rect 1 2, p.1 * v (P x p.1 p.2) ^ 2 := by
    have hint : IntegrableOn (fun p : ℝ × ℝ => p.1 * v (P x p.1 p.2) ^ 2) (rect 1 2) :=
      integrableOn_rect (continuous_fst.mul ((hv.comp (continuous_P x)).pow 2)).continuousOn
    rw [rect, Measure.volume_eq_prod, setIntegral_prod _ hint, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc (fun s _ => ?_)
    simp only [hqdef]
    rw [integral_const_mul]; ring
  have hann := polar_integral (F := fun z => v z ^ 2) x (t := 1) (s := 2) one_pos
  have hsub : ∫ z in ann 1 2, v (x + z) ^ 2 ≤ ∫ z in ball (0 : ℂ) 4, v (x + z) ^ 2 := by
    refine setIntegral_mono_set ((hv2.comp_add_left x).integrableOn)
      (Eventually.of_forall fun z => sq_nonneg _) (Eventually.of_forall fun z hz => ?_)
    have : ‖z‖ ≤ 2 := hz.2
    show z ∈ ball (0:ℂ) 4
    rw [mem_ball_zero_iff]; linarith
  have hnn : 0 ≤ ∫ z in ann 1 2, v (x + z) ^ 2 :=
    setIntegral_nonneg (measurableSet_ann 1 2) fun z _ => sq_nonneg _
  rw [← setIntegral_ball_translate (fun z => v z ^ 2)]
  calc (cmean v x s0) ^ 2 ≤ ∫ s in Ioc (1 : ℝ) 2, s * q s := step1
    _ = (2 * π)⁻¹ * ∫ z in ann 1 2, v (x + z) ^ 2 := by rw [hrect, hann]
    _ ≤ ∫ z in ann 1 2, v (x + z) ^ 2 := by
        have : (2 * π)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [Real.pi_gt_three])
        nlinarith
    _ ≤ _ := hsub


/-! ### Selection of radii -/

/-- The hypotheses on the function. -/
structure Data (v g h : ℂ → ℝ) : Prop where
  cont : Continuous v
  sq : Integrable (fun z => v z ^ 2)
  wg : WeakPartial (⊤ : Window) v g 1
  wh : WeakPartial (⊤ : Window) v h Complex.I

/-- The energy density. -/
def W (v g h : ℂ → ℝ) (z : ℂ) : ℝ := v z ^ 2 + g z ^ 2 + h z ^ 2

section Data
variable {v g h : ℂ → ℝ} (D : Data v g h)
include D

theorem W_integrable : Integrable (W v g h) :=
  (D.sq.add (integrable_of_weak D.wg)).add (integrable_of_weak D.wh)

omit D in
theorem W_nonneg (z : ℂ) : 0 ≤ W v g h z := by unfold W; positivity

theorem E_le_M (A : Set ℂ) : ∫ z in A, W v g h z ≤ ∫ z, W v g h z :=
  setIntegral_le_integral (W_integrable D) (Eventually.of_forall W_nonneg)

theorem E_mono {r r' : ℝ} (x : ℂ) (hr : r ≤ r') :
    ∫ z in ball x r, W v g h z ≤ ∫ z in ball x r', W v g h z :=
  setIntegral_mono_set (W_integrable D).integrableOn (Eventually.of_forall fun z => W_nonneg z)
    (Eventually.of_forall (ball_subset_ball hr))

/-- Increments of circle means. -/
theorem incr (x : ℂ) {t s : ℝ} (ht : 0 < t) (hts : t ≤ s) :
    (cmean v x s - cmean v x t) ^ 2 ≤ Real.log (s / t) * ∫ z in ball x (2 * s), W v g h z := by
  have h1 := weak_est D.cont D.wg D.wh x ht hts
  have hL : 0 ≤ Real.log (s / t) := Real.log_nonneg (by rw [le_div_iff₀ ht]; linarith)
  have hG : ∫ z in ball x (2 * s), (g z ^ 2 + h z ^ 2) ≤ ∫ z in ball x (2 * s), W v g h z :=
    setIntegral_mono_on ((integrable_of_weak D.wg).add (integrable_of_weak D.wh)).integrableOn
      (W_integrable D).integrableOn measurableSet_ball (fun z _ => by
        unfold W; nlinarith [sq_nonneg (v z)])
  have hG0 : 0 ≤ ∫ z in ball x (2 * s), (g z ^ 2 + h z ^ 2) :=
    setIntegral_nonneg measurableSet_ball fun z _ => by positivity
  have hpi : (2 * π)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [Real.pi_gt_three])
  have hpi0 : 0 ≤ (2 * π)⁻¹ := by have := Real.pi_pos; positivity
  calc _ ≤ _ := h1
    _ ≤ 1 * Real.log (s / t) * ∫ z in ball x (2 * s), (g z ^ 2 + h z ^ 2) := by
        gcongr
    _ ≤ _ := by rw [one_mul]; exact mul_le_mul_of_nonneg_left hG hL

theorem small_circle (x : ℂ) :
    ∃ s ∈ Icc (1 : ℝ) 2, (cmean v x s) ^ 2 ≤ ∫ z in ball x 4, W v g h z := by
  obtain ⟨s, hs, hsm⟩ := exists_small_circle D.cont D.sq x
  refine ⟨s, hs, hsm.trans ?_⟩
  exact setIntegral_mono_on D.sq.integrableOn (W_integrable D).integrableOn measurableSet_ball
    (fun z _ => by unfold W; nlinarith [sq_nonneg (g z), sq_nonneg (h z)])

end Data

/-- A dyadic chain of increments with total size `1/4` has a large step. -/
theorem dyadic_pick {n e : ℕ → ℝ} {J : ℕ} {q L : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hL : 0 < L)
    (hinc : ∀ j < J, (n (j + 1) - n j) ^ 2 ≤ L * e j) (hgap : 1 / 4 ≤ n J - n 0) :
    ∃ j < J, ((1 - q) / 8) ^ 2 / L * (q ^ 2) ^ j ≤ e j := by
  by_contra hcon
  push_neg at hcon
  set c0 := (1 - q) / 8 with hc0
  have hc0p : 0 < c0 := by rw [hc0]; linarith
  have hstep : ∀ j ∈ Finset.range J, n (j + 1) - n j ≤ c0 * q ^ j := by
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have h1 := hinc j hj'
    have h2 := hcon j hj'
    have h3 : (n (j + 1) - n j) ^ 2 < (c0 * q ^ j) ^ 2 := by
      calc (n (j + 1) - n j) ^ 2 ≤ L * e j := h1
        _ < L * (c0 ^ 2 / L * (q ^ 2) ^ j) := mul_lt_mul_of_pos_left h2 hL
        _ = (c0 * q ^ j) ^ 2 := by field_simp; ring
    have h4 : 0 ≤ c0 * q ^ j := by positivity
    exact (abs_lt_of_sq_lt_sq h3 h4).le.trans' (le_abs_self _)
  have hsum : n J - n 0 ≤ ∑ j ∈ Finset.range J, c0 * q ^ j := by
    rw [← Finset.sum_range_sub (fun j => n j)]
    exact Finset.sum_le_sum hstep
  have hne : (1 : ℝ) - q ≠ 0 := by linarith
  have hgeom : ∑ j ∈ Finset.range J, c0 * q ^ j ≤ c0 / (1 - q) := by
    rw [← Finset.mul_sum, geom_sum_eq (by linarith) J]
    have hq : 0 ≤ q ^ J := pow_nonneg hq0 J
    have e : (q ^ J - 1) / (q - 1) = (1 - q ^ J) / (1 - q) := by
      rw [div_eq_div_iff (by linarith) hne]; ring
    rw [e, div_eq_mul_one_div c0]
    apply mul_le_mul_of_nonneg_left _ hc0p.le
    exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  have : c0 / (1 - q) = 1 / 8 := by rw [hc0, div_right_comm, div_self hne]
  linarith


theorem two_pow_rpow (j : ℕ) (a : ℝ) : ((2 : ℝ) ^ j) ^ a = ((2 : ℝ) ^ a) ^ j := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num),
    Real.rpow_natCast]

/-- Each point of the superlevel set has a radius whose power is controlled by the energy of
its disk, with the exponential factor. -/
theorem radius (a : ℝ) (ha : 0 < a) :
    ∃ K > 0, ∀ v g h : ℂ → ℝ, Data v g h → 0 < ∫ z, W v g h z → ∀ x, 1 ≤ v x →
      ∃ ρ, 0 < ρ ∧ ρ ≤ 4 ∧ ρ ^ a ≤
        K * Real.exp (-(a / 100) / ∫ z, W v g h z) * ∫ z in ball x ρ, W v g h z := by
  set q : ℝ := (2 : ℝ) ^ (-a / 2) with hqdef
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hq2 : q ^ 2 = (2 : ℝ) ^ (-a) := by
    rw [hqdef, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; push_cast; ring
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set Ka := ((1 - q) / 8) ^ 2 / Real.log 2 with hKa
  have hKa0 : 0 < Ka := by
    rw [hKa]; apply div_pos _ hlog2; have : 0 < 1 - q := by linarith
    positivity
  set K := max (100 * 4 ^ a * Real.exp a) (2 ^ a / Ka) with hK
  refine ⟨K, lt_of_lt_of_le (by positivity) (le_max_left _ _), ?_⟩
  intro v g h D hM x hx
  set M := ∫ z, W v g h z with hMdef
  set E : ℝ → ℝ := fun r => ∫ z in ball x r, W v g h z with hEdef
  have hE0 : ∀ r, 0 ≤ E r := fun r => setIntegral_nonneg measurableSet_ball fun z _ => W_nonneg z
  have hEM : ∀ r, E r ≤ M := fun r => E_le_M D _
  by_cases hA : 1 / 100 ≤ E 4
  · -- a heavy disk of radius 4
    refine ⟨4, by norm_num, le_rfl, ?_⟩
    have hM1 : 1 / 100 ≤ M := hA.trans (hEM 4)
    have hexp : Real.exp (-a) ≤ Real.exp (-(a / 100) / M) := by
      apply Real.exp_le_exp.mpr
      rw [neg_div, neg_le_neg_iff, div_le_iff₀ hM]
      nlinarith
    have h1 : 4 ^ a = 100 * 4 ^ a * Real.exp a * Real.exp (-a) * (1 / 100) := by
      rw [mul_assoc (100 * 4 ^ a), ← Real.exp_add]; simp; ring
    rw [h1]
    have h4 : 0 ≤ (4 : ℝ) ^ a := by positivity
    calc 100 * 4 ^ a * Real.exp a * Real.exp (-a) * (1 / 100)
        ≤ K * Real.exp (-(a / 100) / M) * E 4 := by
          gcongr
          exact le_max_left _ _
      _ = _ := rfl
  · push_neg at hA
    obtain ⟨s, hs, hsm⟩ := small_circle D x
    set R := Real.exp (-(1 / 100) / M) with hR
    have hR0 : 0 < R := Real.exp_pos _
    have hR1 : R < 1 := Real.exp_lt_one_iff.mpr (by
      have : 0 < 1 / 100 / M := by positivity
      rw [neg_div]; linarith)
    have hRs : R ≤ s := by linarith [hs.1]
    -- the mean at radius `R` is at most `1/2`
    have hinc := incr D x hR0 hRs
    have hE2s : E (2 * s) ≤ E 4 := E_mono D x (by linarith [hs.2])
    have hlog : Real.log (s / R) ≤ Real.log 2 + 1 / 100 / M := by
      rw [Real.log_div (by linarith [hs.1]) hR0.ne', hR, Real.log_exp]
      have : Real.log s ≤ Real.log 2 := Real.log_le_log (by linarith [hs.1]) hs.2
      have e : -(1 / 100) / M = -(1 / 100 / M) := neg_div _ _
      linarith
    have hlogn : 0 ≤ Real.log (s / R) := Real.log_nonneg (by rw [le_div_iff₀ hR0]; linarith)
    have hl2 : Real.log 2 < 7 / 10 := by have := Real.log_two_lt_d9; norm_num at this; linarith
    have hEM4 : 1 / 100 / M * E 4 ≤ 1 / 100 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hM]; nlinarith [hEM 4]
    have hinc' : (cmean v x s - cmean v x R) ^ 2 ≤ 17 / 1000 := by
      calc _ ≤ Real.log (s / R) * E (2 * s) := hinc
        _ ≤ Real.log (s / R) * E 4 := mul_le_mul_of_nonneg_left hE2s hlogn
        _ ≤ (Real.log 2 + 1 / 100 / M) * E 4 := mul_le_mul_of_nonneg_right hlog (hE0 4)
        _ = Real.log 2 * E 4 + 1 / 100 / M * E 4 := by ring
        _ ≤ 7 / 10 * (1 / 100) + 1 / 100 := by
            have := hE0 4
            nlinarith
        _ = 17 / 1000 := by norm_num
    have hcR : cmean v x R ≤ 1 / 2 := by
      have hs2 : (cmean v x s) ^ 2 < 1 / 100 := lt_of_le_of_lt hsm hA
      nlinarith [sq_nonneg (cmean v x s - cmean v x R + 1 / 10)]
    -- the means near the center are at least `3/4`
    obtain ⟨r0, hr0, hnear⟩ := cmean_near D.cont x (by norm_num : (0 : ℝ) < 1 / 4)
    obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt (R / r0) (by norm_num : (1 : ℝ) < 2)
    set n : ℕ → ℝ := fun j => cmean v x (R / 2 ^ j) with hn
    set e : ℕ → ℝ := fun j => E (2 * (R / 2 ^ j)) with he
    have hJr : R / 2 ^ J ≤ r0 := by
      rw [div_lt_iff₀ hr0] at hJ
      rw [div_le_iff₀ (by positivity)]; linarith
    have hnJ : 3 / 4 ≤ n J := by
      have := hnear (R / 2 ^ J) (by positivity) hJr
      rw [abs_le] at this
      simp only [hn]; linarith [this.1]
    have hn0 : n 0 = cmean v x R := by simp [hn]
    have hgap : 1 / 4 ≤ n J - n 0 := by rw [hn0]; linarith
    have hinc2 : ∀ j < J, (n (j + 1) - n j) ^ 2 ≤ Real.log 2 * e j := by
      intro j _
      have hpos : 0 < R / 2 ^ (j + 1) := by positivity
      have hle : R / 2 ^ (j + 1) ≤ R / 2 ^ j :=
        div_le_div_of_nonneg_left hR0.le (by positivity) (pow_le_pow_right₀ (by norm_num)
          (Nat.le_succ j))
      have := incr D x hpos hle
      have hratio : R / 2 ^ j / (R / 2 ^ (j + 1)) = 2 := by
        rw [pow_succ]; field_simp
      rw [hratio] at this
      simp only [hn, he]
      nlinarith [this]
    obtain ⟨j, -, hj⟩ := dyadic_pick hq0.le hq1 hlog2 hinc2 hgap
    rw [← hKa] at hj
    refine ⟨2 * (R / 2 ^ j), by positivity, ?_, ?_⟩
    · have : R / 2 ^ j ≤ R := div_le_self hR0.le (one_le_pow₀ (by norm_num))
      linarith
    · have hρ : (2 * (R / 2 ^ j)) ^ a = 2 ^ a * R ^ a * (q ^ 2) ^ j := by
        rw [Real.mul_rpow (by norm_num) (by positivity), Real.div_rpow hR0.le (by positivity),
          two_pow_rpow, hq2]
        have h2a : (0 : ℝ) < 2 ^ a := by positivity
        rw [Real.rpow_neg (by norm_num), inv_pow]
        field_simp
      have hRa : R ^ a = Real.exp (-(a / 100) / M) := by
        rw [hR, ← Real.exp_mul]; congr 1; ring
      have hqj : (q ^ 2) ^ j ≤ e j / Ka := by rw [le_div_iff₀ hKa0]; linarith
      rw [hρ, hRa]
      have hK2 : 2 ^ a / Ka ≤ K := le_max_right _ _
      calc 2 ^ a * Real.exp (-(a / 100) / M) * (q ^ 2) ^ j
          ≤ 2 ^ a * Real.exp (-(a / 100) / M) * (e j / Ka) := by gcongr
        _ = 2 ^ a / Ka * Real.exp (-(a / 100) / M) * e j := by ring
        _ ≤ K * Real.exp (-(a / 100) / M) * e j := by
            have := hE0 (2 * (R / 2 ^ j))
            gcongr
        _ = _ := rfl


/-! ### The covering -/

/-- **Plane cover.** For every `a > 0` there are `C, c > 0` such that for `v` continuous on `ℂ`
with `v² ∈ L¹` and weak partial derivatives `g, h ∈ L²`, writing `M = ∫ v² + g² + h² > 0`,
the set `{v ≥ 1}` is covered by countably many open disks `ball y (r y)`, `y ∈ S`, with
`∑ r^a ≤ C M exp(-c/M)`. -/
theorem plane_cover (a : ℝ) (ha : 0 < a) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ v g h : ℂ → ℝ, Continuous v →
      Integrable (fun z => v z ^ 2) →
      WeakPartial (⊤ : Window) v g 1 → WeakPartial (⊤ : Window) v h Complex.I →
      0 < ∫ z, (v z ^ 2 + g z ^ 2 + h z ^ 2) →
      ∃ (S : Set ℂ) (r : ℂ → ℝ), S.Countable ∧ (∀ y ∈ S, 0 < r y) ∧
        {z | 1 ≤ v z} ⊆ ⋃ y ∈ S, ball y (r y) ∧
        Summable (fun y : S => r y ^ a) ∧
        ∑' y : S, r y ^ a ≤ C * (∫ z, (v z ^ 2 + g z ^ 2 + h z ^ 2)) *
          Real.exp (-c / ∫ z, (v z ^ 2 + g z ^ 2 + h z ^ 2)) := by
  obtain ⟨K, hK0, hK⟩ := radius a ha
  refine ⟨3 ^ a * K, a / 100, by positivity, by positivity, ?_⟩
  intro v g h hv hv2 hg hh hM
  have D : Data v g h := ⟨hv, hv2, hg, hh⟩
  have hWdef : (fun z => W v g h z) = fun z => v z ^ 2 + g z ^ 2 + h z ^ 2 := rfl
  set M := ∫ z, (v z ^ 2 + g z ^ 2 + h z ^ 2) with hMdef
  have hM' : M = ∫ z, W v g h z := rfl
  set T := {z | 1 ≤ v z} with hT
  have hsel : ∀ x ∈ T, ∃ ρ, 0 < ρ ∧ ρ ≤ 4 ∧ ρ ^ a ≤
      K * Real.exp (-(a / 100) / M) * ∫ z in ball x ρ, W v g h z := fun x hx =>
    hK v g h D hM x hx
  choose! ρ hρ0 hρ4 hρa using hsel
  obtain ⟨u, huT, hdisj, hcov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement
    (fun x => ball x (ρ x)) T ρ 2 (by norm_num) (fun x hx => (hρ0 x hx).le) 4 hρ4
    (fun x hx => nonempty_ball.mpr (hρ0 x hx))
  have hρu : ∀ y ∈ u, 0 < ρ y := fun y hy => hρ0 y (huT hy)
  refine ⟨u, fun y => 3 * ρ y, ?_, fun y hy => by have := hρu y hy; positivity, ?_, ?_⟩
  · exact hdisj.countable_of_isOpen (fun y _ => isOpen_ball)
      (fun y hy => nonempty_ball.mpr (hρu y hy))
  · intro x hx
    obtain ⟨y, hy, ⟨z, hzx, hzy⟩, hle⟩ := hcov x hx
    refine mem_iUnion₂.mpr ⟨y, hy, ?_⟩
    rw [mem_ball] at hzx hzy ⊢
    have := dist_triangle x z y
    rw [dist_comm] at hzx
    linarith
  -- summation
  set E : u → ℝ := fun y => ∫ z in ball (y : ℂ) (ρ y), W v g h z with hE
  have hE0 : 0 ≤ E := fun y => setIntegral_nonneg measurableSet_ball fun z _ => W_nonneg z
  have hEsum : ∀ F : Finset u, ∑ y ∈ F, E y ≤ M := by
    intro F
    have hU := integral_biUnion_finset (μ := volume) (f := W v g h) F
      (s := fun y : u => ball (y : ℂ) (ρ y)) (fun y _ => measurableSet_ball)
      (fun y _ y' _ hne => hdisj y.2 y'.2 (fun e => hne (Subtype.ext e)))
      (fun y _ => (W_integrable D).integrableOn)
    rw [hM', ← hU]
    exact E_le_M D _
  have hEs : Summable E := summable_of_sum_le hE0 hEsum
  have hEt : ∑' y, E y ≤ M := Real.tsum_le_of_sum_le hE0 hEsum
  set k := 3 ^ a * K * Real.exp (-(a / 100) / M) with hk
  have hk0 : 0 ≤ k := by positivity
  have hpt : ∀ y : u, (3 * ρ y) ^ a ≤ k * E y := by
    intro y
    have hy := hρa y (huT y.2)
    rw [Real.mul_rpow (by norm_num) (hρu y y.2).le, hk]
    calc 3 ^ a * ρ y ^ a ≤ 3 ^ a * (K * Real.exp (-(a / 100) / M) * E y) := by gcongr
      _ = 3 ^ a * K * Real.exp (-(a / 100) / M) * E y := by ring
  have hnn : ∀ y : u, 0 ≤ (3 * ρ y) ^ a := fun y => by
    have := hρu y y.2; positivity
  have hsum : Summable (fun y : u => (3 * ρ y) ^ a) :=
    Summable.of_nonneg_of_le hnn hpt (hEs.mul_left k)
  refine ⟨hsum, ?_⟩
  calc ∑' y : u, (3 * ρ y) ^ a ≤ ∑' y : u, k * E y := hsum.tsum_le_tsum hpt (hEs.mul_left k)
    _ = k * ∑' y, E y := tsum_mul_left
    _ ≤ k * M := mul_le_mul_of_nonneg_left hEt hk0
    _ = 3 ^ a * K * M * Real.exp (-(a / 100) / M) := by rw [hk]; ring


/-! ### The smooth case -/

theorem hasCompactSupport_of_le {β γ : Type*} [Zero β] [Zero γ] {f : ℂ → β} {F : ℂ → γ}
    (hF : HasCompactSupport F)
    (h : ∀ z, F z = 0 → f z = 0) : HasCompactSupport f :=
  hF.mono fun z hz hFz => hz (h z hFz)

/-- A compactly supported `C¹` function has its directional derivatives as weak partials. -/
theorem weak_of_smooth {φ : ℂ → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (w : ℂ) :
    WeakPartial (⊤ : Window) φ (fun z => fderiv ℝ φ z w) w := by
  have hfd : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv one_ne_zero
  have hdc : HasCompactSupport (fderiv ℝ φ) := hc.fderiv (𝕜 := ℝ)
  have hgc : Continuous fun z => fderiv ℝ φ z w := hfd.clm_apply continuous_const
  have hgs : HasCompactSupport fun z => fderiv ℝ φ z w :=
    hasCompactSupport_of_le hdc (fun z hz => by simp [hz])
  refine ⟨?_, fun ψ => ?_⟩
  · rw [points, TopologicalSpace.Opens.coe_top, integrableOn_univ]
    exact (hgc.pow 2).integrable_of_hasCompactSupport
      (hasCompactSupport_of_le hgs (fun z hz => by simp [hz]))
  · have hψ : ContDiff ℝ 1 ψ := ψ.contDiff.of_le (by exact_mod_cast le_top)
    have hψc : HasCompactSupport ψ := ψ.hasCompactSupport
    have hψd : Continuous fun z => fderiv ℝ ψ z w :=
      (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have i1 : Integrable (fun z => fderiv ℝ φ z w * ψ z) :=
      (hgc.mul hψ.continuous).integrable_of_hasCompactSupport (hψc.mul_left)
    have i2 : Integrable (fun z => φ z * fderiv ℝ ψ z w) :=
      (hφ.continuous.mul hψd).integrable_of_hasCompactSupport (hc.mul_right)
    have i3 : Integrable (fun z => φ z * ψ z) :=
      (hφ.continuous.mul hψ.continuous).integrable_of_hasCompactSupport (hc.mul_right)
    exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable i1 i2 i3
      (fun z _ => (hφ.differentiable one_ne_zero) z) (fun z _ => (hψ.differentiable one_ne_zero) z)

theorem partials_sq_le (L : ℂ →L[ℝ] ℝ) : (L 1) ^ 2 + (L Complex.I) ^ 2 ≤ 2 * ‖L‖ ^ 2 := by
  have h1 : |L 1| ≤ ‖L‖ := by
    have := L.le_opNorm 1; rwa [norm_one, mul_one, Real.norm_eq_abs] at this
  have h2 : |L Complex.I| ≤ ‖L‖ := by
    have := L.le_opNorm Complex.I; rwa [Complex.norm_I, mul_one, Real.norm_eq_abs] at this
  have := sq_abs (L 1)
  have := sq_abs (L Complex.I)
  nlinarith [abs_nonneg (L 1), abs_nonneg (L Complex.I)]

/-- **Plane cover, smooth form.** For compactly supported `C¹` functions, with the energy
`M = ∫ φ² + ‖Dφ‖²` (no positivity needed). -/
theorem plane_cover_smooth (a : ℝ) (ha : 0 < a) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ φ : ℂ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      ∃ (S : Set ℂ) (r : ℂ → ℝ), S.Countable ∧ (∀ y ∈ S, 0 < r y) ∧
        {z | 1 ≤ φ z} ⊆ ⋃ y ∈ S, ball y (r y) ∧
        Summable (fun y : S => r y ^ a) ∧
        ∑' y : S, r y ^ a ≤ C * (∫ z, (φ z ^ 2 + ‖fderiv ℝ φ z‖ ^ 2)) *
          Real.exp (-c / ∫ z, (φ z ^ 2 + ‖fderiv ℝ φ z‖ ^ 2)) := by
  obtain ⟨C, c, hC, hc, hcov⟩ := plane_cover a ha
  refine ⟨2 * C, c / 2, by positivity, by positivity, ?_⟩
  intro φ hφ hcs
  set Ms := ∫ z, (φ z ^ 2 + ‖fderiv ℝ φ z‖ ^ 2) with hMs
  have hMs0 : 0 ≤ Ms := integral_nonneg fun z => by positivity
  by_cases hT : ∃ z, 1 ≤ φ z
  swap
  · push_neg at hT
    refine ⟨∅, fun _ => 0, countable_empty, fun y hy => hy.elim, ?_, ?_, ?_⟩
    · intro z hz; exact absurd hz (not_le.mpr (hT z))
    · simp only [Real.zero_rpow ha.ne']; exact summable_zero
    · rw [tsum_empty]; positivity
  obtain ⟨z0, hz0⟩ := hT
  set g : ℂ → ℝ := fun z => fderiv ℝ φ z 1
  set h : ℂ → ℝ := fun z => fderiv ℝ φ z Complex.I
  have hg := weak_of_smooth hφ hcs 1
  have hh := weak_of_smooth hφ hcs Complex.I
  have hfd : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv one_ne_zero
  have hdc : HasCompactSupport (fderiv ℝ φ) := hcs.fderiv (𝕜 := ℝ)
  have hφ2 : Integrable (fun z => φ z ^ 2) :=
    (hφ.continuous.pow 2).integrable_of_hasCompactSupport
      (hasCompactSupport_of_le hcs (fun z hz => by simp [hz]))
  have hD2 : Integrable (fun z => ‖fderiv ℝ φ z‖ ^ 2) :=
    (hfd.norm.pow 2).integrable_of_hasCompactSupport
      (hasCompactSupport_of_le hdc (fun z hz => by simp [hz]))
  have hWi : Integrable (fun z => φ z ^ 2 + g z ^ 2 + h z ^ 2) :=
    (hφ2.add (integrable_of_weak hg)).add (integrable_of_weak hh)
  set Mw := ∫ z, (φ z ^ 2 + g z ^ 2 + h z ^ 2) with hMwdef
  have hMw : 0 < Mw := by
    have hnn : 0 ≤ fun z => φ z ^ 2 + g z ^ 2 + h z ^ 2 := fun z => by positivity
    rw [hMwdef, integral_pos_iff_support_of_nonneg hnn hWi]
    have hcont : Continuous fun z => φ z ^ 2 + g z ^ 2 + h z ^ 2 := by
      have h1 : Continuous g := hfd.clm_apply continuous_const
      have h2 : Continuous h := hfd.clm_apply continuous_const
      have := hφ.continuous
      fun_prop
    refine (hcont.isOpen_support).measure_pos volume ⟨z0, ?_⟩
    simp only [Function.mem_support]
    have : 1 ≤ φ z0 ^ 2 := by nlinarith
    positivity
  have hMle : Mw ≤ 2 * Ms := by
    rw [hMwdef, hMs, ← integral_const_mul]
    refine integral_mono hWi ((hφ2.add hD2).const_mul 2) (fun z => ?_)
    have := partials_sq_le (fderiv ℝ φ z)
    simp only [g, h]
    nlinarith [sq_nonneg (φ z)]
  obtain ⟨S, r, hS, hr, hcover, hsum, hbound⟩ := hcov φ g h hφ.continuous hφ2 hg hh hMw
  refine ⟨S, r, hS, hr, hcover, hsum, hbound.trans ?_⟩
  have hMs' : 0 < Ms := by linarith
  have hexp : Real.exp (-c / Mw) ≤ Real.exp (-(c / 2) / Ms) := by
    apply Real.exp_le_exp.mpr
    rw [neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ hMs' hMw]
    nlinarith
  calc C * Mw * Real.exp (-c / Mw) ≤ C * (2 * Ms) * Real.exp (-(c / 2) / Ms) := by
        gcongr
    _ = 2 * C * Ms * Real.exp (-(c / 2) / Ms) := by ring

/-! ### The form with the package's cutoff energy -/

/-- **Plane cover, cutoff-energy form.** For `v` continuous with `v² ∈ L¹` and
`CutoffEnergy ⊤ v E`, the set `{v ≥ 1}` is covered by countably many open disks with
`∑ r^a ≤ C M exp(-c/M)`, `M = ∫ v² + E`. No positivity is assumed. -/
theorem plane_cover_energy (a : ℝ) (ha : 0 < a) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (v : ℂ → ℝ) (E : ℝ), Continuous v →
      Integrable (fun z => v z ^ 2) → CutoffEnergy (⊤ : Window) v E →
      ∃ (S : Set ℂ) (r : ℂ → ℝ), S.Countable ∧ (∀ y ∈ S, 0 < r y) ∧
        {z | 1 ≤ v z} ⊆ ⋃ y ∈ S, ball y (r y) ∧
        Summable (fun y : S => r y ^ a) ∧
        ∑' y : S, r y ^ a ≤ C * ((∫ z, v z ^ 2) + E) *
          Real.exp (-c / ((∫ z, v z ^ 2) + E)) := by
  obtain ⟨C, c, hC, hc, hcov⟩ := plane_cover a ha
  refine ⟨C, c, hC, hc, ?_⟩
  rintro v E hv hv2 ⟨g, h, hg, hh, hE⟩
  rw [points, TopologicalSpace.Opens.coe_top, setIntegral_univ] at hE
  have hg2 := integrable_of_weak hg
  have hh2 := integrable_of_weak hh
  have hGH0 : 0 ≤ ∫ z, ((g z) ^ 2 + (h z) ^ 2) := integral_nonneg fun z => by positivity
  have hV0 : 0 ≤ ∫ z, v z ^ 2 := integral_nonneg fun z => sq_nonneg (v z)
  set M' := (∫ z, v z ^ 2) + E with hM'
  have hM'0 : 0 ≤ M' := by linarith
  by_cases hT : ∃ z, 1 ≤ v z
  swap
  · push_neg at hT
    refine ⟨∅, fun _ => 0, countable_empty, fun y hy => hy.elim, ?_, ?_, ?_⟩
    · intro z hz; exact absurd hz (not_le.mpr (hT z))
    · simp only [Real.zero_rpow ha.ne']; exact summable_zero
    · rw [tsum_empty]; exact mul_nonneg (mul_nonneg hC.le hM'0) (Real.exp_pos _).le
  obtain ⟨z0, hz0⟩ := hT
  have hVpos : 0 < ∫ z, v z ^ 2 := by
    have hnn : 0 ≤ fun z => v z ^ 2 := fun z => sq_nonneg (v z)
    rw [integral_pos_iff_support_of_nonneg hnn hv2]
    refine ((hv.pow 2).isOpen_support).measure_pos volume ⟨z0, ?_⟩
    simp only [Function.mem_support]
    have : 1 ≤ v z0 ^ 2 := by nlinarith
    exact (lt_of_lt_of_le one_pos this).ne'
  have hWi : Integrable (fun z => v z ^ 2 + g z ^ 2 + h z ^ 2) := (hv2.add hg2).add hh2
  set M := ∫ z, (v z ^ 2 + g z ^ 2 + h z ^ 2) with hMdef
  have hsplit : M = (∫ z, v z ^ 2) + ∫ z, ((g z) ^ 2 + (h z) ^ 2) := by
    have hGH : Integrable (fun z => g z ^ 2 + h z ^ 2) := hg2.add hh2
    rw [hMdef, ← integral_add hv2 hGH]
    congr 1
    funext z
    ring
  have hM : 0 < M := by linarith
  have hMM : M ≤ M' := by linarith
  have hM'pos : 0 < M' := lt_of_lt_of_le hM hMM
  obtain ⟨S, r, hS, hr, hcover, hsum, hbound⟩ := hcov v g h hv hv2 hg hh hM
  refine ⟨S, r, hS, hr, hcover, hsum, hbound.trans ?_⟩
  have hexp : Real.exp (-c / M) ≤ Real.exp (-c / M') := by
    apply Real.exp_le_exp.mpr
    rw [neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ hM'pos hM]
    nlinarith
  exact mul_le_mul (mul_le_mul_of_nonneg_left hMM hC.le) hexp (Real.exp_pos _).le
    (mul_pos hC hM'pos).le

end IGBlueprint.Lib.PlaneCover
