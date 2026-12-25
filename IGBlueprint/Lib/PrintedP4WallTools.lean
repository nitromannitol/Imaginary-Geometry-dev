import Mathlib

/-!
# Elementary analysis for the step at the walls

A Poincaré inequality on a disc for a function which vanishes somewhere on every circle about the
centre, a radial test function whose Laplacian is the difference of two radial densities, and two
smooth cut-offs of the values.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Real
open scoped ContDiff

namespace IGBlueprint.Lib.WallTools

/-- The derivative of `u` in the direction `v`. -/
abbrev dd (v : ℂ) (u : ℂ → ℝ) : ℂ → ℝ := fun z => fderiv ℝ u z v

/-- The square of the length of the gradient. -/
abbrev sqGrad (u : ℂ → ℝ) : ℂ → ℝ := fun z => dd 1 u z ^ 2 + dd Complex.I u z ^ 2

lemma continuous_dd {u : ℂ → ℝ} (hu : ContDiff ℝ 1 u) (v : ℂ) : Continuous (dd v u) :=
  (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const

lemma continuous_sqGrad {u : ℂ → ℝ} (hu : ContDiff ℝ 1 u) : Continuous (sqGrad u) :=
  ((continuous_dd hu 1).pow 2).add ((continuous_dd hu Complex.I).pow 2)

lemma sq_fderiv_le (u : ℂ → ℝ) (z v : ℂ) :
    fderiv ℝ u z v ^ 2 ≤ ‖v‖ ^ 2 * sqGrad u z := by
  have e : fderiv ℝ u z v = v.re * dd 1 u z + v.im * dd Complex.I u z := by
    have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by
      rw [Complex.real_smul, Complex.real_smul, mul_one, Complex.re_add_im]
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hn : ‖v‖ ^ 2 = v.re ^ 2 + v.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [e, hn]
  unfold sqGrad
  nlinarith [sq_nonneg (v.re * dd Complex.I u z - v.im * dd 1 u z)]

lemma sq_integral_le {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ t in -π..π, g t) ^ 2 ≤ 2 * π * ∫ t in -π..π, g t ^ 2 := by
  set I := ∫ t in -π..π, g t with hI
  set m := I / (2 * π) with hm
  have h0 : 0 ≤ ∫ t in -π..π, (g t - m) ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith [pi_pos]) fun _ _ => sq_nonneg _
  have h1 : (∫ t in -π..π, (g t - m) ^ 2)
      = (∫ t in -π..π, g t ^ 2) - 2 * m * I + m ^ 2 * (2 * π) := by
    have e : (fun t => (g t - m) ^ 2) = fun t => (g t ^ 2 - 2 * m * g t) + m ^ 2 := by
      funext t; ring
    have i1 : IntervalIntegrable (fun t => g t ^ 2) volume (-π) π := (hg.pow 2).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun t => 2 * m * g t) volume (-π) π :=
      (continuous_const.mul hg).intervalIntegrable _ _
    rw [e, intervalIntegral.integral_add (i1.sub i2) intervalIntegrable_const,
      intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul, ← hI]
    ring
  have h2 : m * (2 * π) = I := by
    rw [hm]; field_simp
  have h3 : 0 ≤ (∫ t in -π..π, g t ^ 2) - m * I := by
    have : m ^ 2 * (2 * π) = m * I := by rw [← h2]; ring
    rw [h1, this] at h0; linarith
  have h4 := mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * π) h3
  have h5 : 2 * π * (m * I) = I ^ 2 := by
    rw [sq]; conv_rhs => lhs; rw [← h2]
    ring
  rw [mul_sub, h5] at h4
  linarith

/-- **Poincaré on a circle** for a function which vanishes at one of its points. -/
lemma circle_poincare {u : ℂ → ℝ} (hu : ContDiff ℝ 1 u) (z0 : ℂ) {ρ : ℝ}
    (h0 : ∃ z ∈ sphere z0 ρ, u z = 0) :
    ∫ t in -π..π, u (circleMap z0 ρ t) ^ 2
      ≤ 4 * π ^ 2 * ρ ^ 2 * ∫ t in -π..π, sqGrad u (circleMap z0 ρ t) := by
  obtain ⟨z, hz, hz0⟩ := h0
  have hzρ : ‖z - z0‖ = ρ := by rwa [mem_sphere, dist_eq_norm] at hz
  set t0 := Complex.arg (z - z0) with ht0
  have ht0m : t0 ∈ Icc (-π) π := ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩
  have hzt : circleMap z0 ρ t0 = z := by
    rw [circleMap, ← hzρ, ht0, Complex.norm_mul_exp_arg_mul_I]; ring
  set h : ℝ → ℝ := fun t => u (circleMap z0 ρ t) with hh
  set h' : ℝ → ℝ := fun t => fderiv ℝ u (circleMap z0 ρ t) (circleMap 0 ρ t * Complex.I) with hh'
  have hder : ∀ t, HasDerivAt h (h' t) t := fun t =>
    ((hu.differentiable one_ne_zero (circleMap z0 ρ t)).hasFDerivAt).comp_hasDerivAt t
      (hasDerivAt_circleMap z0 ρ t)
  have hc : Continuous h' :=
    ((hu.continuous_fderiv one_ne_zero).comp (continuous_circleMap z0 ρ)).clm_apply
      ((continuous_circleMap 0 ρ).mul continuous_const)
  have hsq : ∀ t, h' t ^ 2 ≤ ρ ^ 2 * sqGrad u (circleMap z0 ρ t) := fun t => by
    have := sq_fderiv_le u (circleMap z0 ρ t) (circleMap 0 ρ t * Complex.I)
    have e : ‖circleMap 0 ρ t * Complex.I‖ ^ 2 = ρ ^ 2 := by
      rw [norm_mul, Complex.norm_I, mul_one, norm_circleMap_zero, sq_abs]
    rwa [e] at this
  have hE : Continuous fun t => sqGrad u (circleMap z0 ρ t) :=
    (continuous_sqGrad hu).comp (continuous_circleMap z0 ρ)
  set A := ∫ t in -π..π, h' t ^ 2 with hA
  have hpi : -π ≤ π := by linarith [pi_pos]
  have hb : ∀ t ∈ Icc (-π) π, h t ^ 2 ≤ 2 * π * A := by
    intro t ht
    have h1 : h t = ∫ s in t0..t, h' s := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hder s)
        (hc.intervalIntegrable _ _)]
      have : h t0 = 0 := by simp only [hh, hzt, hz0]
      rw [this, sub_zero]
    have h2 : |h t| ≤ ∫ s in -π..π, |h' s| := by
      rw [h1]
      refine (intervalIntegral.norm_integral_le_abs_integral_norm (f := h')).trans ?_
      simp only [Real.norm_eq_abs]
      have i : IntervalIntegrable (fun s => |h' s|) volume (-π) π := hc.abs.intervalIntegrable _ _
      rw [intervalIntegral.abs_integral_eq_abs_integral_uIoc,
        abs_of_nonneg (integral_nonneg fun s => abs_nonneg _),
        intervalIntegral.integral_of_le hpi]
      refine setIntegral_mono_set i.1 (Eventually.of_forall fun s => abs_nonneg _)
        (Eventually.of_forall fun s hs => ?_)
      have hs' : s ∈ Ioc (min t0 t) (max t0 t) := hs
      exact ⟨lt_of_le_of_lt (le_min ht0m.1 ht.1) hs'.1, hs'.2.trans (max_le ht0m.2 ht.2)⟩
    have h3 := sq_integral_le hc.abs
    simp only [sq_abs] at h3
    calc h t ^ 2 = |h t| ^ 2 := (sq_abs _).symm
      _ ≤ (∫ s in -π..π, |h' s|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
      _ ≤ 2 * π * A := h3
  have hcu : Continuous h := hu.continuous.comp (continuous_circleMap z0 ρ)
  have h4 : (∫ t in -π..π, h t ^ 2) ≤ ∫ _ in -π..π, 2 * π * A :=
    intervalIntegral.integral_mono_on hpi ((hcu.pow 2).intervalIntegrable _ _)
      intervalIntegrable_const hb
  have h5 : A ≤ ρ ^ 2 * ∫ t in -π..π, sqGrad u (circleMap z0 ρ t) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hpi ((hc.pow 2).intervalIntegrable _ _)
      ((continuous_const.mul hE).intervalIntegrable _ _) fun t _ => hsq t
  rw [intervalIntegral.integral_const, smul_eq_mul] at h4
  calc (∫ t in -π..π, h t ^ 2) ≤ (π - -π) * (2 * π * A) := h4
    _ = 4 * π ^ 2 * A := by ring
    _ ≤ 4 * π ^ 2 * (ρ ^ 2 * ∫ t in -π..π, sqGrad u (circleMap z0 ρ t)) :=
        mul_le_mul_of_nonneg_left h5 (by positivity)
    _ = _ := by ring

lemma integral_ball_polar {g : ℂ → ℝ} (hg : Continuous g) (z0 : ℂ) (r : ℝ) :
    ∫ z in ball z0 r, g z = ∫ ρ in Ioo 0 r, ρ * ∫ t in -π..π, g (circleMap z0 ρ t) := by
  set k : ℝ × ℝ → ℝ := fun p => p.1 * g (circleMap z0 p.1 p.2) with hk
  have hkc : Continuous k := by
    refine continuous_fst.mul (hg.comp ?_)
    unfold circleMap
    fun_prop
  have h1 : ∫ z in ball z0 r, g z = ∫ z, (ball 0 r).indicator (fun z => g (z0 + z)) z := by
    rw [← integral_indicator measurableSet_ball, ← integral_add_left_eq_self _ z0]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [indicator, mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero]
  have h2 : ∀ p ∈ polarCoord.target,
      p.1 • (ball 0 r).indicator (fun z => g (z0 + z)) (Complex.polarCoord.symm p)
        = (Iio r ×ˢ (univ : Set ℝ)).indicator k p := by
    intro p hp
    have hp1 : 0 < p.1 := hp.1
    have hn : ‖Complex.polarCoord.symm p‖ = p.1 := by
      rw [Complex.norm_polarCoord_symm, abs_of_pos hp1]
    have hc : z0 + Complex.polarCoord.symm p = circleMap z0 p.1 p.2 := by
      rw [Complex.polarCoord_symm_apply, circleMap, Complex.exp_mul_I, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin]
    have hm : Complex.polarCoord.symm p ∈ ball (0 : ℂ) r ↔ p ∈ Iio r ×ˢ (univ : Set ℝ) := by
      rw [mem_ball_zero_iff, hn]; simp
    by_cases h : p ∈ Iio r ×ˢ (univ : Set ℝ)
    · rw [indicator_of_mem h, indicator_of_mem (hm.2 h), smul_eq_mul, hc]
    · rw [indicator_of_notMem h, indicator_of_notMem (mt hm.1 h), smul_zero]
  have h3 : polarCoord.target ∩ Iio r ×ˢ (univ : Set ℝ) = Ioo 0 r ×ˢ Ioo (-π) π := by
    rw [polarCoord_target, prod_inter_prod, inter_univ, Ioi_inter_Iio]
  rw [h1, ← Complex.integral_comp_polarCoord_symm,
    setIntegral_congr_fun polarCoord.open_target.measurableSet h2,
    setIntegral_indicator (measurableSet_Iio.prod MeasurableSet.univ), h3, Measure.volume_eq_prod,
    setIntegral_prod]
  · refine setIntegral_congr_fun measurableSet_Ioo fun ρ _ => ?_
    simp only [hk]
    rw [integral_const_mul, intervalIntegral.integral_of_le (by linarith [pi_pos]),
      integral_Ioc_eq_integral_Ioo]
  · refine (hkc.continuousOn.integrableOn_compact
      ((isCompact_Icc (a := (0 : ℝ)) (b := r)).prod (isCompact_Icc (a := -π) (b := π)))).mono_set ?_
    exact prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self

/-- **Poincaré on a disc** for a function which vanishes somewhere on every circle about the centre. -/
lemma disk_poincare {u : ℂ → ℝ} (hu : ContDiff ℝ 1 u) (z0 : ℂ) {r : ℝ}
    (h0 : ∀ ρ, 0 < ρ → ρ < r → ∃ z ∈ sphere z0 ρ, u z = 0) :
    ∫ z in ball z0 r, u z ^ 2 ≤ 4 * π ^ 2 * r ^ 2 * ∫ z in ball z0 r, sqGrad u z := by
  rw [integral_ball_polar (g := fun z => u z ^ 2) (hu.continuous.pow 2),
    integral_ball_polar (continuous_sqGrad hu), ← integral_const_mul]
  have hcont : ∀ g : ℂ → ℝ, Continuous g →
      IntegrableOn (fun ρ => ρ * ∫ t in -π..π, g (circleMap z0 ρ t)) (Ioo 0 r) := by
    intro g hg
    have hc : Continuous fun ρ => ∫ t in -π..π, g (circleMap z0 ρ t) := by
      refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun ρ t => g (circleMap z0 ρ t)) ?_ _ _
      refine hg.comp ?_
      unfold circleMap
      fun_prop
    exact ((continuous_id.mul hc).continuousOn.integrableOn_compact
      (isCompact_Icc (a := (0 : ℝ)) (b := r))).mono_set Ioo_subset_Icc_self
  refine setIntegral_mono_on (hcont _ (hu.continuous.pow 2))
    ((hcont _ (continuous_sqGrad hu)).const_mul _) measurableSet_Ioo fun ρ hρ => ?_
  have h1 := circle_poincare hu z0 (h0 ρ hρ.1 hρ.2)
  have hE : 0 ≤ ∫ t in -π..π, sqGrad u (circleMap z0 ρ t) :=
    intervalIntegral.integral_nonneg (by linarith [pi_pos])
      fun t _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
  calc ρ * ∫ t in -π..π, u (circleMap z0 ρ t) ^ 2
      ≤ ρ * (4 * π ^ 2 * ρ ^ 2 * ∫ t in -π..π, sqGrad u (circleMap z0 ρ t)) :=
        mul_le_mul_of_nonneg_left h1 hρ.1.le
    _ ≤ ρ * (4 * π ^ 2 * r ^ 2 * ∫ t in -π..π, sqGrad u (circleMap z0 ρ t)) := by
        have := pow_le_pow_left₀ hρ.1.le hρ.2.le 2
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left this (by positivity)) hE) hρ.1.le
    _ = _ := by ring

/-! ### A bump on `(1/4, 3/4)` and its primitive -/

def bumpHalf : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩

/-- A smooth density on `(1/4, 3/4)`. -/
def bden : ℝ → ℝ := bumpHalf.normed volume

/-- The primitive of `bden`: a smooth monotone step from `0` to `1`. -/
def bstep (t : ℝ) : ℝ := ∫ x in (0 : ℝ)..t, bden x

lemma bden_nonneg (t : ℝ) : 0 ≤ bden t := bumpHalf.nonneg_normed t

lemma contDiff_bden : ContDiff ℝ ∞ bden := bumpHalf.contDiff_normed

lemma continuous_bden : Continuous bden := contDiff_bden.continuous

lemma support_bden : Function.support bden = ball (1 / 2 : ℝ) (1 / 4) := bumpHalf.support_normed_eq

lemma bden_eq_zero {t : ℝ} (ht : t ≤ 1 / 4 ∨ 3 / 4 ≤ t) : bden t = 0 := by
  have : t ∉ Function.support bden := by
    rw [support_bden, mem_ball, Real.dist_eq, not_lt]
    rcases ht with ht | ht
    · rw [abs_of_nonpos (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith)]; linarith
  simpa using this

lemma exists_bden_le : ∃ M, ∀ t, bden t ≤ M := by
  obtain ⟨M, hM⟩ := continuous_bden.bounded_above_of_compact_support bumpHalf.hasCompactSupport_normed
  exact ⟨M, fun t => (le_abs_self _).trans (hM t)⟩

lemma hasDerivAt_bstep (t : ℝ) : HasDerivAt bstep (bden t) t :=
  intervalIntegral.integral_hasDerivAt_right (continuous_bden.intervalIntegrable _ _)
    (continuous_bden.stronglyMeasurableAtFilter _ _) continuous_bden.continuousAt

lemma deriv_bstep : deriv bstep = bden := funext fun t => (hasDerivAt_bstep t).deriv

lemma contDiff_bstep : ContDiff ℝ ∞ bstep :=
  contDiff_infty_iff_deriv.2 ⟨fun t => (hasDerivAt_bstep t).differentiableAt,
    by rw [deriv_bstep]; exact contDiff_bden⟩

lemma monotone_bstep : Monotone bstep :=
  monotone_of_deriv_nonneg (fun t => (hasDerivAt_bstep t).differentiableAt)
    fun t => by rw [deriv_bstep]; exact bden_nonneg t

lemma bstep_of_le {t : ℝ} (ht : t ≤ 1 / 4) : bstep t = 0 := by
  unfold bstep
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun x hx => ?_,
    intervalIntegral.integral_zero]
  exact bden_eq_zero (Or.inl (hx.2.trans (max_le (by norm_num) ht)))

lemma bstep_of_ge {t : ℝ} (ht : 3 / 4 ≤ t) : bstep t = 1 := by
  unfold bstep
  rw [intervalIntegral.integral_eq_integral_of_support_subset]
  · exact bumpHalf.integral_normed
  · rw [support_bden]
    intro x hx
    rw [mem_ball, Real.dist_eq, abs_lt] at hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

lemma bstep_nonneg (t : ℝ) : 0 ≤ bstep t := by
  have h := monotone_bstep (min_le_left t (1 / 4))
  rwa [bstep_of_le (min_le_right _ _)] at h

lemma bstep_le_one (t : ℝ) : bstep t ≤ 1 := by
  have h := monotone_bstep (le_max_left t (3 / 4))
  rwa [bstep_of_ge (le_max_right _ _)] at h

/-! ### The cut-off of the positive part -/

/-- A smooth convex function which vanishes on `(-∞, 0]` and is at least `t - ε`. -/
lemma exists_beta {ε : ℝ} (hε : 0 < ε) : ∃ β β' β'' : ℝ → ℝ, ContDiff ℝ ∞ β ∧ ContDiff ℝ ∞ β' ∧
    (∀ t, HasDerivAt β (β' t) t) ∧ (∀ t, HasDerivAt β' (β'' t) t) ∧
    (∀ t ≤ 0, β t = 0) ∧ (∀ t ≤ 0, β' t = 0) ∧ (∀ t, 0 ≤ β t) ∧ (∀ t, t - ε ≤ β t) ∧
    (∀ t, 0 ≤ β' t ∧ β' t ≤ 1) ∧ ∃ M, ∀ t, 0 ≤ β'' t ∧ β'' t ≤ M := by
  set β' : ℝ → ℝ := fun t => bstep (t / ε) with hβ'
  have hc' : ContDiff ℝ ∞ β' := contDiff_bstep.comp (contDiff_id.div_const ε)
  set β : ℝ → ℝ := fun t => ∫ x in (0 : ℝ)..t, β' x with hβ
  have hd : ∀ t, HasDerivAt β (β' t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hc'.continuous.intervalIntegrable _ _)
      (hc'.continuous.stronglyMeasurableAtFilter _ _) hc'.continuous.continuousAt
  have hc : ContDiff ℝ ∞ β := by
    refine contDiff_infty_iff_deriv.2 ⟨fun t => (hd t).differentiableAt, ?_⟩
    rw [funext fun t => (hd t).deriv]; exact hc'
  have h'0 : ∀ t ≤ 0, β' t = 0 := fun t ht =>
    bstep_of_le ((div_nonpos_of_nonpos_of_nonneg ht hε.le).trans (by norm_num))
  have h0 : ∀ t ≤ 0, β t = 0 := fun t ht => by
    rw [hβ]
    simp only
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun x hx => ?_,
      intervalIntegral.integral_zero]
    exact h'0 x (hx.2.trans (max_le le_rfl ht))
  have hnn : ∀ t, 0 ≤ β t := fun t => by
    rcases le_total t 0 with ht | ht
    · rw [h0 t ht]
    · exact intervalIntegral.integral_nonneg ht fun x _ => bstep_nonneg _
  have hlow : ∀ t, t - ε ≤ β t := fun t => by
    rcases le_total t ε with ht | ht
    · linarith [hnn t]
    · have e : β t = β ε + ∫ x in ε..t, β' x :=
        (intervalIntegral.integral_add_adjacent_intervals (hc'.continuous.intervalIntegrable _ _)
          (hc'.continuous.intervalIntegrable _ _)).symm
      have e1 : (∫ x in ε..t, β' x) = t - ε := by
        rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) fun x hx => ?_,
          intervalIntegral.integral_const, smul_eq_mul, mul_one]
        rw [uIcc_of_le ht] at hx
        exact bstep_of_ge (by rw [le_div_iff₀ hε]; linarith [hx.1])
      rw [e, e1]; linarith [hnn ε]
  obtain ⟨M, hM⟩ := exists_bden_le
  refine ⟨β, β', fun t => bden (t / ε) / ε, hc, hc', hd, fun t => ?_, h0, h'0, hnn, hlow,
    fun t => ⟨bstep_nonneg _, bstep_le_one _⟩, M / ε, fun t =>
    ⟨div_nonneg (bden_nonneg _) hε.le, div_le_div_of_nonneg_right (hM _) hε.le⟩⟩
  have := (hasDerivAt_bstep (t / ε)).comp t ((hasDerivAt_id t).div_const ε)
  rwa [mul_one_div] at this

/-- A smooth `1`-Lipschitz bounded function which is the identity on `[-C, C]`. -/
lemma exists_trunc {C : ℝ} (hC : 0 ≤ C) : ∃ T T' : ℝ → ℝ, ContDiff ℝ ∞ T ∧
    (∀ t, HasDerivAt T (T' t) t) ∧ (∀ t, |T' t| ≤ 1) ∧ (∀ t, |t| ≤ C → T t = t) ∧
    ∀ t, |T t| ≤ C + 1 := by
  set χ : ContDiffBump (0 : ℝ) := ⟨C + 1 / 2, C + 1, by linarith, by linarith⟩ with hχ
  have hc' : ContDiff ℝ ∞ (χ : ℝ → ℝ) := χ.contDiff
  set T : ℝ → ℝ := fun t => ∫ x in (0 : ℝ)..t, χ x with hT
  have hd : ∀ t, HasDerivAt T (χ t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hc'.continuous.intervalIntegrable _ _)
      (hc'.continuous.stronglyMeasurableAtFilter _ _) hc'.continuous.continuousAt
  have h1 : ∀ t, |χ t| ≤ 1 := fun t => by
    rw [abs_of_nonneg χ.nonneg]; exact χ.le_one
  have hbound : ∀ a b : ℝ, |∫ x in a..b, χ x| ≤ |b - a| := fun a b => by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := 1)
      (f := (χ : ℝ → ℝ)) fun x _ => (Real.norm_eq_abs _).trans_le (h1 x)
    rwa [Real.norm_eq_abs, one_mul] at this
  have hzero : ∀ x : ℝ, C + 1 ≤ |x| → χ x = 0 := fun x hx =>
    χ.zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; exact hx)
  refine ⟨T, χ, ?_, hd, h1, fun t ht => ?_, fun t => ?_⟩
  · refine contDiff_infty_iff_deriv.2 ⟨fun t => (hd t).differentiableAt, ?_⟩
    rw [funext fun t => (hd t).deriv]; exact hc'
  · have e : T t = ∫ _ in (0 : ℝ)..t, (1 : ℝ) := by
      refine intervalIntegral.integral_congr fun x hx => χ.one_of_mem_closedBall ?_
      rw [mem_closedBall, Real.dist_eq, sub_zero]
      have h2 := abs_sub_left_of_mem_uIcc hx
      rw [sub_zero, sub_zero] at h2
      exact h2.trans (ht.trans (by simp only [hχ]; linarith))
    rw [e, intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]
  · rcases le_total |t| (C + 1) with ht | ht
    · exact (hbound 0 t).trans (by rwa [sub_zero])
    · obtain ⟨a, ha, hat⟩ : ∃ a : ℝ, |a| = C + 1 ∧ ∀ x ∈ uIcc a t, C + 1 ≤ |x| := by
        rcases le_abs.1 ht with h | h
        · refine ⟨C + 1, abs_of_nonneg (by linarith), fun x hx => ?_⟩
          rw [uIcc_of_le h] at hx
          exact hx.1.trans (le_abs_self _)
        · refine ⟨-(C + 1), by rw [abs_neg, abs_of_nonneg (by linarith)], fun x hx => ?_⟩
          rw [uIcc_of_ge (by linarith : t ≤ -(C + 1))] at hx
          exact le_abs.2 (Or.inr (by linarith [hx.2]))
      have e : T t = T a := by
        have h2 : (∫ x in a..t, χ x) = 0 := by
          rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun x hx => hzero x (hat x hx),
            intervalIntegral.integral_zero]
        have h3 := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (a := 0) (b := a)
          (c := t) (f := (χ : ℝ → ℝ)) (hc'.continuous.intervalIntegrable _ _)
          (hc'.continuous.intervalIntegrable _ _)
        rw [h2, add_zero] at h3
        exact h3.symm
      rw [e]
      exact (hbound 0 a).trans (by rw [sub_zero, ha])

/-! ### The radial test function -/

/-- The radial density of radius `σ` in the variable `‖z‖²`. -/
def rden (σ t : ℝ) : ℝ := bden (t / σ ^ 2) / σ ^ 2

/-- A nonnegative test function on the disc of radius `s` whose Laplacian is the difference of the
densities of radius `s` and of radius `δ`. -/
lemma exists_radial {δ s : ℝ} (hδ : 0 < δ) (hδs : δ ≤ s) (w : ℂ) :
    ∃ φ : ℂ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ z, 0 ≤ φ z) ∧ (∀ z, s ≤ ‖z - w‖ → φ z = 0) ∧
      ∀ z, dd 1 (dd 1 φ) z + dd Complex.I (dd Complex.I φ) z
        = rden s (‖z - w‖ ^ 2) - rden δ (‖z - w‖ ^ 2) := by
  have hs : 0 < s := hδ.trans_le hδs
  have hs2 : (0 : ℝ) < s ^ 2 := by positivity
  have hδ2 : (0 : ℝ) < δ ^ 2 := by positivity
  have hle : δ ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hδ.le hδs 2
  set q : ℝ → ℝ := fun t => (bstep (t / s ^ 2) - bstep (t / δ ^ 2)) / 4 with hq
  set h : ℝ → ℝ := fun t => q t / t with hh
  have hqc : ContDiff ℝ ∞ q :=
    ((contDiff_bstep.comp (contDiff_id.div_const _)).sub
      (contDiff_bstep.comp (contDiff_id.div_const _))).div_const 4
  have h_small : ∀ t ≤ δ ^ 2 / 4, h t = 0 := fun t ht => by
    have h1 : t / δ ^ 2 ≤ 1 / 4 := by rw [div_le_iff₀ hδ2]; linarith
    have h2 : t / s ^ 2 ≤ 1 / 4 := by rw [div_le_iff₀ hs2]; linarith
    simp only [hh, hq, bstep_of_le h1, bstep_of_le h2, sub_zero, zero_div]
  have h_big : ∀ t, 3 / 4 * s ^ 2 ≤ t → h t = 0 := fun t ht => by
    have h1 : 3 / 4 ≤ t / s ^ 2 := by rw [le_div_iff₀ hs2]; exact ht
    have h2 : 3 / 4 ≤ t / δ ^ 2 := by rw [le_div_iff₀ hδ2]; linarith
    simp only [hh, hq, bstep_of_ge h1, bstep_of_ge h2, sub_self, zero_div]
  have hnonpos : ∀ t, h t ≤ 0 := fun t => by
    rcases le_total t (δ ^ 2 / 4) with ht | ht
    · rw [h_small t ht]
    · have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
      have h1 : t / s ^ 2 ≤ t / δ ^ 2 := div_le_div_of_nonneg_left ht0.le hδ2 hle
      have h2 := monotone_bstep h1
      exact div_nonpos_of_nonpos_of_nonneg (by simp only [hq]; linarith) ht0.le
  have hhc : ContDiff ℝ ∞ h := by
    refine contDiff_iff_contDiffAt.2 fun t => ?_
    rcases lt_or_ge t (δ ^ 2 / 4) with ht | ht
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds ht] with x hx using h_small x (le_of_lt hx)
    · have ht0 : t ≠ 0 := (lt_of_lt_of_le (by positivity : (0 : ℝ) < δ ^ 2 / 4) ht).ne'
      exact hqc.contDiffAt.div contDiffAt_id ht0
  set Φ : ℝ → ℝ := fun t => ∫ x in s ^ 2..t, h x with hΦ
  have hd : ∀ t, HasDerivAt Φ (h t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hhc.continuous.intervalIntegrable _ _)
      (hhc.continuous.stronglyMeasurableAtFilter _ _) hhc.continuous.continuousAt
  have hΦc : ContDiff ℝ ∞ Φ := by
    refine contDiff_infty_iff_deriv.2 ⟨fun t => (hd t).differentiableAt, ?_⟩
    rw [funext fun t => (hd t).deriv]; exact hhc
  have hΦ0 : ∀ t, s ^ 2 ≤ t → Φ t = 0 := fun t ht => by
    simp only [hΦ]
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun x hx => ?_,
      intervalIntegral.integral_zero]
    rw [uIcc_of_le ht] at hx
    exact h_big x (by nlinarith [hx.1])
  have hΦnn : ∀ t, 0 ≤ Φ t := fun t => by
    rcases le_total t (s ^ 2) with ht | ht
    · simp only [hΦ]
      rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_nonneg ht fun x _ => neg_nonneg.2 (hnonpos x)
    · rw [hΦ0 t ht]
  have hth : ∀ t, t * h t = q t := fun t => by
    rcases eq_or_ne t 0 with rfl | ht
    · have h1 : q 0 = 0 := by
        simp only [hq, zero_div, sub_self]
      rw [zero_mul, h1]
    · simp only [hh]; field_simp
  have hder : ∀ t, h t + t * deriv h t = (rden s t - rden δ t) / 4 := fun t => by
    have h1 : HasDerivAt (fun t => t * h t) (1 * h t + t * deriv h t) t :=
      (hasDerivAt_id t).mul (hhc.differentiable (by simp) t).hasDerivAt
    have h2 : HasDerivAt q ((rden s t - rden δ t) / 4) t := by
      have ha := (hasDerivAt_bstep (t / s ^ 2)).comp t ((hasDerivAt_id t).div_const (s ^ 2))
      have hb := (hasDerivAt_bstep (t / δ ^ 2)).comp t ((hasDerivAt_id t).div_const (δ ^ 2))
      have := (ha.sub hb).div_const 4
      rw [mul_one_div, mul_one_div] at this
      exact this
    rw [funext hth] at h1
    have h3 := h2.unique h1
    rw [one_mul] at h3
    exact h3.symm
  set N : ℂ → ℝ := fun z => ‖z - w‖ ^ 2 with hN
  have hNc : ContDiff ℝ ∞ N := (contDiff_id.sub contDiff_const).norm_sq ℝ
  have hNd : ∀ z, HasFDerivAt N ((2 : ℝ) • (innerSL ℝ (z - w))) z := fun z => by
    have := ((hasFDerivAt_id z).sub_const w).norm_sq
    refine this.congr_fderiv ?_
    ext u
    simp [two_smul, two_mul]
  set φ : ℂ → ℝ := fun z => Φ (N z) with hφ
  have hφc : ContDiff ℝ ∞ φ := hΦc.comp hNc
  have hd1 : ∀ v : ℂ, dd v φ = fun z => h (N z) * (2 * inner ℝ (z - w) v) := fun v => by
    funext z
    have := (hd (N z)).comp_hasFDerivAt z (hNd z)
    simp only [dd]
    rw [show φ = Φ ∘ N from rfl, this.fderiv]
    rfl
  have hd2 : ∀ v z : ℂ, dd v (dd v φ) z
      = deriv h (N z) * (2 * inner ℝ (z - w) v) ^ 2 + h (N z) * (2 * ‖v‖ ^ 2) := fun v z => by
    have h1 : HasFDerivAt (fun z => h (N z))
        (deriv h (N z) • ((2 : ℝ) • (innerSL ℝ (z - w)))) z :=
      (hhc.differentiable (by simp) (N z)).hasDerivAt.comp_hasFDerivAt z (hNd z)
    have h2 : HasFDerivAt (fun z : ℂ => 2 * inner ℝ (z - w) v)
        ((2 : ℝ) • (innerSL ℝ v)) z := by
      have e : (fun z : ℂ => 2 * inner ℝ (z - w) v) = fun z => 2 * (innerSL ℝ v z - innerSL ℝ v w) := by
        funext z
        rw [innerSL_apply_apply, innerSL_apply_apply, inner_sub_left, real_inner_comm v z,
          real_inner_comm v w]
      rw [e]
      exact ((innerSL ℝ v).hasFDerivAt.sub_const _).const_mul 2
    have h3 := (h1.mul h2).fderiv
    rw [hd1 v]
    simp only [dd]
    rw [show (fun z => h (N z) * (2 * inner ℝ (z - w) v))
      = (fun z => h (N z)) * fun z : ℂ => 2 * inner ℝ (z - w) v from rfl, h3]
    simp only [add_apply, ContinuousLinearMap.coe_smul', Pi.smul_apply, innerSL_apply_apply,
      smul_eq_mul, real_inner_self_eq_norm_sq]
    ring
  refine ⟨φ, hφc, fun z => hΦnn _, fun z hz => hΦ0 _ (pow_le_pow_left₀ hs.le hz 2), fun z => ?_⟩
  have e1 : inner ℝ (z - w) (1 : ℂ) = (z - w).re := by simp [Complex.inner]
  have eI : inner ℝ (z - w) Complex.I = (z - w).im := by
    simp [Complex.inner, Complex.mul_re]
    ring
  have en : N z = (z - w).re ^ 2 + (z - w).im ^ 2 := by
    simp only [hN]
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have h4 := hder (N z)
  rw [hd2, hd2, e1, eI, norm_one, Complex.norm_I]
  change _ = rden s (N z) - rden δ (N z)
  have : (2 * (z - w).re) ^ 2 + (2 * (z - w).im) ^ 2 = 4 * N z := by rw [en]; ring
  linear_combination (4 : ℝ) * h4 + deriv h (N z) * this

end IGBlueprint.Lib.WallTools
