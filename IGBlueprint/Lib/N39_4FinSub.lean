import IGBlueprint.Lib.N39_3FinCut

/-!
# Node 39.4: averages of squares grow with the scale

`qf` is a radial weight with `∇ ph = - qf ζ ζ` for the cut function `ph`. `nav u y ρ` is the average of `u²` around `y` at scale `ρ` with
this weight. `nav_le`: if `u` pairs with `ph ((· - y) / ρ) u` to at most `E` at all scales between `δ` and `R`, then the average at scale `δ` is at most
the average at scale `R` plus a multiple of `E`. This is the mean value inequality for the square of a harmonic function which vanishes on the obstacle.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal Real

namespace IGBlueprint.Lib.N39_4Fin

open IGBlueprint IGBlueprint.Lib LQGMetric LQGMetric.MarkovZB QuantumZipper QuantumZipper.K3
open IGBlueprint.Lib.N39_3Fin

def gf (t : ℝ) : ℝ := Real.smoothTransition (2 - 4 * t)

theorem gf_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) gf := Real.smoothTransition.contDiff.comp (by fun_prop)

theorem gf_anti : Antitone gf := fun s t h => Real.smoothTransition.monotone (by linarith)

theorem gf_zero {t : ℝ} (h : 1 / 2 ≤ t) : gf t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)

theorem gf_one {t : ℝ} (h : t ≤ 1 / 4) : gf t = 1 := Real.smoothTransition.one_of_one_le (by linarith)

/-- The cut function. -/
def ph (ζ : ℂ) : ℝ := gf (‖ζ‖ ^ 2)

/-- The weight. -/
def qf (ζ : ℂ) : ℝ := -2 * deriv gf (‖ζ‖ ^ 2)

theorem ph_smooth : smooth ph := gf_smooth.comp (contDiff_norm_sq ℝ)

theorem ph_nonneg (ζ : ℂ) : 0 ≤ ph ζ := Real.smoothTransition.nonneg _

theorem ph_le (ζ : ℂ) : ph ζ ≤ 1 := Real.smoothTransition.le_one _

theorem ph_zero {ζ : ℂ} (h : 1 ≤ ‖ζ‖) : ph ζ = 0 := gf_zero (by nlinarith)

theorem deriv_gf_nonpos (t : ℝ) : deriv gf t ≤ 0 := gf_anti.deriv_nonpos

theorem deriv_gf_zero {t : ℝ} (h : 1 / 2 < t) : deriv gf t = 0 := by
  have : gf =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [lt_mem_nhds h] with s hs
    exact gf_zero hs.le
  rw [this.deriv_eq, deriv_const]

theorem qf_nonneg (ζ : ℂ) : 0 ≤ qf ζ := by unfold qf; linarith [deriv_gf_nonpos (‖ζ‖ ^ 2)]

theorem qf_zero {ζ : ℂ} (h : 1 ≤ ‖ζ‖) : qf ζ = 0 := by
  unfold qf; rw [deriv_gf_zero (by nlinarith), mul_zero]

theorem qf_cont : Continuous qf := by
  have h : Continuous (deriv gf) := gf_smooth.continuous_deriv (by simp)
  unfold qf; fun_prop

theorem qf_compact : HasCompactSupport qf := HasCompactSupport.intro (isCompact_closedBall 0 1) fun ζ hζ => qf_zero (by
  rw [mem_closedBall_zero_iff, not_le] at hζ; exact hζ.le)

theorem qf_pos : 0 < ∫ ζ, qf ζ := by
  obtain ⟨t, ht, h⟩ : ∃ t ∈ Ioo (1 / 4 : ℝ) (1 / 2), deriv gf t = (gf (1 / 2) - gf (1 / 4)) / (1 / 2 - 1 / 4) :=
    exists_deriv_eq_slope gf (by norm_num) gf_smooth.continuous.continuousOn (gf_smooth.differentiable (by simp)).differentiableOn
  rw [gf_zero le_rfl, gf_one le_rfl] at h
  have h1 : qf (√t : ℝ) ≠ 0 := by
    unfold qf
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by linarith [ht.1]), h]
    norm_num
  exact qf_cont.integral_pos_of_hasCompactSupport_nonneg_nonzero qf_compact qf_nonneg h1

theorem ph_fderiv (ζ v : ℂ) : fderiv ℝ ph ζ v = -qf ζ * (ζ.re * v.re + ζ.im * v.im) := by
  have h1 : HasFDerivAt (fun ζ : ℂ => ‖ζ‖ ^ 2) (2 • innerSL ℝ ζ) ζ := (hasStrictFDerivAt_norm_sq ζ).hasFDerivAt
  have h2 := ((gf_smooth.differentiable (by simp)) (‖ζ‖ ^ 2)).hasDerivAt.comp_hasFDerivAt ζ h1
  rw [show fderiv ℝ ph ζ = _ from h2.fderiv]
  simp only [qf, smul_apply, innerSL_apply_apply, Complex.inner, smul_eq_mul, nsmul_eq_mul]
  simp [Complex.mul_re]
  ring

/-- The cut function at scale `ρ` around `y`. -/
def phs (y : ℂ) (ρ : ℝ) (z : ℂ) : ℝ := ph ((ρ⁻¹ : ℝ) • (z - y))

theorem phs_smooth (y : ℂ) (ρ : ℝ) : smooth (phs y ρ) := ph_smooth.comp (by fun_prop)

theorem phs_fderiv (y : ℂ) (ρ : ℝ) (z v : ℂ) : fderiv ℝ (phs y ρ) z v = ρ⁻¹ * fderiv ℝ ph ((ρ⁻¹ : ℝ) • (z - y)) v := by
  have h1 : HasFDerivAt (fun z : ℂ => (ρ⁻¹ : ℝ) • (z - y)) ((ρ⁻¹ : ℝ) • ContinuousLinearMap.id ℝ ℂ) z :=
    HasFDerivAt.const_smul (f := fun z : ℂ => z - y) ((hasFDerivAt_id z).sub_const y) ρ⁻¹
  have h2 := (ph_smooth.differentiable (by simp) ((ρ⁻¹ : ℝ) • (z - y))).hasFDerivAt.comp z h1
  rw [show fderiv ℝ (phs y ρ) z = _ from h2.fderiv]
  simp

theorem phs_zero {y : ℂ} {ρ : ℝ} (hρ : 0 < ρ) {z : ℂ} (h : ρ ≤ ‖z - y‖) : phs y ρ z = 0 := by
  refine ph_zero ?_
  rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div, le_div_iff₀ hρ, one_mul]
  exact h

theorem phs_compact (y : ℂ) {ρ : ℝ} (hρ : 0 < ρ) : HasCompactSupport (phs y ρ) :=
  HasCompactSupport.intro (isCompact_closedBall y ρ) fun z hz => phs_zero hρ (by
    rw [mem_closedBall, not_le, dist_eq_norm] at hz; exact hz.le)

theorem phs_tsupport (y : ℂ) {ρ : ℝ} (hρ : 0 < ρ) : tsupport (phs y ρ) ⊆ closedBall y ρ :=
  closure_minimal (fun z hz => by
    by_contra h
    exact hz (phs_zero hρ (by rw [mem_closedBall, not_le, dist_eq_norm] at h; exact h.le))) isClosed_closedBall

/-- The average of `u²`. -/
def nav (u : ℂ → ℝ) (y : ℂ) (ρ : ℝ) : ℝ := ∫ ζ : ℂ, u (y + ρ • ζ) ^ 2 * qf ζ

/-- The growth of the average. -/
theorem nav_deriv {u : ℂ → ℝ} (hu : smooth u) (hc : HasCompactSupport u) (y : ℂ) (ρ : ℝ) :
    HasDerivAt (nav u y) (∫ ζ : ℂ, 2 * u (y + ρ • ζ) * fderiv ℝ u (y + ρ • ζ) ζ * qf ζ) ρ := by
  have hD : Continuous (fderiv ℝ u) := hu.continuous_fderiv (by simp)
  obtain ⟨a, ha⟩ := hc.exists_bound_of_continuous hu.continuous
  obtain ⟨b, hb⟩ := (hc.fderiv ℝ).exists_bound_of_continuous hD
  have hF : ∀ s : ℝ, Continuous fun ζ : ℂ => u (y + s • ζ) ^ 2 * qf ζ := fun s => by
    have := hu.continuous; have := qf_cont; fun_prop
  have hF' : Continuous fun ζ : ℂ => 2 * u (y + ρ • ζ) * fderiv ℝ u (y + ρ • ζ) ζ * qf ζ := by
    have := hu.continuous; have := qf_cont
    exact ((continuous_const.mul (by fun_prop)).mul ((hD.comp (by fun_prop)).clm_apply continuous_id)).mul qf_cont
  have hbi : Integrable fun ζ : ℂ => 2 * |a| * |b| * qf ζ := (qf_cont.integrable_of_hasCompactSupport qf_compact).const_mul _
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun ζ => 2 * |a| * |b| * qf ζ)
    (F' := fun s ζ => 2 * u (y + s • ζ) * fderiv ℝ u (y + s • ζ) ζ * qf ζ) (s := univ) univ_mem
    (.of_forall fun s => (hF s).aestronglyMeasurable) ((hF ρ).integrable_of_hasCompactSupport qf_compact.mul_left)
    hF'.aestronglyMeasurable (.of_forall fun ζ s _ => ?_) hbi (.of_forall fun ζ s _ => ?_)).2
  · by_cases hζ : 1 ≤ ‖ζ‖
    · rw [qf_zero hζ]; simp
    · have h1 : ‖u (y + s • ζ)‖ ≤ |a| := (ha _).trans (le_abs_self _)
      have h2 : ‖fderiv ℝ u (y + s • ζ) ζ‖ ≤ |b| := by
        refine ((fderiv ℝ u (y + s • ζ)).le_opNorm ζ).trans ?_
        calc _ ≤ |b| * 1 := mul_le_mul ((hb _).trans (le_abs_self _)) (not_le.1 hζ).le (norm_nonneg _) (abs_nonneg _)
          _ = _ := mul_one _
      rw [norm_mul, norm_mul, norm_mul, Real.norm_of_nonneg (qf_nonneg ζ), Real.norm_of_nonneg zero_le_two]
      gcongr
      exact qf_nonneg ζ
  · have h1 : HasDerivAt (fun s : ℝ => y + s • ζ) ζ s := by
      simpa using ((hasDerivAt_id s).smul_const ζ).const_add y
    have h2 := ((hu.differentiable (by simp) (y + s • ζ)).hasFDerivAt.comp_hasDerivAt s h1).pow 2
    refine (h2.mul_const (qf ζ)).congr_deriv ?_
    simp

/-- The growth in terms of the pairing. -/
theorem nav_deriv_ge {u : ℂ → ℝ} (hu : smooth u) (hc : HasCompactSupport u) (y : ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    -(2 * ρ⁻¹ * ∫ z, gradInner u (fun z => phs y ρ z * u z) z) ≤ ∫ ζ : ℂ, 2 * u (y + ρ • ζ) * fderiv ℝ u (y + ρ • ζ) ζ * qf ζ := by
  have hD : Continuous (fderiv ℝ u) := hu.continuous_fderiv (by simp)
  have hφ := phs_smooth y ρ
  have hDφ : Continuous (fderiv ℝ (phs y ρ)) := hφ.continuous_fderiv (by simp)
  let G : ℂ → ℝ := fun z => 2 * u z * (fderiv ℝ u z 1 * fderiv ℝ (phs y ρ) z 1 + fderiv ℝ u z Complex.I * fderiv ℝ (phs y ρ) z Complex.I)
  have hGc : Continuous G := by have := hu.continuous; fun_prop
  have hGi : Integrable G := hGc.integrable_of_hasCompactSupport (hc.mono fun x hx h => hx (by
    show 2 * u x * _ = 0
    rw [h]; ring))
  have e1 : ∀ ζ : ℂ, 2 * u (y + ρ • ζ) * fderiv ℝ u (y + ρ • ζ) ζ * qf ζ = -ρ * G (y + ρ • ζ) := by
    intro ζ
    have h1 : fderiv ℝ u (y + ρ • ζ) ζ = ζ.re * fderiv ℝ u (y + ρ • ζ) 1 + ζ.im * fderiv ℝ u (y + ρ • ζ) Complex.I := by
      conv_lhs => rw [show ζ = ζ.re • (1 : ℂ) + ζ.im • Complex.I from by simp]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      simp
    have h2 : (ρ⁻¹ : ℝ) • (y + ρ • ζ - y) = ζ := by rw [add_sub_cancel_left, inv_smul_smul₀ hρ.ne']
    simp only [G, phs_fderiv, h2, ph_fderiv, h1]
    simp
    field_simp
    ring
  have e2 : ∫ ζ : ℂ, G (y + ρ • ζ) = (ρ⁻¹) ^ 2 * ∫ z, G z := by
    have h1 := Measure.integral_comp_smul volume (fun w : ℂ => G (y + w)) ρ
    rw [h1, integral_add_left_eq_self, Complex.finrank_real_complex, abs_of_pos (by positivity), smul_eq_mul, inv_pow]
  have e3 : ∫ z, G z ≤ 2 * ∫ z, gradInner u (fun z => phs y ρ z * u z) z := by
    have hi : Integrable fun z => gradInner u (fun z => phs y ρ z * u z) z := by
      have hD2 : Continuous (fderiv ℝ fun z => phs y ρ z * u z) := (hφ.mul hu).continuous_fderiv (by simp)
      refine Continuous.integrable_of_hasCompactSupport (by unfold gradInner; fun_prop) ((hc.fderiv ℝ).mono fun x hx h => hx ?_)
      simp [gradInner, h]
    rw [← integral_const_mul]
    refine integral_mono hGi (hi.const_mul 2) fun z => ?_
    simp only [G, gradInner, grad_mul hφ hu]
    have := mul_nonneg (ph_nonneg ((ρ⁻¹ : ℝ) • (z - y))) (add_nonneg (sq_nonneg (fderiv ℝ u z 1)) (sq_nonneg (fderiv ℝ u z Complex.I)))
    change 0 ≤ phs y ρ z * _ at this
    nlinarith
  simp only [e1]
  rw [integral_const_mul, e2]
  have h3 := mul_le_mul_of_nonneg_left e3 (inv_nonneg.2 hρ.le)
  have h4 : -ρ * (ρ⁻¹ ^ 2 * ∫ z, G z) = -(ρ⁻¹ * ∫ z, G z) := by field_simp
  rw [h4]
  linarith

/-- **The mean value inequality with an error.** -/
theorem nav_le {u : ℂ → ℝ} (hu : smooth u) (hc : HasCompactSupport u) (y : ℂ) {δ R E : ℝ} (hδ : 0 < δ) (hR : δ ≤ R) (hE0 : 0 ≤ E)
    (hE : ∀ ρ ∈ Icc δ R, ∫ z, gradInner u (fun z => phs y ρ z * u z) z ≤ E) : nav u y δ ≤ nav u y R + 2 * δ⁻¹ * E * (R - δ) := by
  have h1 := (convex_Icc δ R).mul_sub_le_image_sub_of_le_deriv (f := nav u y) (C := -(2 * δ⁻¹ * E))
    (fun ρ _ => (nav_deriv hu hc y ρ).continuousAt.continuousWithinAt)
    (fun ρ _ => (nav_deriv hu hc y ρ).differentiableAt.differentiableWithinAt) (fun ρ hρ => ?_) δ (left_mem_Icc.2 hR) R
    (right_mem_Icc.2 hR) hR
  · linarith
  · rw [interior_Icc] at hρ
    have hρ0 : 0 < ρ := hδ.trans hρ.1
    rw [(nav_deriv hu hc y ρ).deriv]
    refine le_trans ?_ (nav_deriv_ge hu hc y hρ0)
    have h2 := hE ρ ⟨hρ.1.le, hρ.2.le⟩
    have h3 : ρ⁻¹ ≤ δ⁻¹ := inv_anti₀ hδ hρ.1.le
    have h4 : ρ⁻¹ * ∫ z, gradInner u (fun z => phs y ρ z * u z) z ≤ δ⁻¹ * E :=
      (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (mul_le_mul_of_nonneg_right h3 hE0)
    nlinarith

end IGBlueprint.Lib.N39_4Fin
