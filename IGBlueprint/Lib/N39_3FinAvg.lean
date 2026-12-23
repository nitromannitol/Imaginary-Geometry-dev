import IGBlueprint.Lib.N39_3FinHit
import IGBlueprint.Lib.N25_2Dual
import IGBlueprint.Lib.N25_2Bump

/-!
# Node 39.3: averages over small balls

`avg u y s` is the average of `u` around `y` at scale `s` (with the radial profile `prof 1`). `avg_scale`: the change between two
scales is at most the logarithm of their quotient times the energy. `avg_far`: an average is bounded by the energy, if `u` vanishes near
a shifted ball.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal Real

namespace IGBlueprint.Lib.N39_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N25_2 (prof continuous_prof prof_eq_zero prof_nonneg hasCompactSupport_prof integral_sq_translate_le
  integrable_norm_fderiv_sq)

/-- The average at scale `s`. -/
def avg (u : ℂ → ℝ) (y : ℂ) (s : ℝ) : ℝ := ∫ w : ℂ, u (y + s • w) * prof 1 w

/-- The square norm of the profile. -/
def pnorm : ℝ := ∫ w : ℂ, prof 1 w ^ 2

theorem pnorm_nonneg : 0 ≤ pnorm := integral_nonneg fun _ => sq_nonneg _

theorem prof_sq_int : Integrable fun w : ℂ => prof 1 w ^ 2 := by
  refine ((continuous_prof 1).pow 2).integrable_of_hasCompactSupport ((hasCompactSupport_prof one_pos).mono fun x hx h => hx ?_)
  change prof 1 x ^ 2 = 0
  rw [h, zero_pow two_ne_zero]

/-- Cauchy-Schwarz against the profile, for the scaled function. -/
theorem prof_cs {F : ℂ → ℝ} (hF : Continuous F) (hF0 : ∀ z, 0 ≤ F z) {E : ℝ} (hE0 : 0 ≤ E) (hi : Integrable fun z => F z ^ 2)
    (hE : ∫ z, F z ^ 2 ≤ E) (y : ℂ) {s : ℝ} (hs : 0 < s) :
    ∫⁻ w, ENNReal.ofReal (F (y + s • w) * prof 1 w) ≤ ENNReal.ofReal (s⁻¹ * √(E * pnorm)) := by
  have h1 : ∀ w, ENNReal.ofReal (F (y + s • w) * prof 1 w) = ENNReal.ofReal (F (y + s • w)) * ENNReal.ofReal (prof 1 w) := fun w =>
    ENNReal.ofReal_mul (hF0 _)
  simp only [h1]
  have hc : Continuous fun w : ℂ => F (y + s • w) := by fun_prop
  refine (ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two (hc.measurable.ennreal_ofReal.aemeasurable)
    ((continuous_prof 1).measurable.ennreal_ofReal.aemeasurable)).trans ?_
  have hi2 : Integrable fun w : ℂ => F (y + s • w) ^ 2 := by
    have := (hi.comp_add_left y).comp_smul hs.ne'
    exact this
  have e1 : ∫⁻ w, ENNReal.ofReal (F (y + s • w)) ^ (2 : ℝ) = ENNReal.ofReal (s⁻¹ ^ 2 * ∫ z, F z ^ 2) := by
    have h2 : ∀ w, ENNReal.ofReal (F (y + s • w)) ^ (2 : ℝ) = ENNReal.ofReal (F (y + s • w) ^ 2) := fun w => by
      rw [ENNReal.rpow_two, ENNReal.ofReal_pow (hF0 _)]
    simp only [h2]
    rw [← ofReal_integral_eq_lintegral_ofReal hi2 (.of_forall fun _ => sq_nonneg _)]
    congr 1
    rw [Measure.integral_comp_smul volume (fun w => F (y + w) ^ 2) s, integral_add_left_eq_self (fun w => F w ^ 2) y,
      Complex.finrank_real_complex, abs_of_pos (by positivity), smul_eq_mul, inv_pow]
  have e2 : ∫⁻ w, ENNReal.ofReal (prof 1 w) ^ (2 : ℝ) = ENNReal.ofReal pnorm := by
    have h2 : ∀ w, ENNReal.ofReal (prof 1 w) ^ (2 : ℝ) = ENNReal.ofReal (prof 1 w ^ 2) := fun w => by
      rw [ENNReal.rpow_two, ENNReal.ofReal_pow (prof_nonneg _ _)]
    simp only [h2]
    rw [← ofReal_integral_eq_lintegral_ofReal prof_sq_int (.of_forall fun _ => sq_nonneg _)]
    rfl
  rw [e1, e2, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ENNReal.ofReal_rpow_of_nonneg pnorm_nonneg (by norm_num),
    ← ENNReal.ofReal_mul (by positivity), ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by positivity), Real.sqrt_mul hE0]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [mul_assoc]
  gcongr

/-- **The change of the scale.** -/
theorem avg_scale {u : ℂ → ℝ} (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u) (y : ℂ) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    |avg u y R - avg u y r| ≤ Real.log (R / r) * √((∫ z, ‖fderiv ℝ u z‖ ^ 2) * pnorm) := by
  have hD : Continuous (fderiv ℝ u) := hu.continuous_fderiv one_ne_zero
  have hint : ∀ s : ℝ, Integrable fun w : ℂ => u (y + s • w) * prof 1 w := fun s =>
    ((hu.continuous.comp (by fun_prop)).mul (continuous_prof 1)).integrable_of_hasCompactSupport (hasCompactSupport_prof one_pos).mul_left
  have hpt : ∀ w : ℂ, ENNReal.ofReal |(u (y + R • w) - u (y + r • w)) * prof 1 w| ≤
      ∫⁻ s in Ioc r R, ENNReal.ofReal (‖fderiv ℝ u (y + s • w)‖ * prof 1 w) := by
    intro w
    by_cases hw : 1 ≤ ‖w‖
    · simp [prof_eq_zero one_pos hw]
    push Not at hw
    have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => u (y + s • w)) (fderiv ℝ u (y + s • w) w) s := by
      intro s
      have hγ : HasDerivAt (fun s : ℝ => y + s • w) w s := by
        simpa using ((hasDerivAt_id s).smul_const w).const_add y
      exact ((hu.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt s hγ
    have hcont : Continuous fun s : ℝ => fderiv ℝ u (y + s • w) w := (hD.comp (by fun_prop)).clm_apply continuous_const
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s) (hcont.intervalIntegrable _ _),
      intervalIntegral.integral_of_le hrR, ← integral_mul_const, ← Real.norm_eq_abs, ofReal_norm]
    refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun s => ?_)
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [norm_mul, Real.norm_of_nonneg (prof_nonneg 1 w)]
    refine mul_le_mul_of_nonneg_right ?_ (prof_nonneg 1 w)
    exact ((fderiv ℝ u (y + s • w)).le_opNorm w).trans (mul_le_of_le_one_right (norm_nonneg _) hw.le)
  have hE0 : 0 ≤ ∫ z, ‖fderiv ℝ u z‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hlog : 0 ≤ Real.log (R / r) := Real.log_nonneg ((one_le_div hr).2 hrR)
  rw [avg, avg, ← integral_sub (hint R) (hint r), ← ENNReal.ofReal_le_ofReal_iff (by positivity)]
  have e1 : ∀ w, u (y + R • w) * prof 1 w - u (y + r • w) * prof 1 w = (u (y + R • w) - u (y + r • w)) * prof 1 w := fun w => by ring
  simp only [e1]
  rw [← Real.norm_eq_abs, ofReal_norm]
  have hmeas : Measurable fun p : ℂ × ℝ => ENNReal.ofReal (‖fderiv ℝ u (y + p.2 • p.1)‖ * prof 1 p.1) := by
    refine Continuous.measurable ?_ |>.ennreal_ofReal
    exact (hD.comp (by fun_prop)).norm.mul ((continuous_prof 1).comp continuous_fst)
  calc ‖∫ w, (u (y + R • w) - u (y + r • w)) * prof 1 w‖ₑ ≤ ∫⁻ w, ‖(u (y + R • w) - u (y + r • w)) * prof 1 w‖ₑ :=
        enorm_integral_le_lintegral_enorm _
    _ ≤ ∫⁻ w, ∫⁻ s in Ioc r R, ENNReal.ofReal (‖fderiv ℝ u (y + s • w)‖ * prof 1 w) := by
        refine lintegral_mono fun w => ?_
        rw [← ofReal_norm, Real.norm_eq_abs]
        exact hpt w
    _ = ∫⁻ s in Ioc r R, ∫⁻ w, ENNReal.ofReal (‖fderiv ℝ u (y + s • w)‖ * prof 1 w) :=
        lintegral_lintegral_swap hmeas.aemeasurable
    _ ≤ ∫⁻ s in Ioc r R, ENNReal.ofReal (s⁻¹ * √((∫ z, ‖fderiv ℝ u z‖ ^ 2) * pnorm)) := by
        refine setLIntegral_mono (by fun_prop) fun s hs => ?_
        exact prof_cs hD.norm (fun _ => norm_nonneg _) hE0 (integrable_norm_fderiv_sq hu hc) le_rfl y (hr.trans hs.1)
    _ = _ := by
        have hi : IntegrableOn (fun s : ℝ => s⁻¹ * √((∫ z, ‖fderiv ℝ u z‖ ^ 2) * pnorm)) (Ioc r R) := by
          refine ((ContinuousOn.mul (continuousOn_inv₀.mono fun s hs => ?_) continuousOn_const).integrableOn_compact
            (isCompact_Icc (a := r) (b := R))).mono_set Ioc_subset_Icc_self
          exact (hr.trans_le hs.1).ne'
        rw [← ofReal_integral_eq_lintegral_ofReal hi ((ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun s hs => by
          have : 0 < s := hr.trans hs.1
          change 0 ≤ s⁻¹ * _
          positivity)), integral_mul_const, ← intervalIntegral.integral_of_le hrR, integral_inv_of_pos hr (hr.trans_le hrR)]

/-- **An average near a zero region.** -/
theorem avg_far {u : ℂ → ℝ} (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u) (y a : ℂ) {s : ℝ} (hs : 0 < s)
    (h0 : ∀ z ∈ ball (y + a) s, u z = 0) :
    |avg u y s| ≤ s⁻¹ * √(‖a‖ ^ 2 * (∫ z, ‖fderiv ℝ u z‖ ^ 2) * pnorm) := by
  have hE0 : 0 ≤ ∫ z, ‖fderiv ℝ u z‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have h1 := integral_sq_translate_le hu hc 0 a
  rw [zero_sub, norm_neg] at h1
  have hF : Continuous fun z => |u (z + 0) - u (z + a)| :=
    ((hu.continuous.comp (by fun_prop)).sub (hu.continuous.comp (by fun_prop))).abs
  have hi : Integrable fun z => |u (z + 0) - u (z + a)| ^ 2 := by
    refine (hF.pow 2).integrable_of_hasCompactSupport ?_
    have ha := hc.comp_homeomorph (Homeomorph.addRight 0)
    have hb := hc.comp_homeomorph (Homeomorph.addRight a)
    refine (ha.sub hb).mono fun x hx h => hx ?_
    have h' : u (x + 0) - u (x + a) = 0 := h
    change |u (x + 0) - u (x + a)| ^ 2 = 0
    rw [h', abs_zero, zero_pow two_ne_zero]
  have h2 := prof_cs hF (fun _ => abs_nonneg _) (E := ‖a‖ ^ 2 * ∫ z, ‖fderiv ℝ u z‖ ^ 2) (by positivity) hi (by simpa only [sq_abs] using h1) y hs
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), avg, ← Real.norm_eq_abs, ofReal_norm]
  refine (enorm_integral_le_lintegral_enorm _).trans (le_trans (lintegral_mono fun w => ?_) h2)
  rw [← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [norm_mul, Real.norm_of_nonneg (prof_nonneg 1 w)]
  by_cases hw : 1 ≤ ‖w‖
  · simp [prof_eq_zero one_pos hw]
  push Not at hw
  have h3 : u (y + s • w + a) = 0 := by
    refine h0 _ ?_
    rw [mem_ball, dist_eq_norm, show y + s • w + a - (y + a) = s • w by ring, norm_smul, Real.norm_of_nonneg hs.le]
    exact mul_lt_of_lt_one_right hs hw
  rw [h3, add_zero, sub_zero, Real.norm_eq_abs]

/-- The average is a pairing with the profile at scale `s`. -/
theorem avg_prof (u : ℂ → ℝ) (y : ℂ) {s : ℝ} (hs : 0 < s) : ∫ x, u x * prof s (x - y) = s ^ 2 * avg u y s := by
  rw [avg, ← integral_add_left_eq_self (fun x => u x * prof s (x - y)) y]
  have h1 := Measure.integral_comp_smul volume (fun w : ℂ => u (y + w) * prof s (y + w - y)) s
  have h2 : ∀ w : ℂ, u (y + s • w) * prof s (y + s • w - y) = u (y + s • w) * prof 1 w := fun w => by
    rw [add_sub_cancel_left]
    congr 1
    unfold prof
    rw [inv_smul_smul₀ hs.ne', inv_one, one_smul]
  simp only [h2] at h1
  rw [h1, Complex.finrank_real_complex, abs_of_pos (by positivity), smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

end IGBlueprint.Lib.N39_3Fin
