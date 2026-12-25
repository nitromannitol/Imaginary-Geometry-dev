import MoT.S03F3Def

/-!
# F3, part D: polar coordinates, and the decay in the frequency

`coef_le`: the pairing of `a(log |z|) e_n(arg z)` with a test is `O(n^{-2})` times the integral of `|a|` on a disk.
`decay`: `∫_{|w| < R} e^{-m |log |w| - x|} dw ≤ 4 π R²/m`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical ContDiff

namespace MoT.S03F3
/-! ## Polar coordinates -/

/-- The point `r e^{iy}`. -/
def pt (r y : ℝ) : ℂ := (r : ℂ) * (Real.cos y + Real.sin y * Complex.I)

theorem contDiff_pt : ContDiff ℝ ω fun p : ℝ × ℝ => pt p.1 p.2 := by
  unfold pt
  refine (Complex.ofRealCLM.contDiff.comp contDiff_fst).mul
    ((Complex.ofRealCLM.contDiff.comp (Real.contDiff_cos.comp contDiff_snd)).add
      ((Complex.ofRealCLM.contDiff.comp (Real.contDiff_sin.comp contDiff_snd)).mul contDiff_const))

theorem continuous_pt : Continuous fun p : ℝ × ℝ => pt p.1 p.2 := contDiff_pt.continuous

theorem norm_pt {r : ℝ} (hr : 0 ≤ r) (y : ℝ) : ‖pt r y‖ = r := by
  have := Complex.norm_polarCoord_symm (r, y)
  rw [Complex.polarCoord_symm_apply, abs_of_nonneg hr] at this
  exact this

theorem arg_pt {r : ℝ} (hr : 0 < r) {y : ℝ} (hy : y ∈ Ioo (-π) π) : (pt r y).arg = y := by
  unfold pt; push_cast
  exact Complex.arg_mul_cos_add_sin_mul_I hr ⟨hy.1, hy.2.le⟩

/-- The angular part of the polar measure. -/
abbrev angM : Measure ℝ := volume.restrict (Ioo (-π) π)
abbrev radM : Measure ℝ := volume.restrict (Ioi 0)

theorem polar_meas : (volume : Measure (ℝ × ℝ)).restrict polarCoord.target = radM.prod angM := by
  rw [polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict]

theorem polar_lint {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z = ∫⁻ r, ENNReal.ofReal r * ∫⁻ y, f (pt r y) ∂angM ∂radM := by
  have hm : Measurable fun p : ℝ × ℝ => f (pt p.1 p.2) := hf.comp continuous_pt.measurable
  rw [← Complex.lintegral_comp_polarCoord_symm, polar_meas]
  have hm2 : Measurable fun p : ℝ × ℝ => ENNReal.ofReal p.1 * f (pt p.1 p.2) :=
    measurable_fst.ennreal_ofReal.mul hm
  have e : (fun p : ℝ × ℝ => ENNReal.ofReal p.1 • f (Complex.polarCoord.symm p)) =
      fun p => ENNReal.ofReal p.1 * f (pt p.1 p.2) := by
    funext p; rw [Complex.polarCoord_symm_apply]; rfl
  rw [e, lintegral_prod _ hm2.aemeasurable]
  refine lintegral_congr fun r => ?_
  have h1 : Measurable fun y : ℝ => f (pt r y) := hm.comp measurable_prodMk_left
  exact lintegral_const_mul (ENNReal.ofReal r) h1

theorem polar_integrable {F : ℂ → ℝ} (hm : Measurable F) (hF : Integrable F) :
    Integrable (fun p : ℝ × ℝ => p.1 * F (pt p.1 p.2)) (radM.prod angM) := by
  have hm' : Measurable fun p : ℝ × ℝ => F (pt p.1 p.2) := hm.comp continuous_pt.measurable
  refine ⟨(measurable_fst.mul hm').aestronglyMeasurable, ?_⟩
  have h := hF.2
  unfold HasFiniteIntegral at h ⊢
  rw [← Complex.lintegral_comp_polarCoord_symm, polar_meas] at h
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) h
  rw [← polar_meas]
  refine (ae_restrict_iff' polarCoord.open_target.measurableSet).2 (Eventually.of_forall fun p hp => ?_)
  have hp1 : (0 : ℝ) < p.1 := (polarCoord_target ▸ hp).1
  rw [Complex.polarCoord_symm_apply, enorm_mul, Real.enorm_eq_ofReal hp1.le]
  rfl

theorem polar_int {F : ℂ → ℝ} (hm : Measurable F) (hF : Integrable F) :
    ∫ z, F z = ∫ r, r * ∫ y, F (pt r y) ∂angM ∂radM := by
  rw [← Complex.integral_comp_polarCoord_symm, polar_meas]
  have h := polar_integrable hm hF
  have e : (fun p : ℝ × ℝ => p.1 • F (Complex.polarCoord.symm p)) = fun p => p.1 * F (pt p.1 p.2) := by
    funext p; rw [Complex.polarCoord_symm_apply]; rfl
  rw [e, integral_prod _ h]
  exact integral_congr_ae (Eventually.of_forall fun r => integral_const_mul _ _)

theorem ae_ang : ∀ᵐ y ∂angM, y ∈ Ioo (-π) π := ae_restrict_mem measurableSet_Ioo
theorem ae_rad : ∀ᵐ r ∂radM, 0 < r := ae_restrict_mem measurableSet_Ioi

theorem int_ang (f : ℝ → ℝ) : ∫ y, f y ∂angM = ∫ y in (-π)..π, f y := by
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), integral_Ioc_eq_integral_Ioo]

theorem measurable_ang (i : ℕ × Bool) : Measurable (ang i) := by
  unfold ang; split_ifs <;> fun_prop

theorem continuous_ang (i : ℕ × Bool) : Continuous (ang i) := by
  unfold ang; split_ifs <;> fun_prop

theorem abs_ang_le (i : ℕ × Bool) (y : ℝ) : |ang i y| ≤ 1 := by
  unfold ang; split_ifs
  · exact Real.abs_cos_le_one _
  · exact Real.abs_sin_le_one _

theorem measurable_logn : Measurable fun z : ℂ => Real.log ‖z‖ := Real.measurable_log.comp measurable_norm

theorem measurable_path (a : C(ℝ, ℝ)) : Measurable fun z : ℂ => a (Real.log ‖z‖) :=
  a.continuous.measurable.comp measurable_logn

/-! ## Integration by parts -/

theorem by_parts {a b m : ℝ} (hab : a ≤ b) (hm : 0 < m) {e E F χ χ1 χ2 : ℝ → ℝ}
    (hE : ∀ y, HasDerivAt E (e y) y) (hF : ∀ y, HasDerivAt F (E y) y) (he : Continuous e)
    (h1 : ∀ y, HasDerivAt χ (χ1 y) y) (h2 : ∀ y, HasDerivAt χ1 (χ2 y) y) (hc : Continuous χ2)
    (hb : ∀ y, |F y| ≤ 1 / m ^ 2) (h0 : χ b * E b = χ a * E a) {N M : ℝ} (hN : ∀ y ∈ Icc a b, |χ1 y| ≤ N)
    (hM : ∀ y ∈ Icc a b, |χ2 y| ≤ M) : |∫ y in a..b, χ y * e y| ≤ (2 * N + (b - a) * M) / m ^ 2 := by
  have cE : Continuous E := continuous_iff_continuousAt.2 fun y => (hE y).continuousAt
  have c1 : Continuous χ1 := continuous_iff_continuousAt.2 fun y => (h2 y).continuousAt
  have i1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := a) (b := b) (u := χ) (v := E)
    (fun y _ => h1 y) (fun y _ => hE y) (c1.intervalIntegrable _ _) (he.intervalIntegrable _ _)
  have i2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := a) (b := b) (u := χ1) (v := F)
    (fun y _ => h2 y) (fun y _ => hF y) (hc.intervalIntegrable _ _) (cE.intervalIntegrable _ _)
  rw [i1, h0, sub_self, zero_sub, i2, abs_neg]
  have ha : a ∈ Icc a b := left_mem_Icc.2 hab
  have hb' : b ∈ Icc a b := right_mem_Icc.2 hab
  have q : 0 < 1 / m ^ 2 := by positivity
  have hN0 : 0 ≤ N := (abs_nonneg _).trans (hN a ha)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM a ha)
  have t1 : |χ1 b * F b| ≤ N * (1 / m ^ 2) := by
    rw [abs_mul]; exact mul_le_mul (hN b hb') (hb b) (abs_nonneg _) hN0
  have t2 : |χ1 a * F a| ≤ N * (1 / m ^ 2) := by
    rw [abs_mul]; exact mul_le_mul (hN a ha) (hb a) (abs_nonneg _) hN0
  have t3 : |∫ y in a..b, χ2 y * F y| ≤ M * (1 / m ^ 2) * |b - a| := by
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le_const (f := fun y => χ2 y * F y) fun y hy => ?_
    rw [uIoc_of_le hab] at hy
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hM y ⟨hy.1.le, hy.2⟩) (hb y) (abs_nonneg _) hM0
  rw [abs_of_nonneg (sub_nonneg.2 hab)] at t3
  have t4 := abs_sub (χ1 b * F b - χ1 a * F a) (∫ y in a..b, χ2 y * F y)
  have t5 := abs_sub (χ1 b * F b) (χ1 a * F a)
  refine (t4.trans (add_le_add (t5.trans (add_le_add t1 t2)) t3)).trans (le_of_eq ?_)
  field_simp; ring

/-- First and second primitives of `ang i`. -/
def ang1 (i : ℕ × Bool) (y : ℝ) : ℝ :=
  if i.2 then Real.sin (((i.1 : ℝ) + 1) * y) / ((i.1 : ℝ) + 1) else -Real.cos (((i.1 : ℝ) + 1) * y) / ((i.1 : ℝ) + 1)
def ang2 (i : ℕ × Bool) (y : ℝ) : ℝ := -ang i y / ((i.1 : ℝ) + 1) ^ 2

theorem hasDeriv_ang1 (i : ℕ × Bool) (y : ℝ) : HasDerivAt (ang1 i) (ang i y) y := by
  have hm : ((i.1 : ℝ) + 1) ≠ 0 := by positivity
  have hl : HasDerivAt (fun y : ℝ => ((i.1 : ℝ) + 1) * y) ((i.1 : ℝ) + 1) y := by
    simpa using (hasDerivAt_id y).const_mul ((i.1 : ℝ) + 1)
  unfold ang1 ang
  split_ifs
  · exact ((hl.sin).div_const ((i.1 : ℝ) + 1)).congr_deriv (by field_simp)
  · exact ((hl.cos.neg).div_const ((i.1 : ℝ) + 1)).congr_deriv (by field_simp)

theorem hasDeriv_ang2 (i : ℕ × Bool) (y : ℝ) : HasDerivAt (ang2 i) (ang1 i y) y := by
  have hm : ((i.1 : ℝ) + 1) ≠ 0 := by positivity
  have hl : HasDerivAt (fun y : ℝ => ((i.1 : ℝ) + 1) * y) ((i.1 : ℝ) + 1) y := by
    simpa using (hasDerivAt_id y).const_mul ((i.1 : ℝ) + 1)
  unfold ang2 ang1 ang
  split_ifs
  · exact ((hl.cos.neg).div_const (((i.1 : ℝ) + 1) ^ 2)).congr_deriv (by field_simp)
  · exact ((hl.sin.neg).div_const (((i.1 : ℝ) + 1) ^ 2)).congr_deriv (by field_simp)

theorem abs_ang2 (i : ℕ × Bool) (y : ℝ) : |ang2 i y| ≤ 1 / ((i.1 : ℝ) + 1) ^ 2 := by
  unfold ang2
  rw [abs_div, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((i.1 : ℝ) + 1) ^ 2)]
  gcongr; exact abs_ang_le i y

theorem ang1_per (i : ℕ × Bool) : ang1 i π = ang1 i (-π) := by
  unfold ang1
  split_ifs
  · have h1 : Real.sin (((i.1 : ℝ) + 1) * π) = 0 := by
      have := Real.sin_nat_mul_pi (i.1 + 1); push_cast at this; exact this
    rw [mul_neg, Real.sin_neg, h1, neg_zero]
  · rw [mul_neg, Real.cos_neg]

/-! ## The coefficients of a test -/

theorem coef_le {φ : ℂ → ℝ} (hφ : ContDiff ℝ 2 φ) {R : ℝ} (h0 : ∀ z, R ≤ ‖z‖ → φ z = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : ℕ × Bool) (a : C(ℝ, ℝ)),
      IntegrableOn (fun z : ℂ => a (Real.log ‖z‖)) (Metric.ball 0 R) →
      |∫ z, a (Real.log ‖z‖) * ang i z.arg * φ z| ≤
        C / ((i.1 : ℝ) + 1) ^ 2 * ∫ z in Metric.ball (0 : ℂ) R, |a (Real.log ‖z‖)| := by
  set Φ : ℝ × ℝ → ℝ := fun p => φ (pt p.1 p.2) with hΦ
  have c0 : ContDiff ℝ 2 Φ := hφ.comp (contDiff_pt.of_le le_top)
  set Φ1 : ℝ × ℝ → ℝ := fun p => fderiv ℝ Φ p (0, 1) with hΦ1
  have c1 : ContDiff ℝ 1 Φ1 := (c0.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  set Φ2 : ℝ × ℝ → ℝ := fun p => fderiv ℝ Φ1 p (0, 1) with hΦ2
  have c2 : Continuous Φ2 := (c1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have line : ∀ r y : ℝ, HasDerivAt (fun y : ℝ => (r, y)) ((0 : ℝ), (1 : ℝ)) y := fun r y =>
    (hasDerivAt_const y r).prodMk (hasDerivAt_id y)
  have d1 : ∀ r y, HasDerivAt (fun y => Φ (r, y)) (Φ1 (r, y)) y := fun r y =>
    ((c0.differentiable two_ne_zero (r, y)).hasFDerivAt).comp_hasDerivAt y (line r y)
  have d2 : ∀ r y, HasDerivAt (fun y => Φ1 (r, y)) (Φ2 (r, y)) y := fun r y =>
    ((c1.differentiable one_ne_zero (r, y)).hasFDerivAt).comp_hasDerivAt y (line r y)
  have hK : IsCompact (Icc 0 R ×ˢ Icc (-π) π) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨N, hN⟩ := hK.exists_bound_of_continuousOn c1.continuous.continuousOn
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn c2.continuousOn
  have hNM : 0 ≤ 2 * |N| + (π - -π) * |M| := by
    have := Real.pi_pos; rw [sub_neg_eq_add]; positivity
  have key : ∀ (i : ℕ × Bool) (r : ℝ), 0 < r → |∫ y, Φ (r, y) * ang i y ∂angM| ≤
      (Iio R).indicator (fun _ => (2 * |N| + (π - -π) * |M|) / ((i.1 : ℝ) + 1) ^ 2) r := by
    intro i r hr
    by_cases hrR : r < R
    · rw [indicator_of_mem (mem_Iio.2 hrR), int_ang]
      refine by_parts (by linarith [Real.pi_pos]) (by positivity) (hasDeriv_ang1 i) (hasDeriv_ang2 i)
        (continuous_ang i) (d1 r) (d2 r) (c2.comp (by fun_prop)) (abs_ang2 i) ?_ ?_ ?_
      · rw [ang1_per i]; congr 1; simp [hΦ, pt]
      · exact fun y hy => (hN (r, y) ⟨⟨hr.le, hrR.le⟩, hy⟩).trans (le_abs_self _)
      · exact fun y hy => (hM (r, y) ⟨⟨hr.le, hrR.le⟩, hy⟩).trans (le_abs_self _)
    · rw [indicator_of_notMem (by simpa using hrR)]
      have : ∀ y, Φ (r, y) = 0 := fun y => h0 _ (by rw [norm_pt hr.le]; exact not_lt.1 hrR)
      simp [this]
  have hpi := Real.pi_pos
  refine ⟨(2 * |N| + (π - -π) * |M|) / (2 * π), div_nonneg hNM (by positivity), fun i a ha => ?_⟩
  have mA := measurable_path a
  have hB : MeasurableSet (Metric.ball (0 : ℂ) R) := Metric.isOpen_ball.measurableSet
  have mg : Measurable fun z : ℂ => ang i z.arg * φ z :=
    ((measurable_ang i).comp Complex.measurable_arg).mul hφ.continuous.measurable
  obtain ⟨B, hBd⟩ : ∃ B, ∀ z, ‖φ z‖ ≤ B := by
    obtain ⟨B, hB'⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn hφ.continuous.continuousOn
    refine ⟨max B 0, fun z => ?_⟩
    by_cases hz : ‖z‖ ≤ R
    · exact (hB' z (mem_closedBall_zero_iff.2 hz)).trans (le_max_left _ _)
    · rw [h0 z (not_le.1 hz).le, norm_zero]; exact le_max_right _ _
  have iF : Integrable fun z : ℂ => a (Real.log ‖z‖) * ang i z.arg * φ z := by
    have h1 : Integrable fun z : ℂ => (Metric.ball (0 : ℂ) R).indicator (fun z => a (Real.log ‖z‖)) z *
        (ang i z.arg * φ z) := by
      refine ((integrable_indicator_iff hB).2 ha).mul_bdd (c := B) mg.aestronglyMeasurable
        (Eventually.of_forall fun z => ?_)
      rw [norm_mul]
      calc _ ≤ 1 * ‖φ z‖ := mul_le_mul_of_nonneg_right (abs_ang_le _ _) (norm_nonneg _)
        _ ≤ B := by rw [one_mul]; exact hBd z
    refine h1.congr (Eventually.of_forall fun z => ?_)
    dsimp only
    by_cases hz : z ∈ Metric.ball (0 : ℂ) R
    · rw [indicator_of_mem hz]; ring
    · rw [h0 z (by simpa using hz)]; ring
  have iA : Integrable ((Metric.ball (0 : ℂ) R).indicator fun z => |a (Real.log ‖z‖)|) :=
    (integrable_indicator_iff hB).2 ha.abs
  have mA' : Measurable ((Metric.ball (0 : ℂ) R).indicator fun z => |a (Real.log ‖z‖)|) := mA.abs.indicator hB
  have mF : Measurable fun z : ℂ => a (Real.log ‖z‖) * ang i z.arg * φ z :=
    (mA.mul ((measurable_ang i).comp Complex.measurable_arg)).mul hφ.continuous.measurable
  rw [polar_int mF iF,
    ← integral_indicator hB, polar_int mA' iA, ← integral_const_mul]
  have hp := (polar_integrable mA' iA).integral_prod_left.const_mul
    ((2 * |N| + (π - -π) * |M|) / (2 * π) / ((i.1 : ℝ) + 1) ^ 2)
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hp.congr ?_) ?_
  · exact Eventually.of_forall fun r => by dsimp only; rw [integral_const_mul]
  · filter_upwards [ae_rad] with r hr
    have e1 : ∫ y, a (Real.log ‖pt r y‖) * ang i (pt r y).arg * φ (pt r y) ∂angM =
        a (Real.log r) * ∫ y, Φ (r, y) * ang i y ∂angM := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [ae_ang] with y hy
      rw [norm_pt hr.le, arg_pt hr hy]; simp only [hΦ]; ring
    have e2 : ∫ y, (Metric.ball (0 : ℂ) R).indicator (fun z => |a (Real.log ‖z‖)|) (pt r y) ∂angM =
        2 * π * (Iio R).indicator (fun r => |a (Real.log r)|) r := by
      have : ∀ y, (Metric.ball (0 : ℂ) R).indicator (fun z => |a (Real.log ‖z‖)|) (pt r y) =
          (Iio R).indicator (fun r => |a (Real.log r)|) r := fun y => by
        by_cases hrR : r < R
        · rw [indicator_of_mem (by simpa [norm_pt hr.le] using hrR), indicator_of_mem (mem_Iio.2 hrR), norm_pt hr.le]
        · rw [indicator_of_notMem (by simpa [norm_pt hr.le] using hrR), indicator_of_notMem (by simpa using hrR)]
      simp only [this]
      rw [integral_const, smul_eq_mul]
      congr 1
      simp [Measure.real]
      rw [ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]; ring
    rw [e1, e2, norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hr]
    have k := key i r hr
    by_cases hrR : r < R
    · rw [indicator_of_mem (mem_Iio.2 hrR)] at k ⊢
      calc r * (|a (Real.log r)| * |∫ y, Φ (r, y) * ang i y ∂angM|) ≤
          r * (|a (Real.log r)| * ((2 * |N| + (π - -π) * |M|) / ((i.1 : ℝ) + 1) ^ 2)) := by gcongr
        _ = _ := by have := Real.pi_pos; field_simp
    · rw [indicator_of_notMem (by simpa using hrR)] at k ⊢
      rw [abs_nonpos_iff.1 k]; simp

/-! ## Decay of the covariances -/

theorem exp_abs_lint {m : ℝ} (hm : 0 < m) (x : ℝ) :
    ∫⁻ t, ENNReal.ofReal (Real.exp (-(m * |t - x|))) ≤ ENNReal.ofReal (2 / m) := by
  rw [lintegral_sub_right_eq_self (fun t => ENNReal.ofReal (Real.exp (-(m * |t|)))) x,
    ← lintegral_add_compl _ (measurableSet_Ioi (a := (0 : ℝ))), compl_Ioi]
  have h1 : ∫⁻ t in Ioi 0, ENNReal.ofReal (Real.exp (-(m * |t|))) = ENNReal.ofReal (1 / m) := by
    rw [setLIntegral_congr_fun measurableSet_Ioi (g := fun t => ENNReal.ofReal (Real.exp (-m * t)))
      fun t ht => by simp only [abs_of_pos (mem_Ioi.1 ht), neg_mul],
      ← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Ioi (by linarith) 0)
        (Eventually.of_forall fun _ => (Real.exp_pos _).le), integral_exp_mul_Ioi (by linarith)]
    simp
  have h2 : ∫⁻ t in Iic 0, ENNReal.ofReal (Real.exp (-(m * |t|))) = ENNReal.ofReal (1 / m) := by
    rw [setLIntegral_congr_fun measurableSet_Iic (g := fun t => ENNReal.ofReal (Real.exp (m * t)))
      fun t ht => by simp only [abs_of_nonpos (mem_Iic.1 ht), mul_neg, neg_neg],
      ← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Iic hm 0)
        (Eventually.of_forall fun _ => (Real.exp_pos _).le), integral_exp_mul_Iic hm]
    simp
  rw [h1, h2, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

theorem decay_lint {R : ℝ} (hR : 0 < R) {m : ℝ} (hm : 0 < m) (x : ℝ) :
    ∫⁻ z in Metric.ball (0 : ℂ) R, ENNReal.ofReal (Real.exp (-(m * |Real.log ‖z‖ - x|))) ≤
      ENNReal.ofReal (4 * π * R ^ 2 / m) := by
  have hB : MeasurableSet (Metric.ball (0 : ℂ) R) := Metric.isOpen_ball.measurableSet
  have mf : Measurable fun z : ℂ => ENNReal.ofReal (Real.exp (-(m * |Real.log ‖z‖ - x|))) :=
    (Real.measurable_exp.comp ((((measurable_logn).sub_const x).abs.const_mul m).neg)).ennreal_ofReal
  rw [← lintegral_indicator hB, polar_lint (mf.indicator hB)]
  set g : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal (2 * π * R ^ 2) *
    (ENNReal.ofReal (r⁻¹) * ENNReal.ofReal (Real.exp (-(m * |Real.log r - x|)))) with hg
  have h1 : ∫⁻ r, ENNReal.ofReal r * ∫⁻ y, (Metric.ball (0 : ℂ) R).indicator (fun z =>
      ENNReal.ofReal (Real.exp (-(m * |Real.log ‖z‖ - x|)))) (pt r y) ∂angM ∂radM ≤ ∫⁻ r, g r ∂radM := by
    refine lintegral_mono_ae ?_
    filter_upwards [ae_rad] with r hr
    by_cases hrR : r < R
    · have : ∀ y, (Metric.ball (0 : ℂ) R).indicator (fun z =>
          ENNReal.ofReal (Real.exp (-(m * |Real.log ‖z‖ - x|)))) (pt r y) =
          ENNReal.ofReal (Real.exp (-(m * |Real.log r - x|))) := fun y => by
        rw [indicator_of_mem (by simpa [norm_pt hr.le] using hrR), norm_pt hr.le]
      simp only [this]
      simp only [hg]
      rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul hr.le, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by have := Real.pi_pos; positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have e : 2 * π * R ^ 2 * (r⁻¹ * Real.exp (-(m * |Real.log r - x|))) =
        (R ^ 2 * r⁻¹) * (Real.exp (-(m * |Real.log r - x|)) * (π - -π)) := by ring
      rw [e]
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (Real.exp_pos _).le (by linarith [Real.pi_pos]))
      rw [← div_eq_mul_inv, le_div_iff₀ hr]; nlinarith
    · have : ∀ y, (Metric.ball (0 : ℂ) R).indicator (fun z =>
          ENNReal.ofReal (Real.exp (-(m * |Real.log ‖z‖ - x|)))) (pt r y) = 0 := fun y =>
        indicator_of_notMem (by simpa [norm_pt hr.le] using hrR) _
      simp [this]
  refine h1.trans ?_
  have mg : Measurable fun r : ℝ => ENNReal.ofReal (r⁻¹) * ENNReal.ofReal (Real.exp (-(m * |Real.log r - x|))) :=
    measurable_inv.ennreal_ofReal.mul
      (Real.measurable_exp.comp (((Real.measurable_log.sub_const x).abs.const_mul m).neg)).ennreal_ofReal
  rw [hg, lintegral_const_mul _ mg]
  have h2 : ∫⁻ r, ENNReal.ofReal (r⁻¹) * ENNReal.ofReal (Real.exp (-(m * |Real.log r - x|))) ∂radM =
      ∫⁻ t, ENNReal.ofReal (Real.exp (-(m * |t - x|))) := by
    have := lintegral_image_eq_lintegral_abs_deriv_mul (s := univ) (f := Real.exp) (f' := Real.exp)
      MeasurableSet.univ (fun t _ => (Real.hasDerivAt_exp t).hasDerivWithinAt) Real.exp_injective.injOn
      (fun r => ENNReal.ofReal (r⁻¹) * ENNReal.ofReal (Real.exp (-(m * |Real.log r - x|))))
    rw [image_univ, Real.range_exp, setLIntegral_univ] at this
    rw [this]
    refine lintegral_congr fun t => ?_
    rw [abs_of_pos (Real.exp_pos t), Real.log_exp, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos t).le,
      mul_inv_cancel₀ (Real.exp_pos t).ne', ENNReal.ofReal_one, one_mul]
  rw [h2]
  refine (mul_le_mul_right (exp_abs_lint hm x) _).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul (by have := Real.pi_pos; positivity)]
  congr 1; ring

theorem decay {R : ℝ} (hR : 0 < R) {m : ℝ} (hm : 0 < m) (x : ℝ) :
    IntegrableOn (fun z : ℂ => Real.exp (-(m * |Real.log ‖z‖ - x|))) (Metric.ball 0 R) ∧
    ∫ z in Metric.ball (0 : ℂ) R, Real.exp (-(m * |Real.log ‖z‖ - x|)) ≤ 4 * π * R ^ 2 / m := by
  have mf : Measurable fun z : ℂ => Real.exp (-(m * |Real.log ‖z‖ - x|)) :=
    Real.measurable_exp.comp ((((measurable_logn).sub_const x).abs.const_mul m).neg)
  have h := decay_lint hR hm x
  refine ⟨⟨mf.aestronglyMeasurable, ?_⟩, ?_⟩
  · unfold HasFiniteIntegral
    simp only [Real.enorm_eq_ofReal (Real.exp_pos _).le]
    exact lt_of_le_of_lt h ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => (Real.exp_pos _).le)
      mf.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (by have := Real.pi_pos; positivity) h

end MoT.S03F3
