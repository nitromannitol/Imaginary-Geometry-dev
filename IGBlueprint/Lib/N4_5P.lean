import IGBlueprint.Lib.N4_5O

/-!
# Node 4.5: a cutoff near a point and a Poincaré inequality on circles

`cut` is a smooth step, `bump p b z = cut (‖z - p‖² / b²)` equals one on the closed ball of
radius `b/2` about `p`, vanishes off the ball of radius `b`, and its gradient is at most `2M/b`
and vanishes off the closed annulus `b/2 ≤ ‖z - p‖ ≤ b`. On an annulus whose circles all meet
the zeros of a smooth function `f`, `∫ f² ≤ 4π² b² ∫ ‖Df‖²` (`circle_poincare`).
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Set Topology Real
open scoped ENNReal

namespace IGBlueprint.Lib.N4_5P

/-! ### The smooth step -/

/-- A smooth step: one up to `1/4`, zero from `1` on. -/
def cut (s : ℝ) : ℝ := smoothTransition ((1 - s) * (4 / 3))

theorem contDiff_cut {n : ℕ∞} : ContDiff ℝ n cut :=
  smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).mul contDiff_const)

theorem cut_of_le {s : ℝ} (h : s ≤ 1 / 4) : cut s = 1 :=
  smoothTransition.one_of_one_le (by nlinarith)

theorem cut_of_ge {s : ℝ} (h : 1 ≤ s) : cut s = 0 :=
  smoothTransition.zero_of_nonpos (by nlinarith)

theorem cut_nonneg (s : ℝ) : 0 ≤ cut s := smoothTransition.nonneg _

theorem cut_le_one (s : ℝ) : cut s ≤ 1 := smoothTransition.le_one _

theorem deriv_cut_eq_zero {s : ℝ} (h : s < 1 / 4 ∨ 1 < s) : deriv cut s = 0 := by
  rcases h with h | h
  · have e : cut =ᶠ[𝓝 s] fun _ => (1 : ℝ) :=
      (eventually_lt_nhds h).mono fun x hx => cut_of_le hx.le
    rw [e.deriv_eq, deriv_const]
  · have e : cut =ᶠ[𝓝 s] fun _ => (0 : ℝ) :=
      (eventually_gt_nhds h).mono fun x hx => cut_of_ge hx.le
    rw [e.deriv_eq, deriv_const]

theorem exists_bound_deriv_cut : ∃ M : ℝ, 0 ≤ M ∧ ∀ s, |deriv cut s| ≤ M := by
  have hc : Continuous (deriv cut) := (contDiff_cut (n := 1)).continuous_deriv le_rfl
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (1 / 4 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun s => ?_⟩
  by_cases hs : s ∈ Icc (1 / 4 : ℝ) 1
  · exact (hM s hs).trans (le_max_left _ _)
  · rw [deriv_cut_eq_zero (by simp only [mem_Icc, not_and_or, not_le] at hs; tauto), abs_zero]
    exact le_max_right _ _

/-! ### The bump about a point -/

/-- One near `p`, zero off the ball of radius `b`. -/
def bump (p : ℂ) (b : ℝ) (z : ℂ) : ℝ := cut (‖z - p‖ ^ 2 / b ^ 2)

theorem contDiff_bump (p : ℂ) (b : ℝ) {n : ℕ∞} : ContDiff ℝ n (bump p b) :=
  contDiff_cut.comp (((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).div_const _)

theorem bump_nonneg (p : ℂ) (b : ℝ) (z : ℂ) : 0 ≤ bump p b z := cut_nonneg _

theorem bump_le_one (p : ℂ) (b : ℝ) (z : ℂ) : bump p b z ≤ 1 := cut_le_one _

theorem bump_of_le {p : ℂ} {b : ℝ} (hb : 0 < b) {z : ℂ} (h : ‖z - p‖ ≤ b / 2) : bump p b z = 1 := by
  refine cut_of_le ?_
  rw [div_le_iff₀ (by positivity)]
  have := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith

theorem bump_of_ge {p : ℂ} {b : ℝ} (hb : 0 < b) {z : ℂ} (h : b ≤ ‖z - p‖) : bump p b z = 0 := by
  refine cut_of_ge ?_
  rw [le_div_iff₀ (by positivity)]
  have := pow_le_pow_left₀ hb.le h 2
  nlinarith

/-- The derivative of the bump. -/
def dbump (p : ℂ) (b : ℝ) (z : ℂ) : ℂ →L[ℝ] ℝ :=
  deriv cut (‖z - p‖ ^ 2 / b ^ 2) •
    ((b ^ 2)⁻¹ • (2 • (innerSL ℝ (z - p)).comp (ContinuousLinearMap.id ℝ ℂ)))

theorem hasFDerivAt_bump (p : ℂ) (b : ℝ) (z : ℂ) : HasFDerivAt (bump p b) (dbump p b z) z := by
  have h1 : HasFDerivAt (fun x : ℂ => ‖x - p‖ ^ 2)
      (2 • (innerSL ℝ (z - p)).comp (ContinuousLinearMap.id ℝ ℂ)) z :=
    ((hasFDerivAt_id z).sub_const p).norm_sq
  have h2 := h1.const_mul (b ^ 2)⁻¹
  have h3 : HasDerivAt cut (deriv cut ((b ^ 2)⁻¹ * ‖z - p‖ ^ 2)) ((b ^ 2)⁻¹ * ‖z - p‖ ^ 2) :=
    ((contDiff_cut (n := 1)).differentiable one_ne_zero _).hasDerivAt
  have h4 := h3.comp_hasFDerivAt z h2
  have e : bump p b = cut ∘ fun x : ℂ => (b ^ 2)⁻¹ * ‖x - p‖ ^ 2 := by
    funext x; simp only [bump, Function.comp_apply, div_eq_inv_mul]
  rw [e, dbump, div_eq_inv_mul]
  exact h4

theorem fderiv_bump_eq_zero {p : ℂ} {b : ℝ} (hb : 0 < b) {z : ℂ}
    (h : ‖z - p‖ < b / 2 ∨ b < ‖z - p‖) : fderiv ℝ (bump p b) z = 0 := by
  rw [(hasFDerivAt_bump p b z).fderiv, dbump, deriv_cut_eq_zero, zero_smul]
  rcases h with h | h
  · left
    rw [div_lt_iff₀ (by positivity)]
    have := pow_lt_pow_left₀ h (norm_nonneg _) two_ne_zero
    nlinarith
  · right
    rw [lt_div_iff₀ (by positivity)]
    have := pow_lt_pow_left₀ h hb.le two_ne_zero
    nlinarith

theorem norm_fderiv_bump_le {p : ℂ} {b : ℝ} (hb : 0 < b) {M : ℝ} (hM : ∀ s, |deriv cut s| ≤ M)
    (z : ℂ) : ‖fderiv ℝ (bump p b) z‖ ≤ 2 * M / b := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  by_cases hz : ‖z - p‖ ≤ b
  · rw [(hasFDerivAt_bump p b z).fderiv, dbump, norm_smul, norm_smul]
    have h1 : ‖2 • (innerSL ℝ (z - p)).comp (ContinuousLinearMap.id ℝ ℂ)‖ ≤ 2 * ‖z - p‖ := by
      refine norm_nsmul_le.trans ?_
      have h2 := ContinuousLinearMap.opNorm_comp_le (innerSL ℝ (z - p))
        (ContinuousLinearMap.id ℝ ℂ)
      have h3 : ‖ContinuousLinearMap.id ℝ ℂ‖ ≤ 1 := ContinuousLinearMap.norm_id_le
      rw [innerSL_apply_norm] at h2
      have h4 : ‖(innerSL ℝ (z - p)).comp (ContinuousLinearMap.id ℝ ℂ)‖ ≤ ‖z - p‖ := by
        nlinarith [norm_nonneg (z - p)]
      push_cast
      linarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_of_pos (by positivity : (0 : ℝ) < b ^ 2)]
    calc |deriv cut (‖z - p‖ ^ 2 / b ^ 2)| * ((b ^ 2)⁻¹ *
          ‖2 • (innerSL ℝ (z - p)).comp (ContinuousLinearMap.id ℝ ℂ)‖)
        ≤ M * ((b ^ 2)⁻¹ * (2 * b)) := by
          gcongr
          · exact hM _
          · exact h1.trans (by linarith)
      _ = 2 * M / b := by field_simp
  · rw [fderiv_bump_eq_zero hb (Or.inr (not_le.1 hz)), norm_zero]
    positivity

/-! ### Poincaré on an interval with a zero -/

theorem abs_le_of_zero {u u' : ℝ → ℝ} (hu : ∀ θ, HasDerivAt u (u' θ) θ) (hc : Continuous u')
    {θ0 : ℝ} (h0 : θ0 ∈ Icc (-π) π) (hz : u θ0 = 0) {θ : ℝ} (hθ : θ ∈ Icc (-π) π) :
    |u θ| ≤ ∫ x in (-π)..π, |u' x| := by
  have hint : ∀ a b, IntervalIntegrable u' volume a b := fun a b => hc.intervalIntegrable a b
  have e : u θ = ∫ x in θ0..θ, u' x := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hu x) (hint _ _), hz, sub_zero]
  rw [e]
  have habs : Continuous fun x => |u' x| := hc.abs
  rcases le_total θ0 θ with h | h
  · refine (intervalIntegral.abs_integral_le_integral_abs h).trans ?_
    exact intervalIntegral.integral_mono_interval h0.1 h hθ.2
      (Eventually.of_forall fun x => abs_nonneg _) (habs.intervalIntegrable _ _)
  · rw [intervalIntegral.integral_symm, abs_neg]
    refine (intervalIntegral.abs_integral_le_integral_abs h).trans ?_
    exact intervalIntegral.integral_mono_interval hθ.1 h h0.2
      (Eventually.of_forall fun x => abs_nonneg _) (habs.intervalIntegrable _ _)

theorem sq_integral_abs_le {v : ℝ → ℝ} (hc : Continuous v) :
    (∫ x in (-π)..π, |v x|) ^ 2 ≤ 2 * π * ∫ x in (-π)..π, v x ^ 2 := by
  set A := ∫ x in (-π)..π, |v x|
  set B := ∫ x in (-π)..π, v x ^ 2
  have hpi : (-π : ℝ) ≤ π := by linarith [pi_pos]
  have hA : 0 ≤ A := intervalIntegral.integral_nonneg hpi fun x _ => abs_nonneg _
  have key : ∀ l : ℝ, 0 < l → A ≤ (l * B + 2 * π / l) / 2 := by
    intro l hl
    have hpt : ∀ x, |v x| ≤ (l * v x ^ 2 + 1 / l) / 2 := fun x => by
      have : 0 ≤ (l * |v x| - 1) ^ 2 := sq_nonneg _
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
      have h2 : l * v x ^ 2 = l * |v x| ^ 2 := by rw [sq_abs]
      rw [h2]
      have : 2 * l * |v x| ≤ l ^ 2 * |v x| ^ 2 + 1 := by nlinarith
      have h3 : 1 / l * l = 1 := by field_simp
      nlinarith [abs_nonneg (v x)]
    have hi1 : IntervalIntegrable (fun x => |v x|) volume (-π) π := hc.abs.intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun x => (l * v x ^ 2 + 1 / l) / 2) volume (-π) π :=
      (((hc.pow 2).const_mul l).add continuous_const).div_const _ |>.intervalIntegrable _ _
    have := intervalIntegral.integral_mono_on hpi hi1 hi2 fun x _ => hpt x
    refine this.trans (le_of_eq ?_)
    have hi3 : IntervalIntegrable (fun x => l * v x ^ 2) volume (-π) π :=
      ((hc.pow 2).const_mul l).intervalIntegrable _ _
    rw [intervalIntegral.integral_div, intervalIntegral.integral_add hi3 intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
    simp only [smul_eq_mul, B]
    field_simp
    ring
  by_contra hcon
  rw [not_le] at hcon
  have hApos : 0 < A := by
    by_contra h0
    have : A = 0 := le_antisymm (not_lt.1 h0) hA
    rw [this] at hcon
    have hB : 0 ≤ B := intervalIntegral.integral_nonneg hpi fun x _ => sq_nonneg _
    nlinarith [pi_pos]
  have := key (2 * π / A) (by positivity)
  have e : (2 * π / A * B + 2 * π / (2 * π / A)) / 2 = (2 * π * B / A + A) / 2 := by
    field_simp
  rw [e] at this
  have h2 : A * A ≤ (2 * π * B + A * A) / 2 := by
    have := mul_le_mul_of_nonneg_left this hA
    calc A * A ≤ A * ((2 * π * B / A + A) / 2) := this
      _ = (2 * π * B + A * A) / 2 := by field_simp
  nlinarith

/-- **Poincaré on `(-π, π)` for a function with a zero.** -/
theorem interval_poincare {u u' : ℝ → ℝ} (hu : ∀ θ, HasDerivAt u (u' θ) θ) (hc : Continuous u')
    {θ0 : ℝ} (h0 : θ0 ∈ Icc (-π) π) (hz : u θ0 = 0) :
    ∫ θ in Ioo (-π) π, u θ ^ 2 ≤ 4 * π ^ 2 * ∫ θ in Ioo (-π) π, u' θ ^ 2 := by
  have hpi : (-π : ℝ) ≤ π := by linarith [pi_pos]
  have hcu : Continuous u := continuous_iff_continuousAt.2 fun θ => (hu θ).continuousAt
  set A := ∫ x in (-π)..π, |u' x|
  have hpt : ∀ θ ∈ Ioo (-π) π, u θ ^ 2 ≤ A ^ 2 := fun θ hθ => by
    have := abs_le_of_zero hu hc h0 hz (Ioo_subset_Icc_self hθ)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) this 2
  have h1 : ∫ θ in Ioo (-π) π, u θ ^ 2 ≤ ∫ θ in Ioo (-π) π, A ^ 2 :=
    setIntegral_mono_on ((hcu.pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      (integrableOn_const (by simp)) measurableSet_Ioo hpt
  rw [setIntegral_const, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith),
    smul_eq_mul] at h1
  have h2 := sq_integral_abs_le hc
  have e2 : ∫ x in (-π)..π, u' x ^ 2 = ∫ θ in Ioo (-π) π, u' θ ^ 2 := by
    rw [intervalIntegral.integral_of_le hpi, integral_Ioc_eq_integral_Ioo]
  rw [e2] at h2
  change A ^ 2 ≤ _ at h2
  nlinarith [pi_pos]

/-! ### Poincaré on an annulus whose circles meet the zeros -/

/-- The closed annulus `a ≤ ‖z - p‖ ≤ b`. -/
def ann (p : ℂ) (a b : ℝ) : Set ℂ := {z | a ≤ ‖z - p‖ ∧ ‖z - p‖ ≤ b}

theorem isClosed_ann (p : ℂ) (a b : ℝ) : IsClosed (ann p a b) :=
  (isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
    (isClosed_le (continuous_id.sub continuous_const).norm continuous_const)

/-- The point of polar coordinates `(r, θ)` about `p`. -/
def pol (p : ℂ) (r θ : ℝ) : ℂ := p + r * (Real.cos θ + Real.sin θ * Complex.I)

theorem continuous_pol (p : ℂ) : Continuous fun q : ℝ × ℝ => pol p q.1 q.2 := by
  unfold pol; fun_prop

theorem norm_pol_sub (p : ℂ) (r θ : ℝ) : ‖pol p r θ - p‖ = |r| := by
  have := Complex.norm_polarCoord_symm (r, θ)
  rw [Complex.polarCoord_symm_apply] at this
  simp only [pol, add_sub_cancel_left]
  exact this

/-- **Polar coordinates on the annulus.** -/
theorem lintegral_ann_eq (p : ℂ) (a b : ℝ) {F : ℂ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z in ann p a b, F z = ∫⁻ r in Ioi 0, ∫⁻ θ in Ioo (-π) π,
      ENNReal.ofReal r * (ann p a b).indicator F (pol p r θ) := by
  have hm : MeasurableSet (ann p a b) := (isClosed_ann p a b).measurableSet
  rw [← lintegral_indicator hm]
  rw [← lintegral_add_right_eq_self (fun z => (ann p a b).indicator F z) p]
  rw [← Complex.lintegral_comp_polarCoord_symm, polarCoord_target, Measure.volume_eq_prod]
  have hG : Measurable fun q : ℝ × ℝ =>
      ENNReal.ofReal q.1 * (ann p a b).indicator F (pol p q.1 q.2) :=
    (ENNReal.measurable_ofReal.comp measurable_fst).mul
      ((hF.indicator hm).comp (continuous_pol p).measurable)
  have e : (fun q : ℝ × ℝ => ENNReal.ofReal q.1 • (fun z => (ann p a b).indicator F z)
      (Complex.polarCoord.symm q + p)) = fun q =>
      ENNReal.ofReal q.1 * (ann p a b).indicator F (pol p q.1 q.2) := by
    funext q
    rw [Complex.polarCoord_symm_apply, smul_eq_mul, pol, add_comm]
  rw [e, setLIntegral_prod _ hG.aemeasurable]

theorem hasDerivAt_pol (p : ℂ) (r θ : ℝ) :
    HasDerivAt (fun x => pol p r x) (r * (-Real.sin θ + Real.cos θ * Complex.I)) θ := by
  have h1 := (Real.hasDerivAt_cos θ).ofReal_comp
  have h2 := (Real.hasDerivAt_sin θ).ofReal_comp
  have h3 := ((h1.add (h2.mul_const Complex.I)).const_mul (r : ℂ)).const_add p
  have e : (fun x => pol p r x) = fun x => p + (r : ℂ) * ((fun y => ((Real.cos y : ℝ) : ℂ)) +
      fun y => ((Real.sin y : ℝ) : ℂ) * Complex.I) x := by
    funext x; simp [pol]
  rw [e]
  exact h3.congr_deriv (by push_cast; ring)

theorem norm_dir (r θ : ℝ) : ‖(r : ℂ) * (-Real.sin θ + Real.cos θ * Complex.I)‖ = |r| := by
  have := norm_pol_sub 0 r (θ + π / 2)
  simp only [pol, zero_add, sub_zero] at this
  rw [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two] at this
  simp only [Complex.ofReal_neg] at this
  rw [← this]

/-- **Poincaré on an annulus whose circles all meet the zeros of `f`.** -/
theorem circle_poincare {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f) (p : ℂ) {a b : ℝ} (ha : 0 < a)
    (hz : ∀ r ∈ Icc a b, ∃ z, ‖z - p‖ = r ∧ f z = 0) :
    ∫⁻ z in ann p a b, ENNReal.ofReal (f z ^ 2) ≤
      ENNReal.ofReal (4 * π ^ 2 * b ^ 2) *
        ∫⁻ z in ann p a b, ENNReal.ofReal (‖fderiv ℝ f z‖ ^ 2) := by
  have hfc : Continuous f := hf.continuous
  have hdc : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  have m1 : Measurable fun z => ENNReal.ofReal (f z ^ 2) :=
    ENNReal.measurable_ofReal.comp (hfc.pow 2).measurable
  have m2 : Measurable fun z => ENNReal.ofReal (‖fderiv ℝ f z‖ ^ 2) :=
    ENNReal.measurable_ofReal.comp (hdc.norm.pow 2).measurable
  rw [lintegral_ann_eq p a b m1, lintegral_ann_eq p a b m2,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun r => ?_
  by_cases hr : r ∈ Icc a b
  · have hr0 : 0 < r := ha.trans_le hr.1
    have hmem : ∀ θ, pol p r θ ∈ ann p a b := fun θ => by
      simp only [ann, mem_ofPred_eq, norm_pol_sub, abs_of_pos hr0]; exact hr
    simp only [indicator_of_mem (hmem _)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc, mul_comm _ (ENNReal.ofReal r),
      mul_assoc]
    refine mul_le_mul_right ?_ _
    set u : ℝ → ℝ := fun θ => f (pol p r θ)
    set u' : ℝ → ℝ := fun θ => fderiv ℝ f (pol p r θ) (r * (-Real.sin θ + Real.cos θ * Complex.I))
    have hu : ∀ θ, HasDerivAt u (u' θ) θ := fun θ =>
      ((hf.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt θ (hasDerivAt_pol p r θ)
    have hpc : Continuous fun θ => pol p r θ :=
      (continuous_pol p).comp (continuous_const.prodMk continuous_id)
    have hu'c : Continuous u' := by
      refine (hdc.comp hpc).clm_apply ?_
      fun_prop
    obtain ⟨z, hz1, hz2⟩ := hz r hr
    have hθ0 : Complex.arg (z - p) ∈ Icc (-π) π :=
      ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩
    have hu0 : u (Complex.arg (z - p)) = 0 := by
      have e : pol p r (Complex.arg (z - p)) = z := by
        have := Complex.norm_mul_cos_add_sin_mul_I (z - p)
        rw [hz1] at this
        simp only [pol]
        push_cast
        rw [this]; ring
      simp only [u, e, hz2]
    have hP := interval_poincare hu hu'c hθ0 hu0
    have hbd : ∀ θ, u' θ ^ 2 ≤ b ^ 2 * ‖fderiv ℝ f (pol p r θ)‖ ^ 2 := fun θ => by
      have h1 := (fderiv ℝ f (pol p r θ)).le_opNorm (r * (-Real.sin θ + Real.cos θ * Complex.I))
      rw [norm_dir, abs_of_pos hr0] at h1
      have h2 : |u' θ| ≤ ‖fderiv ℝ f (pol p r θ)‖ * b :=
        h1.trans (mul_le_mul_of_nonneg_left hr.2 (norm_nonneg _))
      rw [← sq_abs]
      calc |u' θ| ^ 2 ≤ (‖fderiv ℝ f (pol p r θ)‖ * b) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) h2 2
        _ = b ^ 2 * ‖fderiv ℝ f (pol p r θ)‖ ^ 2 := by ring
    have hi1 : IntegrableOn (fun θ => u θ ^ 2) (Ioo (-π) π) :=
      (((hfc.comp hpc).pow 2).integrableOn_Icc).mono_set Ioo_subset_Icc_self
    have hi2 : IntegrableOn (fun θ => u' θ ^ 2) (Ioo (-π) π) :=
      ((hu'c.pow 2).integrableOn_Icc).mono_set Ioo_subset_Icc_self
    have hi3 : IntegrableOn (fun θ => ‖fderiv ℝ f (pol p r θ)‖ ^ 2) (Ioo (-π) π) :=
      (((hdc.comp hpc).norm.pow 2).integrableOn_Icc).mono_set Ioo_subset_Icc_self
    have hmono : ∫ θ in Ioo (-π) π, u' θ ^ 2 ≤
        ∫ θ in Ioo (-π) π, b ^ 2 * ‖fderiv ℝ f (pol p r θ)‖ ^ 2 :=
      setIntegral_mono_on hi2 (hi3.const_mul _) measurableSet_Ioo fun θ _ => hbd θ
    rw [integral_const_mul] at hmono
    rw [← ofReal_integral_eq_lintegral_ofReal hi1 (Eventually.of_forall fun θ => sq_nonneg _),
      ← ofReal_integral_eq_lintegral_ofReal hi3 (Eventually.of_forall fun θ => sq_nonneg _),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ∫ θ in Ioo (-π) π, u θ ^ 2 ≤ 4 * π ^ 2 * ∫ θ in Ioo (-π) π, u' θ ^ 2 := hP
      _ ≤ 4 * π ^ 2 * (b ^ 2 * ∫ θ in Ioo (-π) π, ‖fderiv ℝ f (pol p r θ)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hmono (by positivity)
      _ = _ := by ring
  · have h0 : ∀ θ, ENNReal.ofReal r * (ann p a b).indicator
        (fun z => ENNReal.ofReal (f z ^ 2)) (pol p r θ) = 0 := fun θ => by
      rcases le_or_gt r 0 with h | h
      · rw [ENNReal.ofReal_of_nonpos h, zero_mul]
      · rw [indicator_of_notMem, mul_zero]
        simp only [ann, mem_ofPred_eq, norm_pol_sub, abs_of_pos h]
        exact hr
    simp only [h0, lintegral_zero, zero_le]

/-! ### The energy of a function times a cutoff -/

theorem lintegral_energy_mul {f w : ℂ → ℝ} (hf : ContDiff ℝ 1 f) (hw : ContDiff ℝ 1 w)
    {S : Set ℂ} (hS : MeasurableSet S) {p : ℂ} {a b K : ℝ} (ha : 0 < a)
    (hw1 : ∀ z, |w z| ≤ 1) (hwS : ∀ z, w z ≠ 0 → z ∈ S) (hdw : ∀ z, ‖fderiv ℝ w z‖ ≤ K)
    (hdwA : ∀ z, fderiv ℝ w z ≠ 0 → z ∈ ann p a b) (hAS : ann p a b ⊆ S)
    (hz : ∀ r ∈ Icc a b, ∃ z, ‖z - p‖ = r ∧ f z = 0) :
    ∫⁻ z, ENNReal.ofReal (‖fderiv ℝ (f * w) z‖ ^ 2) ≤
      ENNReal.ofReal (2 + 8 * π ^ 2 * K ^ 2 * b ^ 2) *
        ∫⁻ z in S, ENNReal.ofReal (‖fderiv ℝ f z‖ ^ 2) := by
  have hfc : Continuous f := hf.continuous
  have hdc : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  have hA : MeasurableSet (ann p a b) := (isClosed_ann p a b).measurableSet
  set g1 : ℂ → ℝ≥0∞ := fun z => ENNReal.ofReal (‖fderiv ℝ f z‖ ^ 2)
  set g2 : ℂ → ℝ≥0∞ := fun z => ENNReal.ofReal (f z ^ 2)
  have m1 : Measurable g1 := ENNReal.measurable_ofReal.comp (hdc.norm.pow 2).measurable
  have m2 : Measurable g2 := ENNReal.measurable_ofReal.comp (hfc.pow 2).measurable
  have hpt : ∀ z, ENNReal.ofReal (‖fderiv ℝ (f * w) z‖ ^ 2) ≤
      ENNReal.ofReal 2 * S.indicator g1 z + ENNReal.ofReal (2 * K ^ 2) * (ann p a b).indicator g2 z := by
    intro z
    have hD : fderiv ℝ (f * w) z = f z • fderiv ℝ w z + w z • fderiv ℝ f z :=
      fderiv_mul (hf.differentiable one_ne_zero z) (hw.differentiable one_ne_zero z)
    have hn : ‖fderiv ℝ (f * w) z‖ ≤ |f z| * ‖fderiv ℝ w z‖ + |w z| * ‖fderiv ℝ f z‖ := by
      rw [hD]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    have hsq : ‖fderiv ℝ (f * w) z‖ ^ 2 ≤
        2 * (|w z| * ‖fderiv ℝ f z‖) ^ 2 + 2 * (|f z| * ‖fderiv ℝ w z‖) ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) hn 2
      nlinarith [sq_nonneg (|f z| * ‖fderiv ℝ w z‖ - |w z| * ‖fderiv ℝ f z‖)]
    have t1 : ENNReal.ofReal (2 * (|w z| * ‖fderiv ℝ f z‖) ^ 2) ≤ ENNReal.ofReal 2 * S.indicator g1 z := by
      by_cases hzS : z ∈ S
      · rw [indicator_of_mem hzS, ← ENNReal.ofReal_mul (by norm_num)]
        refine ENNReal.ofReal_le_ofReal ?_
        have : (|w z| * ‖fderiv ℝ f z‖) ^ 2 ≤ ‖fderiv ℝ f z‖ ^ 2 := by
          rw [mul_pow]
          have h1 : |w z| ^ 2 ≤ 1 := by
            have := pow_le_pow_left₀ (abs_nonneg _) (hw1 z) 2; simpa using this
          nlinarith [sq_nonneg ‖fderiv ℝ f z‖]
        linarith
      · have hw0 : w z = 0 := by by_contra h; exact hzS (hwS z h)
        simp [hw0]
    have t2 : ENNReal.ofReal (2 * (|f z| * ‖fderiv ℝ w z‖) ^ 2) ≤
        ENNReal.ofReal (2 * K ^ 2) * (ann p a b).indicator g2 z := by
      by_cases hzA : z ∈ ann p a b
      · rw [indicator_of_mem hzA, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : ‖fderiv ℝ w z‖ ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hdw z) 2
        rw [mul_pow, sq_abs]
        nlinarith [sq_nonneg (f z)]
      · have hw0 : fderiv ℝ w z = 0 := by by_contra h; exact hzA (hdwA z h)
        simp [hw0]
    calc ENNReal.ofReal (‖fderiv ℝ (f * w) z‖ ^ 2)
        ≤ ENNReal.ofReal (2 * (|w z| * ‖fderiv ℝ f z‖) ^ 2 + 2 * (|f z| * ‖fderiv ℝ w z‖) ^ 2) :=
          ENNReal.ofReal_le_ofReal hsq
      _ = ENNReal.ofReal (2 * (|w z| * ‖fderiv ℝ f z‖) ^ 2) +
          ENNReal.ofReal (2 * (|f z| * ‖fderiv ℝ w z‖) ^ 2) :=
          ENNReal.ofReal_add (by positivity) (by positivity)
      _ ≤ _ := add_le_add t1 t2
  have hP := circle_poincare hf p ha hz
  have h1 := lintegral_mono (μ := volume) hpt
  rw [lintegral_add_left ((m1.indicator hS).const_mul _), lintegral_const_mul _ (m1.indicator hS),
    lintegral_const_mul _ (m2.indicator hA), lintegral_indicator hS, lintegral_indicator hA] at h1
  refine h1.trans ?_
  have h2 : ∫⁻ z in ann p a b, g2 z ≤ ENNReal.ofReal (4 * π ^ 2 * b ^ 2) * ∫⁻ z in S, g1 z :=
    hP.trans (mul_le_mul_right (lintegral_mono_set hAS) _)
  have h3 : ENNReal.ofReal (2 + 8 * π ^ 2 * K ^ 2 * b ^ 2) =
      ENNReal.ofReal 2 + ENNReal.ofReal (2 * K ^ 2) * ENNReal.ofReal (4 * π ^ 2 * b ^ 2) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by norm_num) (by positivity)]
    congr 1
    ring
  rw [h3, add_mul, mul_assoc]
  exact add_le_add le_rfl (mul_le_mul_right h2 _)

open QuantumZipper QuantumZipper.K3 IGBlueprint.Lib.N4_5O in
/-- **The energy bound in the gradient spaces.** -/
theorem norm_gradFeat_mul_le {f w : ℂ → ℝ} (hf : f ∈ zeroSpace H) (hfw : f * w ∈ zeroSpace H)
    (hw : ContDiff ℝ 1 w) {S : Set ℂ} (hS : MeasurableSet S) {p : ℂ} {a b K : ℝ} (ha : 0 < a)
    (hw1 : ∀ z, |w z| ≤ 1) (hwS : ∀ z, w z ≠ 0 → z ∈ S)
    (hdw : ∀ z, ‖fderiv ℝ w z‖ ≤ K) (hdwA : ∀ z, fderiv ℝ w z ≠ 0 → z ∈ ann p a b)
    (hAS : ann p a b ⊆ S) (hz : ∀ r ∈ Icc a b, ∃ z, ‖z - p‖ = r ∧ f z = 0) :
    ‖gradFeat H (f * w)‖ ≤ √(2 + 8 * π ^ 2 * K ^ 2 * b ^ 2) * ‖gradFeat (S ∩ H) f‖ := by
  set C := 2 + 8 * π ^ 2 * K ^ 2 * b ^ 2
  have hC : 0 ≤ C := by positivity
  have hL := lintegral_energy_mul (smooth_of hf) hw hS ha hw1 hwS hdw hdwA hAS hz
  have i1 : Integrable fun z => ‖fderiv ℝ (f * w) z‖ ^ 2 := by
    simpa using energy_on hfw univ
  have i2 : IntegrableOn (fun z => ‖fderiv ℝ f z‖ ^ 2) S := energy_on hf S
  rw [← ofReal_integral_eq_lintegral_ofReal i1 (Eventually.of_forall fun z => sq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal i2 (Eventually.of_forall fun z => sq_nonneg _),
    ← ENNReal.ofReal_mul hC] at hL
  have hL' := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC (integral_nonneg fun z => sq_nonneg _))).1 hL
  have e1 : ‖gradFeat H (f * w)‖ ^ 2 = (2 * π)⁻¹ * ∫ z, ‖fderiv ℝ (f * w) z‖ ^ 2 := by
    rw [norm_gradFeat_sq (smooth_of hfw) (energy_on hfw H), energy_eq_of_tsupport_subset hfw.2.2]
  have e2 : ‖gradFeat (S ∩ H) f‖ ^ 2 = (2 * π)⁻¹ * ∫ z in S, ‖fderiv ℝ f z‖ ^ 2 := by
    rw [norm_gradFeat_sq (smooth_of hf) (energy_on hf _), dirichletEnergyOn]
    congr 1
    rw [← integral_inter_add_sdiff QuantumZipper.isOpen_H.measurableSet i2]
    have h0 : ∫ z in S \ H, ‖fderiv ℝ f z‖ ^ 2 = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun z hz => ?_
      rw [fderiv_of_notMem_tsupport (𝕜 := ℝ) (f := f) fun h => hz.2 (hf.2.2 h), norm_zero]
      ring
    rw [h0, add_zero]
  have hsq : ‖gradFeat H (f * w)‖ ^ 2 ≤ C * ‖gradFeat (S ∩ H) f‖ ^ 2 := by
    rw [e1, e2]
    have : (0 : ℝ) ≤ (2 * π)⁻¹ := by positivity
    nlinarith
  calc ‖gradFeat H (f * w)‖ = √(‖gradFeat H (f * w)‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ √(C * ‖gradFeat (S ∩ H) f‖ ^ 2) := Real.sqrt_le_sqrt hsq
    _ = √C * ‖gradFeat (S ∩ H) f‖ := by rw [Real.sqrt_mul hC, Real.sqrt_sq (norm_nonneg _)]

end IGBlueprint.Lib.N4_5P
