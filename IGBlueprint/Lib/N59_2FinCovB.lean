import IGBlueprint.Lib.N59_2FinCovA
import IGBlueprint.Lib.N4_1GapLift

/-!
# Node 59.2: the cover at infinity and the deck translations

`tendsto_cv_div`: `coverOut u v / v → κ` at infinity. The deck translation `T_n v = v / (1 - 2πn v)`
satisfies `coverArgument (T_n v) = coverArgument v + 2πn + 2 arg (1 - 2πn v)`, where
`-2 arg (1 - 2πn v)` is the argument of `T_n'` (`shift_argument`, `lift_shift`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N59_2Fin


variable {u : ℂ}

theorem tendsto_ec : Tendsto (fun v => (1 - ec v) * v) (cocompact ℂ) (𝓝 Complex.I) := by
  have h1 : HasDerivAt (fun w : ℂ => Complex.exp (-Complex.I * w)) (-Complex.I) 0 := by
    have := ((hasDerivAt_id (0:ℂ)).const_mul (-Complex.I)).cexp
    simpa using this
  have h2 := (hasDerivAt_iff_tendsto_slope.1 h1).neg
  have h3 : Tendsto (fun v : ℂ => v⁻¹) (cocompact ℂ) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_inv₀_cobounded.mono_left (Metric.cobounded_eq_cocompact).ge, ?_⟩
    have : ∀ᶠ v : ℂ in cocompact ℂ, v ≠ 0 := (isCompact_singleton (x := (0:ℂ))).compl_mem_cocompact
    filter_upwards [this] with v hv using inv_ne_zero hv
  have h4 := h2.comp h3
  rw [neg_neg] at h4
  refine h4.congr' ?_
  have : ∀ᶠ v : ℂ in cocompact ℂ, v ≠ 0 := (isCompact_singleton (x := (0:ℂ))).compl_mem_cocompact
  filter_upwards [this] with v hv
  simp only [Function.comp_apply, slope_def_field, sub_zero, mul_zero, Complex.exp_zero]
  unfold ec coverTurn
  rw [div_inv_eq_mul, ← div_eq_mul_inv]
  ring

theorem tendsto_ec_one : Tendsto ec (cocompact ℂ) (𝓝 1) := by
  have h : Tendsto (fun v : ℂ => coverTurn v) (cocompact ℂ) (𝓝 0) := by
    have h1 : Tendsto (fun v : ℂ => v⁻¹) (cocompact ℂ) (𝓝 0) :=
      tendsto_inv₀_cobounded.mono_left (Metric.cobounded_eq_cocompact).ge
    have := h1.const_mul (-Complex.I)
    rw [mul_zero] at this
    exact this
  have := h.cexp
  rwa [Complex.exp_zero] at this

theorem eventually_ec : ∀ᶠ v in cocompact ℂ, v ≠ 0 ∧ ec v ≠ 1 := by
  have h : ∀ᶠ v : ℂ in cocompact ℂ, v ≠ 0 := (isCompact_singleton (x := (0:ℂ))).compl_mem_cocompact
  filter_upwards [h, tendsto_ec.eventually_ne Complex.I_ne_zero] with v h1 h2
  refine ⟨h1, fun h3 => h2 ?_⟩
  rw [h3]; simp

theorem tendsto_cv_div (hu : u ∈ H) : Tendsto (fun v => cv u v / v) (cocompact ℂ) (𝓝 (kap u : ℂ)) := by
  have h1 : Tendsto (fun v : ℂ => v⁻¹) (cocompact ℂ) (𝓝 0) :=
    tendsto_inv₀_cobounded.mono_left (Metric.cobounded_eq_cocompact).ge
  have h2 := (h1.const_mul (-u⁻¹)).add ((tendsto_ec_one.div tendsto_ec Complex.I_ne_zero).const_mul
    ((kap u : ℂ) * Complex.I))
  have h3 : -u⁻¹ * 0 + (kap u : ℂ) * Complex.I * (1 / Complex.I) = kap u := by
    have := Complex.I_ne_zero
    field_simp
    ring
  rw [h3] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ec] with v ⟨h4, h5⟩
  have h6 : 1 - ec v ≠ 0 := fun h => h5 (by linear_combination -h)
  rw [cv_eq hu h4 h5]
  unfold mob
  simp only [Pi.div_apply]
  field_simp

/-- The cover is large at infinity. -/
theorem tendsto_cv (hu : u ∈ H) : Tendsto (cv u) (cocompact ℂ) (cocompact ℂ) := by
  rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
  have h1 := (tendsto_cv_div hu).norm
  rw [← Metric.cobounded_eq_cocompact] at h1
  have h2 : (0:ℝ) < ‖(kap u : ℂ)‖ := norm_pos_iff.2 (Complex.ofReal_ne_zero.2 (kap_pos hu).ne')
  refine (h1.pos_mul_atTop h2 tendsto_norm_cobounded_atTop).congr' ?_
  have h3 : ∀ᶠ v : ℂ in Bornology.cobounded ℂ, v ≠ 0 := by
    rw [Metric.cobounded_eq_cocompact]; exact (isCompact_singleton (x := (0:ℂ))).compl_mem_cocompact
  filter_upwards [h3] with v hv
  rw [norm_div, div_mul_cancel₀ _ (norm_ne_zero_iff.2 hv)]

theorem tendsto_ofReal : Tendsto (fun x : ℝ => (x : ℂ)) atTop (cocompact ℂ) := by
  rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
  refine tendsto_abs_atTop_atTop.congr fun x => ?_
  rw [Complex.norm_real]; rfl

theorem tendsto_ofReal_bot : Tendsto (fun x : ℝ => (x : ℂ)) atBot (cocompact ℂ) := by
  rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
  refine tendsto_abs_atBot_atTop.congr fun x => ?_
  rw [Complex.norm_real]; rfl

/-- On the positive reals the cover tends to `+∞`. -/
theorem tendsto_cv_real (hu : u ∈ H) : Tendsto (fun x : ℝ => (cv u x).re) atTop atTop := by
  have h1 := (Complex.continuous_re.tendsto _).comp ((tendsto_cv_div hu).comp tendsto_ofReal)
  refine (h1.pos_mul_atTop (kap_pos hu) tendsto_id).congr' ?_
  filter_upwards [eventually_ne_atTop 0] with x hx
  simp only [Function.comp_apply, id, Complex.div_ofReal_re]
  field_simp

/-! ## Deck translations -/

/-- The deck translation in the coordinate of the half-plane. -/
def sh (n : ℤ) (v : ℂ) : ℂ := v / (1 - 2 * π * n * v)

theorem shift_eq (n : ℤ) {v : ℂ} (hv : 1 - 2 * π * n * v ≠ 0) :
    coverShift n (pt v) = pt (sh n v) := by
  by_cases h0 : v = 0
  · subst h0; rw [coverShift_zero]; simp [sh]
  · show exchange (translate (fullTurn*n) (exchange (pt v))) = _
    have h1 : -v⁻¹ + fullTurn * n = -((1 - 2 * π * n * v) / v) := by
      unfold fullTurn; push_cast; field_simp; ring
    rw [exchange_of_ne h0, translate_pt, h1, exchange_of_ne (neg_ne_zero.2 (div_ne_zero hv h0))]
    congr 1
    unfold sh
    rw [inv_neg, neg_neg, inv_div]

theorem den_ne (n : ℤ) {v : ℂ} (hv : 0 < v.im) : 1 - 2 * π * n * v ≠ 0 := by
  intro h
  have h1 := congrArg Complex.im h
  have h2 : (2 * π * n * v : ℂ).im = 2 * π * n * v.im := by
    rw [show (2 * π * n * v : ℂ) = ((2 * π * n : ℝ) : ℂ) * v by push_cast; ring, Complex.im_ofReal_mul]
  rw [Complex.sub_im, h2] at h1
  simp only [Complex.one_im, zero_sub, Complex.zero_im, neg_eq_zero, mul_eq_zero, hv.ne', or_false,
    Real.pi_ne_zero, OfNat.ofNat_ne_zero, false_or] at h1
  rw [show n = 0 by exact_mod_cast h1] at h
  simp at h

theorem im_sh (n : ℤ) (v : ℂ) : (sh n v).im = v.im / Complex.normSq (1 - 2 * π * n * v) := by
  unfold sh
  rw [show (2 * π * n * v : ℂ) = ((2 * π * n : ℝ) : ℂ) * v by push_cast; ring, Complex.div_im]
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.re_ofReal_mul,
    Complex.im_ofReal_mul]
  ring

theorem sh_mem (n : ℤ) {v : ℂ} (hv : 0 < v.im) : 0 < (sh n v).im := by
  rw [im_sh]; exact div_pos hv (Complex.normSq_pos.2 (den_ne n hv))

theorem localCoord_shift (n : ℤ) {v : ℂ} (hv : 0 < v.im) : localCoord (coverShift n) v = sh n v := by
  unfold localCoord
  rw [Function.comp_apply, Function.comp_apply, shift_eq n (den_ne n hv)]; rfl

theorem hasDerivAt_sh (n : ℤ) {v : ℂ} (hv : 1 - 2 * π * n * v ≠ 0) :
    HasDerivAt (sh n) ((1 - 2 * π * n * v)^2)⁻¹ v := by
  have h1 : HasDerivAt (fun v : ℂ => 1 - 2 * π * n * v) (-(2 * π * n)) v := by
    simpa using ((hasDerivAt_id v).const_mul (2 * π * n : ℂ)).const_sub 1
  refine ((hasDerivAt_id v).div h1 hv).congr_deriv ?_
  simp only [id]
  field_simp
  ring

/-- The argument of the derivative of the deck translation. -/
def shArg (n : ℤ) (v : ℂ) : ℝ := -(2 * (1 - 2 * π * n * v).arg)

theorem den_slit (n : ℤ) {v : ℂ} (hv : 0 < v.im) : 1 - 2 * π * n * v ∈ Complex.slitPlane := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · refine Complex.mem_slitPlane_iff.2 (Or.inr ?_)
    rw [show (2 * π * n * v : ℂ) = ((2 * π * n : ℝ) : ℂ) * v by push_cast; ring, Complex.sub_im,
      Complex.im_ofReal_mul]
    have : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    simp [hv.ne', Real.pi_ne_zero, this]

theorem lift_shift (n : ℤ) : Lift H (sh n) (shArg n) := by
  constructor
  · intro v hv
    have h : ContinuousAt (fun v : ℂ => (1 - 2 * π * n * v).arg) v :=
      ContinuousAt.comp (g := Complex.arg) (f := fun v : ℂ => 1 - 2 * π * n * v)
        (Complex.continuousAt_arg (den_slit n hv)) (by fun_prop)
    exact (h.const_mul 2).neg.continuousWithinAt
  · intro v hv
    have h1 := den_ne n hv
    rw [(hasDerivAt_sh n h1).deriv]
    have h2 : ArgOf ((1 - 2 * π * n * v).arg + (1 - 2 * π * n * v).arg) ((1 - 2 * π * n * v)^2) := by
      rw [sq]; exact N25_6Fin.argOf_mul (N25_6Fin.argOf_arg h1) (N25_6Fin.argOf_arg h1)
    have h3 := N25_6Fin.argOf_inv h2
    rwa [show -((1 - 2 * π * n * v).arg + (1 - 2 * π * n * v).arg) = shArg n v by unfold shArg; ring] at h3

theorem coverTurn_sh (n : ℤ) {v : ℂ} (hv : 0 < v.im) :
    coverTurn (sh n v) = coverTurn v + (2 * π * n : ℝ) * Complex.I := by
  have h0 := ne_zero_of_im hv
  have h1 := den_ne n hv
  unfold coverTurn sh
  push_cast
  field_simp
  ring

theorem ec_sh (n : ℤ) {v : ℂ} (hv : 0 < v.im) : ec (sh n v) = ec v := by
  unfold ec
  rw [coverTurn_sh n hv, Complex.exp_add,
    show ((2 * π * n : ℝ) : ℂ) * Complex.I = n * (2 * π * Complex.I) by push_cast; ring,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem arg_mem {v : ℂ} (hv : 0 < v.im) : v.arg ∈ Ioo 0 π := by
  refine ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.2 hv.le) ?_, lt_of_le_of_ne (Complex.arg_le_pi v) ?_⟩
  · intro h
    have := (Complex.arg_eq_zero_iff.1 h.symm).2
    exact hv.ne' this
  · intro h
    exact hv.ne' (Complex.arg_eq_pi_iff.1 h).2

theorem arg_sh (n : ℤ) {v : ℂ} (hv : 0 < v.im) :
    (sh n v).arg = v.arg - (1 - 2 * π * n * v).arg := by
  have h0 := ne_zero_of_im hv
  have h1 := den_ne n hv
  have h2 : ArgOf (v.arg - (1 - 2 * π * n * v).arg) (sh n v) := by
    unfold sh
    rw [sub_eq_add_neg, div_eq_mul_inv]
    exact N25_6Fin.argOf_mul (N25_6Fin.argOf_arg h0) (N25_6Fin.argOf_inv (N25_6Fin.argOf_arg h1))
  obtain ⟨m, hm⟩ := N4_1Gap.argOf_turns h2 (N25_6Fin.argOf_arg h2.1)
  have h3 := arg_mem hv
  have h4 := arg_mem (sh_mem n hv)
  have h5 := Complex.neg_pi_lt_arg (1 - 2 * π * n * v)
  have h6 : (1 - 2 * π * n * v : ℂ).arg < π := lt_of_le_of_ne (Complex.arg_le_pi _)
    (Complex.mem_slitPlane_iff_arg.1 (den_slit n hv)).1
  have h7 : m = 0 := by
    have hp := Real.pi_pos
    have h8 : (m : ℝ) < 1 := by nlinarith [h3.1, h3.2, h4.1, h4.2]
    have h9 : (-1 : ℝ) < m := by nlinarith [h3.1, h3.2, h4.1, h4.2]
    have h10 : m < 1 := by exact_mod_cast h8
    have h11 : -1 < m := by exact_mod_cast h9
    omega
  rw [h7] at hm
  simp at hm
  linarith

/-- **The deck translation adds `2πn` to `coverArgument`, up to the argument of its derivative.** -/
theorem shift_argument (n : ℤ) {v : ℂ} (hv : 0 < v.im) :
    coverArgument v = coverArgument (sh n v) + shArg n v + ((-n : ℤ) : ℝ) * (2 * π) := by
  unfold coverArgument
  rw [arg_sh n hv, show Complex.exp (coverTurn (sh n v)) = ec (sh n v) from rfl, ec_sh n hv,
    show Complex.exp (coverTurn v) = ec v from rfl, coverTurn_sh n hv, Complex.add_im,
    Complex.im_ofReal_mul]
  unfold shArg
  push_cast
  simp
  ring

end IGBlueprint.Lib.N59_2Fin
