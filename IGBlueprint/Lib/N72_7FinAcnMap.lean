import IGBlueprint.Lib.N72_7FinAbsDefs
import IGBlueprint.Lib.N72_7FinAbfMap
import IGBlueprint.Lib.N72_2FinLegLoc

/-!
# Node 72.7, `AbsNear`: the chart `kh` near the centre

`mi`: the inverse of `z / (1 + z^2)` on the disc of radius `1/2` (explicit). `ez ρ`: the tangent of half the angle. `et ρ τ`: the coordinate of `kh ρ τ` on the whole disc of radius
`1/2`; it is symmetric (`et_sym`), its argument `ea ρ τ` vanishes on the diameter (`ea_lift`, `ea_real`), and it is `kh` on the closed half disc (`kh_et`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N72_7Fin.Acn

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N5_2Fin (Sym)
open IGBlueprint.Lib.N72_5Fin (sE sE_eq sE_im sym_sE mE)
open IGBlueprint.Lib.N72_7Fin.Abf (mu mu_sE mu_lt)

/-! ### The inverse of `sE` -/

/-- The square root. -/
def rt (z : ℂ) : ℂ := Complex.exp (Complex.log (1 - 4 * z ^ 2) / 2)

/-- The inverse of `sE`. -/
def mi (z : ℂ) : ℂ := 2 * z / (1 + rt z)

variable {z : ℂ} {ρ τ : ℝ}

theorem rt_re_sq (h : ‖z‖ < 1/2) : 0 < (1 - 4 * z ^ 2).re := by
  have h1 : ‖4 * z ^ 2‖ < 1 := by rw [norm_mul, norm_pow]; norm_num; nlinarith [norm_nonneg z]
  have h2 := (Complex.re_le_norm _).trans_lt h1
  rw [Complex.sub_re, Complex.one_re]; linarith

theorem rt_ne (h : ‖z‖ < 1/2) : 1 - 4 * z ^ 2 ≠ 0 := fun e => by have := rt_re_sq h; rw [e] at this; simp at this

theorem rt_sq (h : ‖z‖ < 1/2) : rt z ^ 2 = 1 - 4 * z ^ 2 := by
  unfold rt; rw [← Complex.exp_nat_mul]; push_cast
  rw [mul_div_cancel₀ _ two_ne_zero, Complex.exp_log (rt_ne h)]

theorem rt_re (h : ‖z‖ < 1/2) : 0 < (rt z).re := by
  unfold rt
  rw [Complex.exp_re]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
  have e : (Complex.log (1 - 4 * z ^ 2) / 2).im = (1 - 4 * z ^ 2).arg / 2 := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by push_cast; rfl, Complex.div_ofReal_im, Complex.log_im]
  have h1 := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (rt_re_sq h)))
  rw [e]; constructor <;> linarith [h1.1, h1.2, Real.pi_pos]

theorem rt_one (h : ‖z‖ < 1/2) : 1 < ‖1 + rt z‖ := by
  have h1 := Complex.re_le_norm (1 + rt z)
  rw [Complex.add_re, Complex.one_re] at h1
  linarith [rt_re h]

theorem rt_one_ne (h : ‖z‖ < 1/2) : 1 + rt z ≠ 0 := fun e => by have := rt_one h; rw [e, norm_zero] at this; linarith

theorem mi_lt (h : ‖z‖ < 1/2) : ‖mi z‖ < 1 := by
  unfold mi
  rw [norm_div, div_lt_one (by linarith [rt_one h]), norm_mul]
  have := rt_one h
  norm_num; linarith

theorem sE_mi (h : ‖z‖ < 1/2) : sE (mi z) = z := by
  have h1 := rt_sq h
  have h2 := rt_one_ne h
  have h3 : 1 + mi z ^ 2 = 2 / (1 + rt z) := by
    unfold mi; field_simp; linear_combination h1
  rw [sE_eq, h3]
  unfold mi; field_simp

theorem mi_diff : DifferentiableOn ℂ mi (ball 0 (1/2)) := fun z hz => by
  have h := mem_ball_zero_iff.1 hz
  have h0 : DifferentiableAt ℂ (fun z : ℂ => 1 - 4 * z ^ 2) z := by fun_prop
  have h1 : DifferentiableAt ℂ rt z := ((h0.clog (Or.inl (rt_re_sq h))).div_const 2).cexp
  exact ((differentiableAt_id.const_mul 2).div (h1.const_add 1) (rt_one_ne h)).differentiableWithinAt

theorem mi_sym : Sym (1/2) mi where
  pos := by norm_num
  diff := mi_diff
  inj := fun a ha b hb e => by rw [← sE_mi (mem_ball_zero_iff.1 ha), e, sE_mi (mem_ball_zero_iff.1 hb)]
  real := fun x hx => by
    have h : ‖(x : ℂ)‖ < 1/2 := by rwa [Complex.norm_real]
    have h1 := sE_im (mi x)
    have h2 := mi_lt h
    rw [sE_mi h, Complex.ofReal_im] at h1
    have h3 : 1 + mi x ^ 2 ≠ 0 := fun e => by
      have h4 : mi x ^ 2 = -1 := by linear_combination e
      have h5 := congrArg norm h4
      rw [norm_pow, norm_neg, norm_one] at h5; nlinarith [norm_nonneg (mi x)]
    have h5 : 0 < 1 / Complex.normSq (1 + mi x ^ 2) := one_div_pos.2 (Complex.normSq_pos.2 h3)
    have h6 : 0 < 1 - ‖mi x‖ ^ 2 := by nlinarith [norm_nonneg (mi x)]
    exact (mul_eq_zero.1 h1.symm).resolve_left (mul_pos h5 h6).ne'
  up := fun z hz hi => by
    have h1 := sE_im (mi z)
    have h2 := mi_lt (mem_ball_zero_iff.1 hz)
    rw [sE_mi (mem_ball_zero_iff.1 hz)] at h1
    by_contra hn
    have h5 : 0 ≤ 1 / Complex.normSq (1 + mi z ^ 2) := one_div_nonneg.2 (Complex.normSq_nonneg _)
    have h6 : 0 < 1 - ‖mi z‖ ^ 2 := by nlinarith [norm_nonneg (mi z)]
    have := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg h5 h6.le) (not_lt.1 hn)
    linarith
  zero := by unfold mi; simp

theorem mi_mu (h0 : 0 ≤ z.im) (h : ‖z‖ < 1/2) : mi z = mu z :=
  sym_sE.inj (mem_ball_zero_iff.2 (mi_lt h)) (mem_ball_zero_iff.2 (mu_lt h0 h)) ((sE_mi h).trans (mu_sE h0).1.symm)

/-! ### The tangent -/

theorem comp_sym {r R : ℝ} {K T : ℂ → ℂ} (hK : Sym r K) (hT : Sym R T) (hm : MapsTo T (ball 0 R) (ball 0 r)) : Sym R fun z => K (T z) where
  pos := hT.pos
  diff := hK.diff.comp hT.diff hm
  inj := fun a ha b hb e => hT.inj ha hb (hK.inj (hm ha) (hm hb) e)
  real := fun x hx => by
    have h1 := hm (Sym.mem_ball_real.2 hx)
    rw [hT.real_eq hx] at h1 ⊢
    exact hK.real _ (Sym.mem_ball_real.1 h1)
  up := fun z hz hi => hK.up _ (hm hz) (hT.up z hz hi)
  zero := by rw [hT.zero, hK.zero]

theorem half_small (h0 : 0 < ρ) (h1 : ρ < 1) {w : ℂ} (hw : ‖w‖ < 1) : ‖(ρ : ℂ) * w / 2‖ < 1/2 := by
  rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg h0.le]; norm_num
  nlinarith [norm_nonneg w]

theorem cos_ne {w : ℂ} (hw : ‖w‖ < 1/2) : Complex.cos w ≠ 0 := by
  refine Complex.cos_ne_zero_iff.2 fun k e => ?_
  have h1 : ‖w‖ = |(2 * (k : ℝ) + 1)| * (π / 2) := by
    rw [e, show ((2 * (k : ℂ) + 1) * π / 2) = (((2 * (k : ℝ) + 1) * (π / 2) : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos Real.pi_div_two_pos]
  have h2 : (1 : ℝ) ≤ |(2 * (k : ℝ) + 1)| := by
    have : (1 : ℤ) ≤ |2 * k + 1| := Int.one_le_abs (by omega)
    exact_mod_cast this
  nlinarith [Real.pi_gt_three]

theorem tan_im (w : ℂ) : (Complex.tan w).im = Real.sinh (2 * w.im) / 2 / Complex.normSq (Complex.cos w) := by
  rw [Complex.tan, div_eq_mul_inv, Complex.inv_def, ← mul_assoc, Complex.im_mul_ofReal, div_eq_mul_inv (Real.sinh _ / 2)]
  congr 1
  have h : Complex.sin w * (starRingEnd ℂ) (Complex.cos w) = (Complex.sin (((2 * w.re : ℝ) : ℂ)) + Complex.sin (((2 * w.im : ℝ) : ℂ) * Complex.I)) / 2 := by
    rw [← Complex.cos_conj]
    have e1 : ((2 * w.re : ℝ) : ℂ) = w + (starRingEnd ℂ) w := by rw [Complex.add_conj]
    have e2 : ((2 * w.im : ℝ) : ℂ) * Complex.I = w - (starRingEnd ℂ) w := by rw [Complex.sub_conj]
    rw [e1, e2, Complex.sin_add, Complex.sin_sub]; ring
  rw [h, show (2 : ℂ) = ((2 : ℝ) : ℂ) by push_cast; rfl, Complex.div_ofReal_im, Complex.add_im, ← Complex.ofReal_sin, Complex.ofReal_im, Complex.sin_mul_I,
    ← Complex.ofReal_sinh, zero_add, Complex.im_ofReal_mul, Complex.I_im, mul_one]

theorem tan_sym (h0 : 0 < ρ) (h1 : ρ < 1) : Sym 1 fun w => Complex.tan (ρ * w / 2) where
  pos := one_pos
  diff := fun w hw => by
    have h2 := cos_ne (half_small h0 h1 (mem_ball_zero_iff.1 hw))
    have h3 : DifferentiableAt ℂ (fun w : ℂ => (ρ : ℂ) * w / 2) w := (differentiableAt_id.const_mul _).div_const 2
    exact ((Complex.differentiableAt_tan.2 h2).comp w h3).differentiableWithinAt
  inj := fun a ha b hb e => by
    have h2 := half_small h0 h1 (mem_ball_zero_iff.1 ha)
    have h3 := half_small h0 h1 (mem_ball_zero_iff.1 hb)
    have e : Complex.tan (ρ * a / 2) = Complex.tan (ρ * b / 2) := e
    rw [Complex.tan, Complex.tan, div_eq_div_iff (cos_ne h2) (cos_ne h3)] at e
    have h4 : Complex.sin (ρ * a / 2 - ρ * b / 2) = 0 := by rw [Complex.sin_sub]; linear_combination e
    obtain ⟨n, hn⟩ := Complex.sin_eq_zero_iff.1 h4
    have h5 : ‖(ρ : ℂ) * a / 2 - ρ * b / 2‖ < 1 := (norm_sub_le _ _).trans_lt (by linarith)
    rw [hn, show (n : ℂ) * π = ((n * π : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos Real.pi_pos] at h5
    have h6 : n = 0 := by
      by_contra hn0
      have : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
      nlinarith [Real.pi_gt_three]
    rw [h6, Int.cast_zero, zero_mul] at hn
    have h7 : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h0.ne'
    have h8 : (ρ : ℂ) * (a - b) = 0 := by linear_combination 2 * hn
    exact sub_eq_zero.1 ((mul_eq_zero.1 h8).resolve_left h7)
  real := fun x _ => by
    rw [show (ρ : ℂ) * x / 2 = ((ρ * x / 2 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_tan, Complex.ofReal_im]
  up := fun w hw hi => by
    have h2 := cos_ne (half_small h0 h1 (mem_ball_zero_iff.1 hw))
    show 0 < (Complex.tan (ρ * w / 2)).im
    rw [tan_im]
    have h3 : ((ρ : ℂ) * w / 2).im = ρ * w.im / 2 := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by push_cast; rfl, Complex.div_ofReal_im, Complex.im_ofReal_mul]
    have h4 : 0 < Real.sinh (2 * ((ρ : ℂ) * w / 2).im) := Real.sinh_pos_iff.2 (by rw [h3]; have := mul_pos h0 hi; linarith)
    exact div_pos (half_pos h4) (Complex.normSq_pos.2 h2)
  zero := by simp

/-- The tangent of half the angle. -/
def ez (ρ : ℝ) (z : ℂ) : ℂ := Complex.tan (ρ * mi z / 2)

theorem ez_sym (h0 : 0 < ρ) (h1 : ρ < 1) : Sym (1/2) (ez ρ) := by
  have h := comp_sym (K := fun w : ℂ => Complex.tan (ρ * w / 2)) (T := mi) (tan_sym h0 h1) mi_sym
    fun _ hz => mem_ball_zero_iff.2 (mi_lt (mem_ball_zero_iff.1 hz))
  exact h

/-! ### The chart -/

/-- The first clause of `Clean`. -/
def Gt (ρ τ : ℝ) : Prop := ∀ s ∈ Icc (-1 : ℝ) 1, 0 < 1 - τ * Real.tan (ρ * s / 2)

/-- The coordinate of `kh`. -/
def et (ρ τ : ℝ) (z : ℂ) : ℂ := ez ρ z / (1 - τ * ez ρ z)

theorem ez_real (h0 : 0 < ρ) (h1 : ρ < 1) (hτ : Gt ρ τ) {x : ℝ} (hx : |x| < 1/2) : 0 < 1 - τ * (ez ρ x).re ∧ ez ρ x = ((ez ρ x).re : ℂ) := by
  have h2 := (ez_sym h0 h1).real_eq hx
  refine ⟨?_, h2⟩
  have h3 := mi_sym.real_eq hx
  have h4 : ez ρ x = ((Real.tan (ρ * (mi x).re / 2) : ℝ) : ℂ) := by unfold ez; rw [h3]; push_cast; simp
  rw [h4, Complex.ofReal_re]
  have h5 : ‖mi x‖ < 1 := mi_lt (by rwa [Complex.norm_real])
  have h6 := abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt h5)
  exact hτ _ ⟨h6.1.le, h6.2.le⟩

theorem den_slit (h0 : 0 < ρ) (h1 : ρ < 1) (hτ : Gt ρ τ) (hz : z ∈ ball (0 : ℂ) (1/2)) : 1 - τ * ez ρ z ∈ Complex.slitPlane := by
  by_cases h : (ez ρ z).im = 0
  · have h2 := N72_2Fin.Leg.sym_not_real (ez_sym h0 h1) hz h
    have h3 : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [h2])
    rw [h3] at hz ⊢
    left
    have := (ez_real h0 h1 hτ (Sym.mem_ball_real.1 hz)).1
    rw [Complex.sub_re, Complex.one_re, Complex.re_ofReal_mul]; exact this
  · by_cases h2 : τ = 0
    · left; rw [h2]; simp
    · right
      rw [Complex.sub_im, Complex.one_im, Complex.im_ofReal_mul, zero_sub, neg_ne_zero]
      exact mul_ne_zero h2 h

theorem et_sym (h0 : 0 < ρ) (h1 : ρ < 1) (hτ : Gt ρ τ) : Sym (1/2) (et ρ τ) where
  pos := by norm_num
  diff := fun z hz => ((ez_sym h0 h1).diff z hz).div (((ez_sym h0 h1).diff z hz).const_mul _ |>.const_sub 1) (Complex.slitPlane_ne_zero (den_slit h0 h1 hτ hz))
  inj := fun a ha b hb e => by
    have e1 := (div_eq_div_iff (Complex.slitPlane_ne_zero (den_slit h0 h1 hτ ha)) (Complex.slitPlane_ne_zero (den_slit h0 h1 hτ hb))).1 e
    exact (ez_sym h0 h1).inj ha hb (by linear_combination e1)
  real := fun x hx => by
    obtain ⟨-, h2⟩ := ez_real h0 h1 hτ hx
    unfold et
    rw [h2, ← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_div, Complex.ofReal_im]
  up := fun z hz hi => by
    have h2 := (ez_sym h0 h1).up z hz hi
    have h3 := Complex.normSq_pos.2 (Complex.slitPlane_ne_zero (den_slit h0 h1 hτ hz))
    have e : (et ρ τ z).im = (ez ρ z).im / Complex.normSq (1 - τ * ez ρ z) := by
      unfold et; rw [Complex.div_im]; simp; field_simp; ring
    rw [e]; exact div_pos h2 h3
  zero := by unfold et; rw [(ez_sym h0 h1).zero, zero_div]

/-- `kh` on the closed half disc. -/
theorem kh_et (h : 0 ≤ z.im) (hz : ‖z‖ < 1/2) : kh ρ τ (pt z) = pt (et ρ τ z) := by
  unfold kh et ez
  rw [mi_mu h hz]; rfl

theorem kh_coord (h : 0 ≤ z.im) (hz : ‖z‖ < 1/2) : localCoord (kh ρ τ) z = et ρ τ z := congrArg value (kh_et h hz)

theorem argOf_neg {w : ℂ} (h : w ≠ 0) : ArgOf (-w.arg) w⁻¹ := by
  refine ⟨inv_ne_zero h, ?_⟩
  have h1 : (‖w‖ : ℂ) * cis w.arg = w := Complex.norm_mul_exp_arg_mul_I w
  have h2 : cis (-w.arg) = (cis w.arg)⁻¹ := by unfold cis; rw [← Complex.exp_neg]; congr 1; push_cast; ring
  conv_lhs => rw [← h1]
  rw [mul_inv, h2, norm_inv, Complex.ofReal_inv]

/-- The argument of the derivative of the tangent. -/
def e0 (ρ : ℝ) : ℂ → ℝ := if h : 0 < ρ ∧ ρ < 1 then (ez_sym h.1 h.2).exists_lift.choose else 0

theorem e0_spec (h0 : 0 < ρ) (h1 : ρ < 1) : Lift (ball 0 (1/2)) (ez ρ) (e0 ρ) ∧ ∀ x : ℝ, |x| < 1/2 → e0 ρ x = 0 := by
  unfold e0; rw [dite_eq_left ⟨h0, h1⟩]; exact (ez_sym h0 h1).exists_lift.choose_spec

/-- The argument of the derivative of `et`. -/
def ea (ρ τ : ℝ) (z : ℂ) : ℝ := e0 ρ z - 2 * (1 - τ * ez ρ z).arg

theorem ea_lift (h0 : 0 < ρ) (h1 : ρ < 1) (hτ : Gt ρ τ) : Lift (ball 0 (1/2)) (et ρ τ) (ea ρ τ) := by
  obtain ⟨⟨c1, c2⟩, -⟩ := e0_spec h0 h1
  have hs := ez_sym h0 h1
  refine ⟨c1.sub (continuousOn_const.mul fun z hz => ?_), fun z hz => ?_⟩
  · have h2 : ContinuousWithinAt (fun z => 1 - (τ : ℂ) * ez ρ z) (ball 0 (1/2)) z :=
      continuousWithinAt_const.sub (continuousWithinAt_const.mul (hs.diff.continuousOn z hz))
    exact ContinuousAt.comp_continuousWithinAt (g := Complex.arg) (f := fun z => 1 - (τ : ℂ) * ez ρ z) (Complex.continuousAt_arg (den_slit h0 h1 hτ hz)) h2
  · have hd := Complex.slitPlane_ne_zero (den_slit h0 h1 hτ hz)
    have h2 := hs.hasDerivAt hz
    have h3 : HasDerivAt (et ρ τ) (deriv (ez ρ) z / (1 - τ * ez ρ z) ^ 2) z := by
      refine (h2.div ((h2.const_mul (τ : ℂ)).const_sub 1) hd).congr_deriv ?_
      congr 1; ring
    rw [h3.deriv, div_eq_mul_inv, ← inv_pow, sq]
    have h4 : ArgOf (-(1 - τ * ez ρ z).arg) (1 - τ * ez ρ z)⁻¹ := argOf_neg hd
    have h5 := N4_5X.argOf_mul (c2 z hz) (N4_5X.argOf_mul h4 h4)
    unfold ea
    convert h5 using 1; ring

theorem ea_real (h0 : 0 < ρ) (h1 : ρ < 1) (hτ : Gt ρ τ) {x : ℝ} (hx : |x| < 1/2) : ea ρ τ x = 0 := by
  obtain ⟨h2, h3⟩ := ez_real h0 h1 hτ hx
  unfold ea
  rw [(e0_spec h0 h1).2 x hx, h3, ← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.arg_ofReal_of_nonneg h2.le]; ring

end IGBlueprint.Lib.N72_7Fin.Acn
