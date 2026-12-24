import IGBlueprint.Lib.N72_8FinLnrInv
import IGBlueprint.Lib.N62_8FinDefs

/-!
# Node 72.8, `LandRun`: the chart of a small half disc

`mi` is the inverse of `z / (1 + z^2)` near `0`, and `mu` the same on the closed half-plane. `cq r = r mi`: the half-plane near `0` as a half disc of radius `r`. `ct r`: a holomorphic
logarithm of its derivative, real on the real line (this is what `Rigid` asks). `va`: its imaginary part, on the half-plane.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N72_8Fin.Lnr

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N5_2Fin (Sym)
open IGBlueprint.Lib.N72_5Fin (sE sE_eq mE mE_open)
open IGBlueprint.Lib.N72_7Fin.Abf (mu mu_deriv sq_slit mu_cont)

/-- The chart near `0`. -/
def cq (r : ℝ) (z : ℂ) : ℂ := r * mi z

/-- A logarithm of its derivative. -/
def ct (r : ℝ) (z : ℂ) : ℂ := (Real.log r : ℝ) + (2 * Complex.log (1 + mi z ^ 2) - Complex.log (1 - mi z ^ 2))

/-- The argument of the derivative of `r mu`. -/
def va (z : ℂ) : ℝ := 2 * (1 + mu z ^ 2).arg - (1 - mu z ^ 2).arg

variable {z : ℂ} {r : ℝ}

theorem mi_deriv (hz : z ∈ ball (0 : ℂ) (1/2)) : HasDerivAt mi ((1 + mi z ^ 2) ^ 2 / (1 - mi z ^ 2)) z := by
  have hz' := mem_ball_zero_iff.1 hz
  obtain ⟨s1, s2⟩ := sq_slit (mi_lt hz')
  have n1 := Complex.slitPlane_ne_zero s1
  have n2 := Complex.slitPlane_ne_zero s2
  have hd := mi_sym.hasDerivAt hz
  have h4 : HasDerivAt (fun m : ℂ => m / (1 + m ^ 2)) ((1 * (1 + mi z ^ 2) - mi z * (2 * mi z)) / (1 + mi z ^ 2) ^ 2) (mi z) := by
    have h5 : HasDerivAt (fun m : ℂ => 1 + m ^ 2) (2 * mi z) (mi z) := by simpa using ((hasDerivAt_id (mi z)).pow 2).const_add 1
    exact (hasDerivAt_id (mi z)).div h5 n1
  have h6 := h4.comp z hd
  have h7 : (fun m : ℂ => m / (1 + m ^ 2)) ∘ mi =ᶠ[𝓝 z] id := by
    filter_upwards [isOpen_ball.mem_nhds hz] with v hv
    have := sE_mi (mem_ball_zero_iff.1 hv)
    rw [sE_eq] at this; exact this
  have h8 := h6.unique ((hasDerivAt_id z).congr_of_eventuallyEq h7)
  convert hd using 1
  field_simp at h8 ⊢
  linear_combination -h8

/-- The derivative is the exponential. -/
theorem exp_ct {m : ℂ} (h : ‖m‖ < 1) (hr : 0 < r) :
    Complex.exp ((Real.log r : ℝ) + (2 * Complex.log (1 + m ^ 2) - Complex.log (1 - m ^ 2))) = r * ((1 + m ^ 2) ^ 2 / (1 - m ^ 2)) := by
  obtain ⟨s1, s2⟩ := sq_slit h
  have e : Complex.exp (2 * Complex.log (1 + m ^ 2)) = (1 + m ^ 2) ^ 2 := by
    rw [two_mul, Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero s1)]; ring
  rw [Complex.exp_add, Complex.exp_sub, e, Complex.exp_log (Complex.slitPlane_ne_zero s2), ← Complex.ofReal_exp, Real.exp_log hr]

theorem im_ct (m : ℂ) : (((Real.log r : ℝ) : ℂ) + (2 * Complex.log (1 + m ^ 2) - Complex.log (1 - m ^ 2))).im = 2 * (1 + m ^ 2).arg - (1 - m ^ 2).arg := by
  have e4 : (2 * Complex.log (1 + m ^ 2)).im = 2 * (1 + m ^ 2).arg := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by push_cast; rfl, Complex.im_ofReal_mul, Complex.log_im]
  rw [Complex.add_im, Complex.sub_im, e4, Complex.log_im, Complex.ofReal_im, zero_add]

theorem cq_deriv (hz : z ∈ ball (0 : ℂ) (1/2)) (hr : 0 < r) : deriv (cq r) z = Complex.exp (ct r z) := by
  refine Eq.trans ?_ (exp_ct (mi_lt (mem_ball_zero_iff.1 hz)) hr).symm
  exact ((mi_deriv hz).const_mul (r : ℂ)).deriv

theorem cq_sym (hr : 0 < r) : Sym (1/2) (cq r) where
  pos := by norm_num
  diff := mi_sym.diff.const_mul _
  inj := fun _ ha _ hb e => mi_sym.inj ha hb (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.ne') e)
  real := fun x hx => by unfold cq; rw [Complex.im_ofReal_mul, mi_sym.real x hx, mul_zero]
  up := fun z hz hi => by unfold cq; rw [Complex.im_ofReal_mul]; exact mul_pos hr (mi_sym.up z hz hi)
  zero := by unfold cq; rw [mi_sym.zero, mul_zero]

theorem ct_diff : DifferentiableOn ℂ (ct r) (ball 0 (1/2)) := fun z hz => by
  obtain ⟨s1, s2⟩ := sq_slit (mi_lt (mem_ball_zero_iff.1 hz))
  have h := (mi_sym.hasDerivAt hz).differentiableAt
  exact ((((differentiableAt_const _).add (h.pow 2)).clog s1).const_mul 2 |>.sub (((differentiableAt_const _).sub (h.pow 2)).clog s2)
    |>.const_add _).differentiableWithinAt

theorem ct_real {x : ℝ} (hx : |x| < 1/2) : (ct r x).im = 0 := by
  refine (im_ct _).trans ?_
  have h1 := mi_lt (z := (x : ℂ)) (by rwa [Complex.norm_real])
  rw [mi_sym.real_eq hx] at h1 ⊢
  rw [Complex.norm_real, Real.norm_eq_abs] at h1
  have h3 := abs_lt.1 h1
  have h4 : (mi x).re ^ 2 < 1 := by nlinarith
  rw [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_sub, Complex.arg_ofReal_of_nonneg (by positivity),
    Complex.arg_ofReal_of_nonneg (by linarith)]; ring

theorem ct_lift (hr : 0 < r) : Lift (ball 0 (1/2)) (cq r) fun z => (ct r z).im :=
  ⟨Complex.continuous_im.comp_continuousOn ct_diff.continuousOn, fun z hz => by rw [cq_deriv hz hr]; exact N21_2Fin.argOf_exp_im_copy _⟩

/-! ### On the half-plane -/

theorem mu_lift (hr : 0 < r) : Lift H (fun z => r * mu z) va := by
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · obtain ⟨s1, s2⟩ := sq_slit (m := mu z) (mE_open hz).2.1
    have hc : ContinuousAt mu z := (mu_deriv hz).continuousAt
    exact ((continuousAt_const.mul (ContinuousAt.comp (g := Complex.arg) (f := fun z => 1 + mu z ^ 2) (Complex.continuousAt_arg s1) (continuousAt_const.add (hc.pow 2)))).sub
      (ContinuousAt.comp (g := Complex.arg) (f := fun z => 1 - mu z ^ 2) (Complex.continuousAt_arg s2) (continuousAt_const.sub (hc.pow 2)))).continuousWithinAt
  · rw [((mu_deriv hz).const_mul (r : ℂ)).deriv, ← exp_ct (m := mu z) (mE_open hz).2.1 hr]
    have := N21_2Fin.argOf_exp_im_copy (((Real.log r : ℝ) : ℂ) + (2 * Complex.log (1 + mu z ^ 2) - Complex.log (1 - mu z ^ 2)))
    rwa [im_ct] at this

theorem cq_mu (h0 : 0 ≤ z.im) (h : ‖z‖ < 1/2) : cq r z = r * mu z := by unfold cq; rw [mi_mu h0 h]

theorem ct_va (h0 : 0 ≤ z.im) (h : ‖z‖ < 1/2) : (ct r z).im = va z := by
  refine (im_ct _).trans ?_
  rw [mi_mu h0 h]; rfl

theorem cq_norm (hr : 0 < r) (h : ‖z‖ < 1/2) : ‖cq r z‖ < r := by
  unfold cq; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
  have := mi_lt h; nlinarith

/-- **The image is not too small.** -/
theorem cq_low (hr : 0 < r) (h : ‖z‖ < 1/2) : r * (‖z‖ / 2) ≤ ‖cq r z‖ := by
  unfold cq; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
  refine mul_le_mul_of_nonneg_left ?_ hr.le
  have h1 := rt_one h
  have h2 : ‖1 + rt z‖ ≤ 4 := by
    have h3 : ‖rt z‖ ^ 2 ≤ 2 := by
      rw [← norm_pow, rt_sq h]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_pow, norm_one]; norm_num; nlinarith [norm_nonneg z]
    have h4 := norm_add_le (1 : ℂ) (rt z)
    rw [norm_one] at h4
    nlinarith [norm_nonneg (rt z)]
  unfold mi
  rw [norm_div, norm_mul, le_div_iff₀ (by linarith)]
  norm_num
  nlinarith [norm_nonneg z]

end IGBlueprint.Lib.N72_8Fin.Lnr
