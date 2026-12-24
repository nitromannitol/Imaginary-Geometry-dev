import IGBlueprint.Lib.N72_7FinAbfMap
import IGBlueprint.Lib.N72_2FinLegLoc

/-!
# Node 72.8, `LandRun`: the inverse of `z / (1 + z^2)`

This is a copy of the first section of `N72_7FinAcnMap`, made when that file could not be imported together with `N72_7FinOldA` (one name was used in both; it has been changed since).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N72_8Fin.Lnr

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N5_2Fin (Sym)
open IGBlueprint.Lib.N72_5Fin (sE sE_eq sE_im sym_sE mE)
open IGBlueprint.Lib.N72_7Fin.Abf (mu mu_sE mu_lt)

/-- The square root. -/
def rt (z : ℂ) : ℂ := Complex.exp (Complex.log (1 - 4 * z ^ 2) / 2)

/-- The inverse of `sE`. -/
def mi (z : ℂ) : ℂ := 2 * z / (1 + rt z)

variable {z : ℂ}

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

end IGBlueprint.Lib.N72_8Fin.Lnr
