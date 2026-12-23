import QuantumZipper.Proofs.Loewner.ForwardHolo
import Mathlib

/-!
# Node 18.1: the derivative lift along the flow is controlled by one angle

Let `v` be the trajectory of a real point left of the driver and `u` the trajectory of a point of the
half-plane. While the argument of `u - v` stays in `[π - ε, π]` the continuous argument of the
derivative of the flow at the starting point of `u` changes by at most `2 ε`.
-/

set_option autoImplicit false

noncomputable section

open Complex Set Filter Topology MeasureTheory intervalIntegral
open scoped Real
open QuantumZipper QuantumZipper.FwdHolo

namespace IGBlueprint.Lib.N18_1Fin

variable {W : ℝ → ℝ}

theorem im_two_div (u : ℂ) (r : ℝ) : (2 / (u * (r : ℂ))).im = -(2 * u.im / (r * normSq u)) := by
  have h1 : 2 / (u * (r : ℂ)) = ((2 / r : ℝ) : ℂ) * u⁻¹ := by
    push_cast; rw [mul_comm u, div_mul_eq_div_div, div_eq_mul_inv _ u]
  rw [h1, Complex.im_ofReal_mul, Complex.inv_im]
  by_cases hr : r = 0
  · simp [hr]
  by_cases hu : normSq u = 0
  · simp [hu]
  field_simp

theorem im_two_sq (u : ℂ) : (2 / u ^ 2).im = -(4 * u.re * u.im / normSq u ^ 2) := by
  have h1 : 2 / u ^ 2 = ((2 : ℝ) : ℂ) * (u ^ 2)⁻¹ := by push_cast; rw [div_eq_mul_inv]
  rw [h1, Complex.im_ofReal_mul, Complex.inv_im, map_pow]
  have : (u ^ 2).im = 2 * u.re * u.im := by rw [sq, Complex.mul_im]; ring
  rw [this]; ring

theorem im_point {u : ℂ} {r : ℝ} (hu : 0 < u.im) (hr : r < 0) (hur : u.re ≤ r) :
    0 ≤ (2 / (u * (r : ℂ))).im ∧ |(2 / u ^ 2).im| ≤ 2 * (2 / (u * (r : ℂ))).im := by
  have hn : 0 < normSq u := normSq_pos.2 fun h => by simp [h] at hu
  have hre : u.re < 0 := hur.trans_lt hr
  have e1 : (2 / (u * (r : ℂ))).im = 2 * u.im / (-r * normSq u) := by
    rw [im_two_div, neg_mul, div_neg]
  have hr' : 0 < -r := by linarith
  have e2 : (2 / u ^ 2).im = 4 * (-u.re) * u.im / normSq u ^ 2 := by rw [im_two_sq]; ring
  have hre' : 0 < -u.re := by linarith
  rw [e1, e2]
  refine ⟨by positivity, ?_⟩
  rw [abs_of_nonneg (by positivity), ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  have h2 : -u.re * -r ≤ normSq u := by
    rw [normSq_apply]
    nlinarith [mul_nonneg hre'.le (show 0 ≤ -u.re - -r by linarith), sq_nonneg u.im]
  have h3 : 0 ≤ 4 * u.im * normSq u := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h2 h3]

/-- The logarithm of the distance to the trajectory of a real point is an integral of the flow. -/
theorem log_sub {z x : ℂ} {T : ℝ} {u v : ℝ → ℂ} (hu : IsForwardSol W z T u) (hv : IsForwardSol W x T v)
    (hs : ∀ t ∈ Icc (0 : ℝ) T, u t - v t ∈ slitPlane) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ T) :
    IntervalIntegrable (fun s => 2 / (u s * v s)) volume a b ∧
      Complex.log (u b - v b) = Complex.log (u a - v a) - ∫ s in a..b, 2 / (u s * v s) := by
  have hI : ∀ {t}, t ∈ Icc a b → t ∈ Icc (0 : ℝ) T := fun ht => ⟨ha.trans ht.1, ht.2.trans hb⟩
  have hne : ∀ t ∈ Icc (0 : ℝ) T, u t ≠ 0 ∧ v t ≠ 0 := fun t ht => ⟨(hu.2 t ht).1, (hv.2 t ht).1⟩
  have hc : ContinuousOn (fun s => 2 / (u s * v s)) (Icc a b) :=
    (continuousOn_const.div (hu.1.mul hv.1) fun t ht =>
      mul_ne_zero (hne t ht).1 (hne t ht).2).mono fun t ht => hI ht
  have hi : IntervalIntegrable (fun s => 2 / (u s * v s)) volume a b := by
    apply ContinuousOn.intervalIntegrable; rwa [uIcc_of_le hab]
  refine ⟨hi, ?_⟩
  have hD : ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt (fun s => Complex.log (u s - v s)) (-(2 / (u t * v t))) (Icc 0 T) t := by
    intro t ht
    have h1 := (hasDerivWithinAt_shift hu ht).sub (hasDerivWithinAt_shift hv ht)
    have e : (fun s => u s + (W s : ℂ)) - (fun s => v s + (W s : ℂ)) = fun s => u s - v s := by
      funext s; simp
    rw [e] at h1
    have h2 := h1.clog_real (hs t ht)
    convert h2 using 1
    have h3 := (hne t ht).1
    have h4 := (hne t ht).2
    have h5 : u t - v t ≠ 0 := slitPlane_ne_zero (hs t ht)
    field_simp
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab
    (fun t ht => ((hD t (hI ht)).continuousWithinAt).mono fun s hs => hI hs)
    (fun t ht => (hD t (hI (Ioo_subset_Icc_self ht))).mono_of_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds (ha.trans_lt ht.1) (ht.2.trans_le hb)))) hi.neg
  rw [intervalIntegral.integral_neg] at h
  linear_combination -h

/-- The change of the derivative lift between two times is at most twice the change of the angle seen
from the trajectory of the real point. -/
theorem lift_le {z x : ℂ} {T : ℝ} {u : ℝ → ℂ} {v : ℝ → ℝ} (hu : IsForwardSol W z T u)
    (hv : IsForwardSol W x T fun t => (v t : ℂ)) (huT : ∀ t ∈ Icc (0 : ℝ) T, 0 < (u t).im)
    (hvT : ∀ t ∈ Icc (0 : ℝ) T, v t < 0) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
    (hre : ∀ t ∈ Icc a b, (u t).re ≤ v t) :
    |(∫ s in a..b, 2 / u s ^ 2).im| ≤ 2 * (arg (u a - v a) - arg (u b - v b)) := by
  have hs : ∀ t ∈ Icc (0 : ℝ) T, u t - (v t : ℂ) ∈ slitPlane := fun t ht =>
    Or.inr (by simpa using (huT t ht).ne')
  have hI : ∀ {t}, t ∈ Icc a b → t ∈ Icc (0 : ℝ) T := fun ht => ⟨ha.trans ht.1, ht.2.trans hb⟩
  obtain ⟨hi, he⟩ := log_sub hu hv hs ha hab hb
  have hi1 : IntervalIntegrable (fun s => 2 / u s ^ 2) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact (continuousOn_const.div (hu.1.pow 2) fun t ht => pow_ne_zero 2 (hu.2 t ht).1).mono
      fun t ht => hI ht
  have him := congrArg Complex.im he
  rw [Complex.sub_im, Complex.log_im, Complex.log_im] at him
  have e1 : ∀ f : ℝ → ℂ, IntervalIntegrable f volume a b →
      (∫ s in a..b, f s).im = ∫ s in a..b, (f s).im := fun f hf =>
    (Complex.imCLM.intervalIntegral_comp_comm hf).symm
  have h1 : ∫ s in a..b, 2 * (2 / (u s * (v s : ℂ))).im = 2 * (arg (u a - v a) - arg (u b - v b)) := by
    rw [intervalIntegral.integral_const_mul, ← e1 _ hi]; linarith
  rw [e1 _ hi1, ← h1]
  have hii : ∀ f : ℝ → ℂ, IntervalIntegrable f volume a b →
      IntervalIntegrable (fun s => (f s).im) volume a b := fun f hf => ⟨hf.1.im, hf.2.im⟩
  refine (intervalIntegral.abs_integral_le_integral_abs hab).trans ?_
  refine intervalIntegral.integral_mono_on hab (hii _ hi1).abs ((hii _ hi).const_mul 2) fun t ht => ?_
  exact (im_point (huT t (hI ht)) (hvT t (hI ht)) (hre t ht)).2

/-- The angle seen from the trajectory of a real point left of the driver decreases. -/
theorem arg_anti {z x : ℂ} {T : ℝ} {u : ℝ → ℂ} {v : ℝ → ℝ} (hu : IsForwardSol W z T u)
    (hv : IsForwardSol W x T fun t => (v t : ℂ)) (huT : ∀ t ∈ Icc (0 : ℝ) T, 0 < (u t).im)
    (hvT : ∀ t ∈ Icc (0 : ℝ) T, v t < 0) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    arg (u b - v b) ≤ arg (u a - v a) := by
  have hs : ∀ t ∈ Icc (0 : ℝ) T, u t - (v t : ℂ) ∈ slitPlane := fun t ht =>
    Or.inr (by simpa using (huT t ht).ne')
  have hI : ∀ {t}, t ∈ Icc a b → t ∈ Icc (0 : ℝ) T := fun ht => ⟨ha.trans ht.1, ht.2.trans hb⟩
  obtain ⟨hi, he⟩ := log_sub hu hv hs ha hab hb
  have him := congrArg Complex.im he
  rw [Complex.sub_im, Complex.log_im, Complex.log_im] at him
  have e1 : (∫ s in a..b, 2 / (u s * (v s : ℂ))).im = ∫ s in a..b, Complex.imCLM (2 / (u s * (v s : ℂ))) :=
    (Complex.imCLM.intervalIntegral_comp_comm hi).symm
  rw [e1] at him
  have : 0 ≤ ∫ s in a..b, Complex.imCLM (2 / (u s * (v s : ℂ))) := by
    refine intervalIntegral.integral_nonneg hab fun t ht => ?_
    show 0 ≤ (2 / (u t * (v t : ℂ))).im
    rw [im_two_div, ← div_neg, ← neg_mul]
    have h1 := huT t (hI ht)
    have h2 := hvT t (hI ht)
    have h3 := normSq_nonneg (u t)
    have h4 : 0 ≤ -v t := by linarith
    positivity
  linarith

end IGBlueprint.Lib.N18_1Fin
