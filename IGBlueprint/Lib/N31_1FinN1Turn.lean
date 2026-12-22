import IGBlueprint.Lib.N27_1Q3
import IGBlueprint.Lib.N27_1FinDsA

/-!
# Node 31.1, piece N1: the rotations of the half-plane about the seed

`rot s z = (z + s) / (1 - s z)` fixes `i`, keeps the half-plane, and has the inverse `rot (-s)`. Its derivative has the
argument `lft s z = - 2 arg (1 - s z)`, which vanishes on the real line near `0`. `null_turns`: for a real point `x` and
a null set `N`, almost no rotation takes a point of `N` to `x`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N31_1FinN1

open IGBlueprint IGBlueprint.Lib

/-- The rotation about `i`. -/
def rot (s : ℝ) (z : ℂ) : ℂ := (z + s) / (1 - s * z)

/-- The argument of the derivative. -/
def lft (s : ℝ) (z : ℂ) : ℝ := -2 * (1 - s * z).arg

theorem den_re {s : ℝ} (hs : |s| ≤ 1 / 8) {z : ℂ} (hz : ‖z‖ < 4) : 0 < (1 - s * z).re := by
  have h1 : (1 - s * z).re = 1 - s * z.re := by simp
  have h2 : |s * z.re| ≤ 1 / 8 * 4 := by
    rw [abs_mul]
    exact mul_le_mul hs ((Complex.abs_re_le_norm z).trans hz.le) (abs_nonneg _) (by norm_num)
  have h3 := (abs_le.1 h2).2
  rw [h1]; linarith

theorem den_ne {s : ℝ} (hs : |s| ≤ 1 / 8) {z : ℂ} (hz : ‖z‖ < 4) : (1 - s * z : ℂ) ≠ 0 := fun h => by
  have h1 := den_re hs hz
  rw [h] at h1
  simp at h1

theorem den_slit {s : ℝ} (hs : |s| ≤ 1 / 8) {z : ℂ} (hz : ‖z‖ < 4) : (1 - s * z : ℂ) ∈ Complex.slitPlane :=
  Or.inl (den_re hs hz)

theorem rot_I (s : ℝ) : rot s Complex.I = Complex.I := by
  have h : (1 - s * Complex.I : ℂ) ≠ 0 := fun h => by
    have := congrArg Complex.re h
    simp at this
  unfold rot
  rw [div_eq_iff h]
  linear_combination (s : ℂ) * Complex.I_mul_I

theorem rot_real (s x : ℝ) : rot s (x : ℂ) = (((x + s) / (1 - s * x) : ℝ) : ℂ) := by
  unfold rot; push_cast; ring

/-- The inverse rotation. -/
theorem rot_rot {s : ℝ} {z : ℂ} (h : (1 - s * z : ℂ) ≠ 0) :
    (1 - ((-s : ℝ) : ℂ) * rot s z = (1 + s ^ 2) / (1 - s * z)) ∧ rot (-s) (rot s z) = z := by
  have h1 : (1 + (s : ℂ) ^ 2) ≠ 0 := by
    rw [show (1 + (s : ℂ) ^ 2) = ((1 + s ^ 2 : ℝ) : ℂ) by push_cast; ring]
    exact Complex.ofReal_ne_zero.2 (by positivity)
  have h2 : (1 - ((-s : ℝ) : ℂ) * rot s z = (1 + s ^ 2) / (1 - s * z)) := by
    unfold rot; push_cast; field_simp; ring
  refine ⟨h2, ?_⟩
  have h3 : rot (-s) (rot s z) = (rot s z + ((-s : ℝ) : ℂ)) / (1 - ((-s : ℝ) : ℂ) * rot s z) := rfl
  have h4 : rot s z + ((-s : ℝ) : ℂ) = z * ((1 + s ^ 2) / (1 - s * z)) := by
    have h5 : rot s z * (1 - s * z) = z + s := div_mul_cancel₀ _ h
    rw [mul_div_assoc', eq_div_iff h, add_mul, h5]
    push_cast; ring
  rw [h3, h2, h4, mul_div_assoc, div_self (div_ne_zero h1 h), mul_one]

theorem rot_im (s : ℝ) (z : ℂ) : (rot s z).im = z.im * (1 + s ^ 2) / Complex.normSq (1 - s * z) := by
  unfold rot
  rw [Complex.div_im]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
    Complex.add_re, Complex.sub_im, Complex.one_im, Complex.mul_im]
  ring

theorem rot_H {s : ℝ} (hs : |s| ≤ 1 / 8) {z : ℂ} (hz : ‖z‖ < 4) (h : z ∈ H) : rot s z ∈ H := by
  show 0 < (rot s z).im
  rw [rot_im]
  have h1 : 0 < z.im := h
  have h2 := Complex.normSq_pos.2 (den_ne hs hz)
  positivity

theorem rot_norm {s : ℝ} (hs : |s| ≤ 1 / 8) {z : ℂ} (hz : ‖z‖ < 2) : ‖rot s z‖ < 3 := by
  have h0 : ‖(s : ℂ)‖ ≤ 1 / 8 := by rwa [Complex.norm_real, Real.norm_eq_abs]
  have h1 : ‖z + s‖ < 2 + 1 / 8 := (norm_add_le _ _).trans_lt (by linarith)
  have h2 : ‖(s : ℂ) * z‖ ≤ 1 / 8 * 2 := by
    rw [norm_mul]; exact mul_le_mul h0 hz.le (norm_nonneg _) (by norm_num)
  have h3 : 3 / 4 ≤ ‖(1 - s * z : ℂ)‖ := by
    have := norm_sub_norm_le (1 : ℂ) (s * z)
    rw [norm_one] at this; linarith
  unfold rot
  rw [norm_div, div_lt_iff₀ (by linarith)]
  linarith

theorem rot_deriv {s : ℝ} {z : ℂ} (h : (1 - s * z : ℂ) ≠ 0) :
    HasDerivAt (rot s) ((1 + s ^ 2) / (1 - s * z) ^ 2) z := by
  have h1 : HasDerivAt (fun w : ℂ => w + s) 1 z := (hasDerivAt_id z).add_const _
  have h2 : HasDerivAt (fun w : ℂ => 1 - s * w) (-(s * 1)) z := ((hasDerivAt_id z).const_mul (s : ℂ)).const_sub 1
  refine (h1.div h2 h).congr_deriv ?_
  congr 1
  ring

theorem halfDisk_norm {r : ℝ} {z : ℂ} (h : z ∈ halfDisk r) : ‖z‖ < r := mem_ball_zero_iff.1 h.2

theorem rot_diff {s r : ℝ} (hs : |s| ≤ 1 / 8) (hr : r ≤ 4) : DifferentiableOn ℂ (rot s) (halfDisk r) := fun _ hz =>
  (rot_deriv (den_ne hs ((halfDisk_norm hz).trans_le hr))).differentiableAt.differentiableWithinAt

theorem rot_inj {s r : ℝ} (hs : |s| ≤ 1 / 8) (hr : r ≤ 4) : InjOn (rot s) (halfDisk r) := fun z hz w hw h => by
  rw [← (rot_rot (den_ne hs ((halfDisk_norm hz).trans_le hr))).2, h,
    (rot_rot (den_ne hs ((halfDisk_norm hw).trans_le hr))).2]

theorem lft_cont {s : ℝ} (hs : |s| ≤ 1 / 8) {z : ℂ} (hz : ‖z‖ < 4) : ContinuousAt (lft s) z := by
  have h1 : ContinuousAt (fun w : ℂ => 1 - s * w) z := by fun_prop
  exact ((Complex.continuousAt_arg (den_slit hs hz)).comp (f := fun w : ℂ => 1 - s * w) h1).const_mul _

theorem lft_lift {s r : ℝ} (hs : |s| ≤ 1 / 8) (hr : r ≤ 4) : Lift (halfDisk r) (rot s) (lft s) := by
  refine ⟨fun z hz => (lft_cont hs ((halfDisk_norm hz).trans_le hr)).continuousWithinAt, fun z hz => ?_⟩
  have h0 := den_ne hs ((halfDisk_norm hz).trans_le hr)
  rw [(rot_deriv h0).deriv]
  set w : ℂ := 1 - s * z with hw
  have hp : (0 : ℝ) < 1 + s ^ 2 := by positivity
  have h1 : (1 + (s : ℂ) ^ 2) = ((1 + s ^ 2 : ℝ) : ℂ) := by push_cast; ring
  have h2 : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h0)
  refine ⟨div_ne_zero (h1 ▸ Complex.ofReal_ne_zero.2 hp.ne') (pow_ne_zero _ h0), ?_⟩
  have h3 : cis (lft s z) * w ^ 2 = (‖w‖ : ℂ) ^ 2 := by
    have h4 := Complex.norm_mul_exp_arg_mul_I w
    have h5 : cis (lft s z) * Complex.exp (w.arg * Complex.I) ^ 2 = 1 := by
      unfold cis
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]
      have : ((lft s z : ℝ) : ℂ) * Complex.I + ((2 : ℕ) : ℂ) * (w.arg * Complex.I) = 0 := by
        unfold lft; push_cast; ring
      rw [this, Complex.exp_zero]
    calc cis (lft s z) * w ^ 2 = cis (lft s z) * ((‖w‖ : ℂ) * Complex.exp (w.arg * Complex.I)) ^ 2 := by rw [h4]
      _ = (‖w‖ : ℂ) ^ 2 * (cis (lft s z) * Complex.exp (w.arg * Complex.I) ^ 2) := by ring
      _ = _ := by rw [h5, mul_one]
  rw [norm_div, norm_pow, h1, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
  push_cast
  rw [div_mul_eq_mul_div, div_eq_div_iff (pow_ne_zero _ h0) (pow_ne_zero _ h2), mul_assoc, h3]

/-- The arguments of a rotation and of its inverse add to zero. -/
theorem lft_rot {s : ℝ} (hs : |s| ≤ 1 / 8) {z : ℂ} (hz : ‖z‖ < 4) : lft (-s) (rot s z) + lft s z = 0 := by
  have h0 := den_ne hs hz
  have hp : (0 : ℝ) < 1 + s ^ 2 := by positivity
  have h1 : (1 - ((-s : ℝ) : ℂ) * rot s z).arg = -(1 - s * z : ℂ).arg := by
    rw [(rot_rot h0).1, div_eq_mul_inv, show (1 + (s : ℂ) ^ 2) = ((1 + s ^ 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.arg_real_mul _ hp, Complex.arg_inv, ite_eq_right]
    exact fun h => absurd h (Complex.mem_slitPlane_iff_arg.1 (den_slit hs hz)).1
  unfold lft
  rw [h1]; ring

theorem lft_real {s x : ℝ} (hs : |s| ≤ 1 / 8) (hx : |x| < 4) : lft s (x : ℂ) = 0 := by
  have h1 := den_re hs (z := (x : ℂ)) (by rwa [Complex.norm_real, Real.norm_eq_abs])
  have h2 : (1 - s * x : ℂ) = ((1 - s * x : ℝ) : ℂ) := by push_cast; ring
  unfold lft
  rw [h2, Complex.arg_ofReal_of_nonneg, mul_zero]
  rw [h2, Complex.ofReal_re] at h1
  exact h1.le

/-- **For a fixed point almost no rotation brings a point of a null set there.** -/
theorem null_turns {N : Set ℝ} (hN : volume N = 0) (y : ℝ) :
    volume {s : ℝ | 1 + s * y ≠ 0 ∧ (y - s) / (1 + s * y) ∈ N} = 0 := by
  set D : Set ℝ := {x | 1 + y * x ≠ 0} with hD
  have h1 : DifferentiableOn ℝ (fun x : ℝ => (y - x) / (1 + y * x)) (N ∩ D) := fun x hx => by
    have h5 : DifferentiableAt ℝ (fun x : ℝ => y - x) x := by fun_prop
    have h6 : DifferentiableAt ℝ (fun x : ℝ => 1 + y * x) x := by fun_prop
    exact (h5.div h6 hx.2).differentiableWithinAt
  refine measure_mono_null ?_ (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume h1
    (measure_mono_null inter_subset_left hN))
  rintro s ⟨h2, h3⟩
  have hp : (0 : ℝ) < 1 + y ^ 2 := by positivity
  set q := (y - s) / (1 + s * y) with hq
  have hq' : q * (1 + s * y) = y - s := div_mul_cancel₀ _ h2
  have h4 : 1 + y * q ≠ 0 := by
    have h5 : (1 + y * q) * (1 + s * y) = 1 + y ^ 2 := by linear_combination y * hq'
    exact fun h => hp.ne' (by rw [← h5, h, zero_mul])
  refine ⟨q, ⟨h3, h4⟩, ?_⟩
  show (y - q) / (1 + y * q) = s
  rw [div_eq_iff h4]
  linear_combination -hq'

end IGBlueprint.Lib.N31_1FinN1
