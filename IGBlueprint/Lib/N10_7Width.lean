import Mathlib

set_option autoImplicit false
noncomputable section

open Set

/-! The squared width of an interval around the driver grows at rate at least sixteen. -/

namespace IGBlueprint.Lib.N10_7

/-- Two boundary images on opposite sides of the driver, both following the
chordal Loewner flow. -/
theorem sq_width_growth {X Y W : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hX : ∀ t ∈ Icc 0 T, HasDerivWithinAt X (2 / (X t - W t)) (Icc 0 T) t)
    (hY : ∀ t ∈ Icc 0 T, HasDerivWithinAt Y (2 / (Y t - W t)) (Icc 0 T) t)
    (hXW : ∀ t ∈ Icc 0 T, W t < X t) (hYW : ∀ t ∈ Icc 0 T, Y t < W t) :
    (X 0 - Y 0) ^ 2 + 16 * T ≤ (X T - Y T) ^ 2 := by
  set F : ℝ → ℝ := fun t => (X t - Y t) ^ 2 - 16 * t with hF
  have hd : ∀ t ∈ Icc 0 T, HasDerivWithinAt F
      (2 * (X t - Y t) * (2 / (X t - W t) - 2 / (Y t - W t)) - 16) (Icc 0 T) t := by
    intro t ht
    have h1 := ((hX t ht).sub (hY t ht)).pow 2
    have h2 := (hasDerivWithinAt_id t (Icc 0 T)).const_mul (16 : ℝ)
    have h3 := h1.sub h2
    refine h3.congr_deriv ?_
    simp
  have hmono : MonotoneOn F (Icc 0 T) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T)
      (fun t ht => (hd t ht).continuousWithinAt)
      (f' := fun t => 2 * (X t - Y t) * (2 / (X t - W t) - 2 / (Y t - W t)) - 16)
      (fun t ht => (hd t (interior_subset ht)).mono interior_subset) fun t ht => ?_
    have ht' := interior_subset ht
    have hp : 0 < X t - W t := sub_pos.2 (hXW t ht')
    have hq : 0 < W t - Y t := sub_pos.2 (hYW t ht')
    have hsum : X t - Y t = (X t - W t) + (W t - Y t) := by ring
    have hYW' : Y t - W t = -(W t - Y t) := by ring
    rw [sub_nonneg, hsum, hYW', div_neg, sub_neg_eq_add]
    have key : 2 * ((X t - W t) + (W t - Y t)) *
        (2 / (X t - W t) + 2 / (W t - Y t)) =
        4 * ((X t - W t) + (W t - Y t)) ^ 2 / ((X t - W t) * (W t - Y t)) := by
      field_simp
      ring
    rw [key, le_div_iff₀ (mul_pos hp hq)]
    nlinarith [sq_nonneg ((X t - W t) - (W t - Y t))]
  have h := hmono (left_mem_Icc.2 hT) (right_mem_Icc.2 hT) hT
  simp only [hF, mul_zero, sub_zero] at h
  linarith

/-- If the width starts above `4r` and stays at most `16r`, the time is `O(r²)`. -/
theorem time_le_of_width {X Y W : ℝ → ℝ} {T r : ℝ} (hT : 0 ≤ T) (hr : 0 ≤ r)
    (hX : ∀ t ∈ Icc 0 T, HasDerivWithinAt X (2 / (X t - W t)) (Icc 0 T) t)
    (hY : ∀ t ∈ Icc 0 T, HasDerivWithinAt Y (2 / (Y t - W t)) (Icc 0 T) t)
    (hXW : ∀ t ∈ Icc 0 T, W t < X t) (hYW : ∀ t ∈ Icc 0 T, Y t < W t)
    (h0 : 4 * r ≤ X 0 - Y 0) (h1 : X T - Y T ≤ 16 * r) : T ≤ 15 * r ^ 2 := by
  have h := sq_width_growth hT hX hY hXW hYW
  have hw : 0 ≤ X T - Y T := by
    have := hXW T (right_mem_Icc.2 hT)
    have := hYW T (right_mem_Icc.2 hT)
    linarith
  nlinarith [mul_le_mul h0 h0 (by positivity) (le_trans (by positivity) h0),
    mul_le_mul h1 h1 hw (by positivity : (0 : ℝ) ≤ 16 * r)]

end IGBlueprint.Lib.N10_7
