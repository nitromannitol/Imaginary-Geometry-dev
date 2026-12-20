import IGBlueprint.Lib.N4_1TransportRect

/-! Taylor bounds on a closed real interval in the reflected chart.
There is no need to extend the spatial chart to all real arguments. -/
set_option autoImplicit false
noncomputable section
open Set
namespace IGBlueprint.Lib.N4_1

theorem abs_diff_slope {x y K : ℝ} {f d : ℝ → ℝ}
    (hd : ∀ z ∈ uIcc x y, HasDerivAt f (d z) z)
    (hk : ∀ z ∈ uIcc x y, |d z| ≤ K) :
    |f y - f x| ≤ K * |y-x| := by
  have h := real_slice_bound (f := f) (D := d) (M := K)
    (a := min x y) (b := max x y)
    (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
    (fun z hz => hd z (Ioo_subset_Icc_self hz))
    (fun z hz => by rw [Real.norm_eq_abs]; exact hk z hz)
    (right_mem_uIcc (a := x) (b := y)) left_mem_uIcc
  simpa only [Real.dist_eq] using h

theorem spatial_remainder {x y K : ℝ} {f d h j : ℝ → ℝ}
    (hf : ∀ z ∈ uIcc x y, HasDerivAt f (d z) z)
    (hd : ∀ z ∈ uIcc x y, HasDerivAt d (2*h z) z)
    (hj : ∀ z ∈ uIcc x y, HasDerivAt h (j z) z)
    (hk : ∀ z ∈ uIcc x y, |j z| ≤ K) (hK : 0 ≤ K) :
    |f y - f x - d x * (y-x) - h x * (y-x)^2| ≤ 2*K*|y-x|^3 := by
  let r := fun z => d z - d x - 2*h x*(z-x)
  have hr (z : ℝ) (hz : z ∈ uIcc x y) :
      HasDerivAt r (2*(h z - h x)) z := by
    have e := ((hd z hz).sub_const (d x)).sub
      (((hasDerivAt_id' z).sub_const x).const_mul (2*h x))
    exact e.congr_deriv (by ring)
  have hrb (z : ℝ) (hz : z ∈ uIcc x y) : |2*(h z - h x)| ≤ 2*K*|y-x| := by
    have hs := uIcc_subset_uIcc_left hz
    have hl := abs_diff_slope (fun t ht => hj t (hs ht)) (fun t ht => hk t (hs ht))
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (hl.trans (mul_le_mul_of_nonneg_left (abs_sub_left_of_mem_uIcc hz) hK)) (by norm_num)
  have hr' (z : ℝ) (hz : z ∈ uIcc x y) : |r z| ≤ 2*K*|y-x|^2 := by
    have hs := uIcc_subset_uIcc_left hz
    have hl := abs_diff_slope (fun t ht => hr t (hs ht)) (fun t ht => hrb t (hs ht))
    rw [show r x = 0 by simp [r],sub_zero] at hl
    rw [sq,← mul_assoc]
    exact hl.trans (mul_le_mul_of_nonneg_left (abs_sub_left_of_mem_uIcc hz) (by positivity))
  let g := fun z => f z - d x*(z-x) - h x*(z-x)^2
  have hg (z : ℝ) (hz : z ∈ uIcc x y) : HasDerivAt g (r z) z := by
    have e := (hasDerivAt_id' z).sub_const x
    exact (((hf z hz).sub (e.const_mul (d x))).sub
      ((e.pow 2).const_mul (h x))).congr_deriv (by simp only [r];ring)
  have e := abs_diff_slope hg hr'
  rw [show g x = f x by simp [g],show g y - f x =
    f y - f x - d x * (y-x) - h x * (y-x)^2 by unfold g;ring] at e
  exact e.trans_eq (by ring)

end IGBlueprint.Lib.N4_1
