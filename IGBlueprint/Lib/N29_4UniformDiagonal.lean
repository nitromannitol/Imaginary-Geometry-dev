import IGBlueprint.Lib.N29_4UniformHydro
import IGBlueprint.Lib.N29_4ShiftRead
import IGBlueprint.Lib.N29_4GreenDiagonal

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric
open scoped NNReal

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE

/-- A real logarithm is Lipschitz from one on the interval of radius one half. -/
private theorem abs_log_bound {x : ℝ} (hx : |x-1| ≤ 1/2) :
    |Real.log x| ≤ 2*|x-1| := by
  have hx' := abs_le.1 hx
  have hp : 0 < x := by linarith
  have h1 := Real.log_le_sub_one_of_pos hp
  have h2 := Real.log_le_sub_one_of_pos (inv_pos.2 hp)
  rw [Real.log_inv] at h2
  have h3 : x⁻¹-1 ≤ 2*|x-1| := by
    rw [inv_eq_one_div,sub_le_iff_le_add,div_le_iff₀ hp]
    have h4 := neg_abs_le (x-1)
    nlinarith [mul_nonneg (abs_nonneg (x-1)) (show 0 ≤ 2*x-1 by linarith)]
  exact abs_le.2 ⟨by linarith,by linarith [le_abs_self (x-1),abs_nonneg (x-1)]⟩

/-- The diagonal Green decrement, rescaled by height squared, is uniformly
bounded over every family of hulls in a fixed physical radius. -/
theorem uniform_green_diagonal {a : HalfPath} (ha : a.valid) (t : ℝ≥0)
    {R r : ℝ} (hR : 0 < R) (hK : fillH (a.track t) ⊆ closedBall (0 : ℂ) R)
    (hr : 8*R+2 < r) :
    |r^2*actualGreenDiff a t (r*I) (r*I)| ≤ 40*R^2 := by
  have hr0 : 0 < r := by linarith
  let z := (r : ℂ)*I
  have hzN : ‖z‖ = r := by simp [z,abs_of_pos hr0]
  have hzIm : z.im = r := by simp [z,mul_im]
  have hzH : z ∈ H := by change 0 < z.im; rw [hzIm]; exact hr0
  have hz := highBump_survives ha hR hK hr le_rfl (mem_closedBall_self zero_le_one)
  change z ∈ a.exterior t at hz
  have hg := uniform_map_decay ha t hR hK hzH (by rw [hzN]; linarith)
  rw [hzN] at hg
  have hD := uniform_high_deriv_decay ha t hR hK (show 8*R < r by linarith)
  change ‖deriv (a.g t) z-1‖ ≤ 16*R^2/r^2 at hD
  have hδ : |(a.g t z).im/r-1| ≤ 4*R^2/r^2 := by
    rw [show (a.g t z).im/r-1 = ((a.g t z).im-r)/r by field_simp,abs_div,abs_of_pos hr0]
    apply (div_le_iff₀ hr0).2
    have hi := abs_im_le_norm (a.g t z-z)
    rw [sub_im,hzIm] at hi
    exact hi.trans (hg.trans_eq (by field_simp))
  have hδ' : |‖deriv (a.g t) z‖-1| ≤ 16*R^2/r^2 := by
    have he := abs_norm_sub_norm_le (deriv (a.g t) z) 1
    simpa using he.trans hD
  have hsmall : 16*R^2/r^2 ≤ 1/2 := by
    apply (div_le_iff₀ (sq_pos_of_pos hr0)).2
    nlinarith
  have hsmall' : 4*R^2/r^2 ≤ 16*R^2/r^2 := by
    exact div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg r)
  have h1 := (abs_log_bound (hδ.trans (hsmall'.trans hsmall))).trans
    (mul_le_mul_of_nonneg_left hδ (by norm_num : 0 ≤ (2 : ℝ)))
  have h2 := (abs_log_bound (hδ'.trans hsmall)).trans
    (mul_le_mul_of_nonneg_left hδ' (by norm_num : 0 ≤ (2 : ℝ)))
  have hpos : 0 < (a.g t z).im := (actual_mapOut ha t).1.2.mapsTo
    (by change z ∈ H \ fillH (a.track t); rwa [←exterior_eq_fill ha])
  change |r^2*actualGreenDiff a t z z| ≤ _
  rw [actualGreenDiff_diagonal ha t hz,hzIm,
    show Real.log r-Real.log (a.g t z).im = -Real.log ((a.g t z).im/r) by
      rw [Real.log_div hpos.ne' hr0.ne']; ring,abs_mul,abs_of_nonneg (sq_nonneg r)]
  calc
    r^2*|-Real.log ((a.g t z).im/r)+Real.log ‖deriv (a.g t) z‖| ≤
      r^2*(|Real.log ((a.g t z).im/r)|+|Real.log ‖deriv (a.g t) z‖|) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg r)
        simpa only [abs_neg] using abs_add_le (-Real.log ((a.g t z).im/r)) (Real.log ‖deriv (a.g t) z‖)
    _ ≤ r^2*(2*(4*R^2/r^2)+2*(16*R^2/r^2)) :=
      mul_le_mul_of_nonneg_left (add_le_add h1 h2) (sq_nonneg r)
    _ = 40*R^2 := by field_simp; norm_num

end IGBlueprint.Lib.N29_4
