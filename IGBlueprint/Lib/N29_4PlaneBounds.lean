import IGBlueprint.Lib.N29_4PlaneRead
import IGBlueprint.Lib.N29_4PlaneGreen

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric Finset
open scoped NNReal Real

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE

/-- A unit bump in the high half-plane. -/
def highBumpAt (z : ℂ) (hz : 1 < z.im) : HTest :=
  GFF.bumpTest z zero_lt_one (by
    intro u hu
    rw [mem_closedBall,dist_eq_norm] at hu
    have hi := (abs_im_le_norm (u-z)).trans hu
    rw [sub_im] at hi
    change 0 < u.im
    linarith [(abs_le.1 hi).1])

def forceMeanBound (q : ℝ) (w : Word) (b E : ℝ) : ℝ :=
  |b|+|(Real.sqrt q)⁻¹| *(2+absTotal w .left+absTotal w .right+2*E)*π+|chi q| *π

theorem forceMeanBound_nonneg (q : ℝ) (w : Word) (b : ℝ) {E : ℝ} (hE : 0 ≤ E) :
    0 ≤ forceMeanBound q w b E := by
  unfold forceMeanBound
  positivity [absTotal_nonneg w .left,absTotal_nonneg w .right]

theorem weightedArgs_bound (a : HalfPath) (w : Word) (s : Side) (t : ℝ≥0) (z : ℂ) :
    |a.weightedArgs w s t z| ≤ absTotal w s*π := by
  unfold HalfPath.weightedArgs absTotal
  dsimp
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_arg_le_pi _) (abs_nonneg _)

theorem high_mean_bound_at {a : HalfPath} (ha : a.valid) (q : ℝ) (w : Word) (b : ℝ)
    (t : ℝ≥0) (W e : ℝ) {R E : ℝ} {z : ℂ} (hR : 0 < R)
    (hK : fillH (a.track t) ⊆ closedBall (0 : ℂ) R) (hr : 8*R < z.im) (he : |e| ≤ E) :
    |a.forceMean q w b t W e z| ≤ forceMeanBound q w b E := by
  have h1 := weightedArgs_bound a w .left t (a.g t z)
  have h2 := weightedArgs_bound a w .right t (a.g t z)
  have h3 := abs_arg_le_pi (a.g t z-W)
  have h4 := abs_arg_sub_arg_lt (a.g t z-a.edge .right t) (a.g t z-a.edge .left t)
  have h5 := abs_arg_le_pi (deriv (a.g t) z)
  unfold HalfPath.forceMean forceMeanBound
  dsimp only
  rw [high_arg_eq_at ha t hR hK hr]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left h5 (abs_nonneg _))
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  apply add_le_add_right
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have h6 := abs_add_le (2*(a.g t z-W).arg)
    (a.weightedArgs w .left t (a.g t z)+a.weightedArgs w .right t (a.g t z))
  have h7 := abs_add_le (2*(a.g t z-W).arg+
    (a.weightedArgs w .left t (a.g t z)+a.weightedArgs w .right t (a.g t z)))
    (e*((a.g t z-a.edge .right t).arg-(a.g t z-a.edge .left t).arg))
  have h8 := (abs_add_le _ _).trans (add_le_add h1 h2)
  rw [abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))] at h6
  rw [abs_mul] at h7
  calc
    _ ≤ |2*(a.g t z-W).arg|+|a.weightedArgs w .left t (a.g t z)+a.weightedArgs w .right t (a.g t z)|+
      |e| *|(a.g t z-a.edge .right t).arg-(a.g t z-a.edge .left t).arg| := by
        rw [abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
        linarith
    _ ≤ _ := by
      rw [abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
      have h10 := mul_le_mul he h4.le (abs_nonneg _) ((abs_nonneg _).trans he)
      nlinarith

/-- A uniform diagonal bound for any high observation point. -/
theorem high_diagonal_bound_at {a : HalfPath} (ha : a.valid) (t : ℝ≥0) {R : ℝ} {z : ℂ}
    (hR : 0 < R) (hK : fillH (a.track t) ⊆ closedBall (0 : ℂ) R) (hr : 8*R+2 < z.im) :
    |actualGreenDiff a t z z| ≤ 6*R/z.im := by
  have hr0 : 0 < z.im := by linarith
  have hz := high_survives_at ha hR hK hr le_rfl (mem_closedBall_self zero_le_one)
  have h1 := high_map_im_at ha t hR hK (by linarith : 8*R < z.im)
  have h2 := (abs_im_le_norm (a.g t z-z)).trans (high_map_move_at ha t hR hK (by linarith : 8*R < z.im))
  rw [sub_im] at h2
  have h3 := high_deriv_bound_at ha t hR hK (by linarith : 8*R < z.im)
  have h4 := (abs_norm_sub_norm_le (deriv (a.g t) z) 1).trans h3
  rw [norm_one] at h4
  have hsmall : 2*R/z.im ≤ 1/2 := (div_le_iff₀ hr0).2 (by linarith)
  have h5 : 1/2 ≤ ‖deriv (a.g t) z‖ := by linarith [(abs_le.1 (h4.trans hsmall)).1]
  have hL : |Real.log z.im-Real.log (a.g t z).im| ≤ R/(z.im/2) :=
     (log_increment_bound (by positivity : 0 < z.im/2) h1 (by linarith : z.im/2 ≤ z.im)).trans
    (div_le_div_of_nonneg_right (by rwa [abs_sub_comm]) (by positivity : 0 ≤ z.im/2))
  have hD : |Real.log ‖deriv (a.g t) z‖-Real.log 1| ≤ (2*R/z.im)/(1/2) :=
     (log_increment_bound (by norm_num : 0 < (1:ℝ)/2) (by norm_num : (1:ℝ)/2 ≤ 1) h5).trans
    (div_le_div_of_nonneg_right h4 (by norm_num : 0 ≤ (1:ℝ)/2))
  rw [actualGreenDiff_diagonal ha t hz]
  refine (abs_add_le _ _).trans ?_
  rw [Real.log_one,sub_zero] at hD
  calc
    _ ≤ R/(z.im/2)+(2*R/z.im)/(1/2) := add_le_add hL hD
    _ = _ := by ring

end IGBlueprint.Lib.N29_4
