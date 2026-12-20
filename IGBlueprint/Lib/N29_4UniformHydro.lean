import IGBlueprint.Lib.N29_4HighRead

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric
open scoped NNReal

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE

/-- A common physical radius bounds the half-capacity of the actual cut. -/
theorem cap_le_half_radius_sq {a : HalfPath} (ha : a.valid) (t : ℝ≥0) {R : ℝ}
    (hK : fillH (a.track t) ⊆ closedBall (0 : ℂ) R) :
    (a.cap t : ℝ) ≤ R^2/2 := by
  have h := HPHull.hcap_le_rad_sq ⟨_,prefix_hull ha t⟩ (x := 0) (by simpa using hK)
  have hc : (HPHull.hcap ⟨fillH (a.track t),prefix_hull ha t⟩ : ℝ) = 2*(a.cap t : ℝ) :=
    (N29_3.two_mul_eq_hcap ha.1 ((n29_3 a ha).1 t) (prefix_hull ha t)).symm
  rw [hc] at h
  linarith

/-- Uniform inverse-radius decay of the actual chart over hulls of bounded radius. -/
theorem uniform_map_decay {a : HalfPath} (ha : a.valid) (t : ℝ≥0) {R : ℝ}
    (hR : 0 < R) (hK : fillH (a.track t) ⊆ closedBall (0 : ℂ) R)
    {z : ℂ} (hz : z ∈ H) (hzR : 4*R ≤ ‖z‖) :
    ‖a.g t z-z‖ ≤ 4*R^2/‖z‖ := by
  have h := (actual_mapOut ha t).norm_sub_sub_hcap_div_le (prefix_hull ha t) (x := 0)
    hR (by simpa using hK) hz (by simpa using hzR)
  have hcap := HPHull.hcap_le_rad_sq ⟨_,prefix_hull ha t⟩ (x := 0) (by simpa using hK)
  have hcap0 := HPHull.hcap_nonneg ⟨_,prefix_hull ha t⟩
  let c := HPHull.hcap ⟨_,prefix_hull ha t⟩
  have hn : 0 < ‖z‖ := by linarith
  have h1 : ‖a.g t z-z-(c : ℂ)/z‖ ≤ 12*R*c/‖z‖^2 := by simpa [c] using h
  have h2 : ‖(c : ℂ)/z‖ ≤ R^2/‖z‖ := by
    rw [norm_div,norm_real,Real.norm_eq_abs,abs_of_nonneg hcap0]
    exact div_le_div_of_nonneg_right hcap hn.le
  have h3 : 12*R*c/‖z‖^2 ≤ 3*R^2/‖z‖ := by
    apply (div_le_iff₀ (sq_pos_of_pos hn)).2
    rw [show 3*R^2/‖z‖*‖z‖^2 = 3*R^2*‖z‖ by field_simp]
    nlinarith [mul_le_mul_of_nonneg_left hcap hR.le,mul_le_mul_of_nonneg_left hzR (sq_nonneg R)]
  calc
    ‖a.g t z-z‖ = ‖(a.g t z-z-(c : ℂ)/z)+(c : ℂ)/z‖ := by rw [sub_add_cancel]
    _ ≤ ‖a.g t z-z-(c : ℂ)/z‖+‖(c : ℂ)/z‖ := norm_add_le _ _
    _ ≤ 3*R^2/‖z‖+R^2/‖z‖ := add_le_add (h1.trans h3) h2
    _ = 4*R^2/‖z‖ := by ring

/-- Cauchy's estimate improves the uniform high derivative bound to
inverse-square decay on the imaginary ray. -/
theorem uniform_high_deriv_decay {a : HalfPath} (ha : a.valid) (t : ℝ≥0) {R r : ℝ}
    (hR : 0 < R) (hK : fillH (a.track t) ⊆ closedBall (0 : ℂ) R) (hr : 8*R < r) :
    ‖deriv (a.g t) (r*I)-1‖ ≤ 16*R^2/r^2 := by
  have hr0 : 0 < r := by linarith
  let z := (r : ℂ)*I
  have hzN : ‖z‖ = r := by simp [z,abs_of_pos hr0]
  have hzIm : z.im = r := by simp [z,mul_im]
  have hnear (u : ℂ) (hu : u ∈ closedBall z (r/2)) : u ∈ H ∧ r/2 ≤ ‖u‖ := by
    rw [mem_closedBall,dist_eq_norm] at hu
    have h1 := norm_sub_norm_le z (z-u)
    rw [sub_sub_cancel,norm_sub_rev,hzN] at h1
    have h2 := abs_im_le_norm (u-z)
    rw [sub_im,hzIm,abs_le] at h2
    exact ⟨by change 0 < u.im; linarith [h2.1],by linarith⟩
  have hsub : closedBall z (r/2) ⊆ a.exterior t := fun u hu => by
    obtain ⟨hH,hN⟩ := hnear u hu
    rw [exterior_eq_fill ha]
    exact ⟨hH,ConformalImage.notMem_of_lt_norm_sub (x := 0) (by simpa using hK) (by simp; linarith)⟩
  have hd : DifferentiableOn ℂ (a.g t) (a.exterior t) := by
    rw [exterior_eq_fill ha]; exact (actual_mapOut ha t).1.1
  have hD : ‖deriv (fun u => a.g t u-u) z‖ ≤ (4*R^2/(r/2))/(r/2) := by
    refine norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity) ?_ ?_
    · refine ((hd.sub differentiableOn_id).mono ?_).diffContOnCl
      rw [closure_ball z (show r/2 ≠ 0 by positivity)]
      exact hsub
    · intro u hu
      obtain ⟨hH,hN⟩ := hnear u (sphere_subset_closedBall hu)
      exact (uniform_map_decay ha t hR hK hH (by linarith)).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hN)
  have hde : deriv (fun u => a.g t u-u) z = deriv (a.g t) z-1 :=
    ((hd.differentiableAt ((exterior_open ha t).mem_nhds (hsub (mem_closedBall_self (by positivity))))).hasDerivAt.sub
      (hasDerivAt_id z)).deriv
  rw [hde] at hD
  convert hD using 1
  ring

end IGBlueprint.Lib.N29_4
