import IGBlueprint.Lib.N29_4HighStateVariation
import IGBlueprint.Lib.N29_4GreenDiagonal

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric Finset
open scoped NNReal Real

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE

/-- A logarithm has a uniform Lipschitz bound on any positive ray
separated from zero. -/
theorem log_increment_bound {x y δ : ℝ} (hδ : 0 < δ) (hx : δ ≤ x) (hy : δ ≤ y) :
    |Real.log y-Real.log x| ≤ |y-x|/δ := by
  have hle (x y : ℝ) (hx : δ ≤ x) (hy : δ ≤ y) (hxy : x ≤ y) :
      |Real.log y-Real.log x| ≤ |y-x|/δ := by
    have hx0 := hδ.trans_le hx
    have hy0 := hδ.trans_le hy
    rw [abs_of_nonneg (sub_nonneg.2 (Real.strictMonoOn_log.monotoneOn hx0 hy0 hxy)),
      abs_of_nonneg (sub_nonneg.2 hxy),←Real.log_div hy0.ne' hx0.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hy0 hx0)).trans ?_
    rw [show y/x-1 = (y-x)/x by field_simp]
    exact div_le_div_of_nonneg_left (sub_nonneg.2 hxy) hδ hx
  rcases le_total x y with h | h
  · exact hle x y hx hy h
  · rw [abs_sub_comm (Real.log y),abs_sub_comm y]
    exact hle y x hy hx h

/-- The imaginary height lost by a remote point has bounded variation
on the bounded physical-prefix window. -/
theorem high_heightloss_variation {a : HalfPath} (ha : a.valid) {T : ℝ≥0} {R r : ℝ}
    (hR : 0 < R) (hK : fillH (a.track T) ⊆ closedBall (0 : ℂ) R) (hr : 64*R < r) :
    PartitionVariationBound (fun t => 2*(r-(a.g t (r*I)).im)) T R := by
  have h := (high_map_variation ha hR hK hr).map (g := fun t => (a.g t (r*I)).im)
    (L := 1) (by norm_num) (fun s t _ _ => by rw [Real.norm_eq_abs,one_mul,←sub_im]; exact abs_im_le_norm _)
  have h' := ((PartitionVariationBound.const (T := T) r).sub h).smul (2:ℝ)
  convert h' using 1
  · rfl
  · norm_num; ring

/-- The regular diagonal Green decrement has bounded variation on a
remote surviving point throughout the bounded hull window. -/
theorem high_green_diagonal_variation {a : HalfPath} (ha : a.valid) {T : ℝ≥0} {R r : ℝ}
    (hR : 0 < R) (hK : fillH (a.track T) ⊆ closedBall (0 : ℂ) R) (hr : 64*R+2 < r) :
    PartitionVariationBound (fun t => actualGreenDiff a t (r*I) (r*I)) T (3*R/r) := by
  have hr0 : 0 < r := by linarith
  have hr' : 64*R < r := by linarith
  let g := fun t => a.g t (r*I)
  let d := fun t => deriv (a.g t) (r*I)
  have hg (t : ℝ≥0) (ht : t ≤ T) : r/2 ≤ (g t).im := by
    have hKt : fillH (a.track t) ⊆ closedBall (0 : ℂ) R :=
      (fillH_mono (image_mono (Icc_subset_Icc_right ht))).trans hK
    have h := (actual_mapOut ha t).norm_sub_le_of_four_mul_le (prefix_hull ha t) (x := 0) hR
      (by simpa using hKt) (show (r : ℂ)*I ∈ H by change 0 < ((r : ℂ)*I).im; simpa [mul_im] using hr0)
      (by simp [abs_of_pos hr0]; linarith)
    have hi := abs_im_le_norm (a.g t (r*I)-(r : ℂ)*I)
    simp only [sub_im,mul_im,ofReal_re,I_im,mul_one,ofReal_im,I_re,zero_mul,add_zero] at hi
    change r/2 ≤ (a.g t (r*I)).im
    linarith [(abs_le.1 (hi.trans h)).1]
  have hd (t : ℝ≥0) (ht : t ≤ T) : 1/2 ≤ ‖d t‖ := by
    have hKt : fillH (a.track t) ⊆ closedBall (0 : ℂ) R :=
      (fillH_mono (image_mono (Icc_subset_Icc_right ht))).trans hK
    have h := (high_deriv_bound ha t hR hKt (show 8*R < r by linarith)).trans
      ((div_le_iff₀ hr0).2 (show 2*R ≤ (1/4)*r by linarith))
    have h' := norm_sub_norm_le (1:ℂ) (d t)
    rw [norm_one,norm_sub_rev] at h'
    change ‖d t-1‖ ≤ 1/4 at h
    linarith
  have h1 := (high_map_variation ha hR hK hr').map (g := fun t => Real.log (g t).im)
    (L := 2/r) (by positivity) (fun s t hst ht => by
      rw [Real.norm_eq_abs]
      refine (log_increment_bound (by positivity : 0 < r/2) (hg s (hst.trans ht)) (hg t ht)).trans ?_
      rw [←sub_im,show |(g t-g s).im|/(r/2) = (2/r)*|(g t-g s).im| by ring]
      exact mul_le_mul_of_nonneg_left (abs_im_le_norm _) (by positivity))
  have h2 := (high_deriv_variation ha hR hK hr').map (g := fun t => Real.log ‖d t‖)
    (L := 2) (by norm_num) (fun s t hst ht => by
      rw [Real.norm_eq_abs]
      refine (log_increment_bound (by norm_num : 0 < (1:ℝ)/2) (hd s (hst.trans ht)) (hd t ht)).trans ?_
      rw [show |‖d t‖-‖d s‖|/(1/2) = 2*|‖d t‖-‖d s‖| by ring]
      exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le _ _) (by norm_num))
  have h := ((PartitionVariationBound.const (T := T) (Real.log r)).sub h1).add h2
  apply PartitionVariationBound.mono (C := 0+(2/r)*(R/2)+2*(R/r)) ?_ (by ring_nf; exact le_rfl)
  intro p n hp hpt
  have he (k : ℕ) (hk : k ≤ n) : actualGreenDiff a (p k) (r*I) (r*I) =
      Real.log r-Real.log (g (p k)).im+Real.log ‖d (p k)‖ := by
    have hz := highBump_survives ha hR hK (show 8*R+2 < r by linarith)
      ((hp hk).trans hpt) (mem_closedBall_self zero_le_one)
    rw [actualGreenDiff_diagonal ha _ hz]
    simp [g,d,mul_im]
  calc
    ∑ k ∈ range n, ‖actualGreenDiff a (p (k+1)) (r*I) (r*I)-actualGreenDiff a (p k) (r*I) (r*I)‖ =
        ∑ k ∈ range n, ‖(Real.log r-Real.log (g (p (k+1))).im+Real.log ‖d (p (k+1))‖)-
          (Real.log r-Real.log (g (p k)).im+Real.log ‖d (p k)‖)‖ := by
          exact sum_congr rfl fun k hk => by rw [he _ (mem_range.1 hk),he _ (mem_range.1 hk).le]
    _ ≤ _ := h p n hp hpt

end IGBlueprint.Lib.N29_4
