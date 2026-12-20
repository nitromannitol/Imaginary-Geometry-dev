import IGBlueprint.Lib.N29_4PlaneVariation
import IGBlueprint.Lib.N29_4GreenVariation
import IGBlueprint.Lib.N29_4MixedGreen

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric Finset
open scoped NNReal Real ComplexConjugate

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE

theorem high_heightloss_variation_at {a : HalfPath} (ha : a.valid) {T : ℝ≥0} {R : ℝ} {z : ℂ}
    (hR : 0 < R) (hK : fillH (a.track T) ⊆ closedBall (0 : ℂ) R) (hr : 64*R < z.im) :
    PartitionVariationBound (fun t => 2*(z.im-(a.g t z).im)) T R := by
  have h := (high_map_variation_at ha hR hK hr).map (g := fun t => (a.g t z).im)
    (L := 1) (by norm_num) (fun s t _ _ => by rw [Real.norm_eq_abs,one_mul,←sub_im]; exact abs_im_le_norm _)
  have h' := ((PartitionVariationBound.const (T := T) z.im).sub h).smul (2:ℝ)
  convert h' using 1
  · rfl
  · norm_num; ring


theorem high_green_diagonal_variation_at {a : HalfPath} (ha : a.valid) {T : ℝ≥0} {R : ℝ} {z : ℂ}
    (hR : 0 < R) (hK : fillH (a.track T) ⊆ closedBall (0 : ℂ) R) (hr : 64*R+2 < z.im) :
    PartitionVariationBound (fun t => actualGreenDiff a t z z) T (3*R/z.im) := by
  have hr0 : 0 < z.im := by linarith
  have hr' : 64*R < z.im := by linarith
  let g := fun t => a.g t z
  let d := fun t => deriv (a.g t) z
  have hg (t : ℝ≥0) (ht : t ≤ T) : z.im/2 ≤ (g t).im := by
    have hKt : fillH (a.track t) ⊆ closedBall (0 : ℂ) R :=
      (fillH_mono (image_mono (Icc_subset_Icc_right ht))).trans hK
    exact high_map_im_at ha t hR hKt (by linarith)
  have hd (t : ℝ≥0) (ht : t ≤ T) : 1/2 ≤ ‖d t‖ := by
    have hKt : fillH (a.track t) ⊆ closedBall (0 : ℂ) R :=
      (fillH_mono (image_mono (Icc_subset_Icc_right ht))).trans hK
    have h := (high_deriv_bound_at ha t hR hKt (show 8*R < z.im by linarith)).trans
      ((div_le_iff₀ hr0).2 (show 2*R ≤ (1/4)*z.im by linarith))
    have h' := norm_sub_norm_le (1:ℂ) (d t)
    rw [norm_one,norm_sub_rev] at h'
    change ‖d t-1‖ ≤ 1/4 at h
    linarith
  have h1 := (high_map_variation_at ha hR hK hr').map (g := fun t => Real.log (g t).im)
    (L := 2/z.im) (by positivity) (fun s t hst ht => by
      rw [Real.norm_eq_abs]
      refine (log_increment_bound (by positivity : 0 < z.im/2) (hg s (hst.trans ht)) (hg t ht)).trans ?_
      rw [←sub_im,show |(g t-g s).im|/(z.im/2) = (2/z.im)*|(g t-g s).im| by ring]
      exact mul_le_mul_of_nonneg_left (abs_im_le_norm _) (by positivity))
  have h2 := (high_deriv_variation_at ha hR hK hr').map (g := fun t => Real.log ‖d t‖)
    (L := 2) (by norm_num) (fun s t hst ht => by
      rw [Real.norm_eq_abs]
      refine (log_increment_bound (by norm_num : 0 < (1:ℝ)/2) (hd s (hst.trans ht)) (hd t ht)).trans ?_
      rw [show |‖d t‖-‖d s‖|/(1/2) = 2*|‖d t‖-‖d s‖| by ring]
      exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le _ _) (by norm_num))
  have h := ((PartitionVariationBound.const (T := T) (Real.log z.im)).sub h1).add h2
  apply PartitionVariationBound.mono (C := 0+(2/z.im)*(R/2)+2*(R/z.im)) ?_ (by ring_nf; exact le_rfl)
  intro p n hp hpt
  have he (k : ℕ) (hk : k ≤ n) : actualGreenDiff a (p k) z z =
      Real.log z.im-Real.log (g (p k)).im+Real.log ‖d (p k)‖ := by
    have hz := high_survives_at ha hR hK (show 8*R+2 < z.im by linarith)
      ((hp hk).trans hpt) (mem_closedBall_self zero_le_one)
    rw [actualGreenDiff_diagonal ha _ hz]
  calc
    ∑ k ∈ range n, ‖actualGreenDiff a (p (k+1)) z z-actualGreenDiff a (p k) z z‖ =
        ∑ k ∈ range n, ‖(Real.log z.im-Real.log (g (p (k+1))).im+Real.log ‖d (p (k+1))‖)-
          (Real.log z.im-Real.log (g (p k)).im+Real.log ‖d (p k)‖)‖ := by
          exact sum_congr rfl fun k hk => by rw [he _ (mem_range.1 hk),he _ (mem_range.1 hk).le]
    _ ≤ _ := h p n hp hpt


theorem uniform_green_mixed_at {a : HalfPath} (ha : a.valid) (t : ℝ≥0)
    {R r : ℝ} {y : ℂ} (hR : 0 < R) (hK : fillH (a.track t) ⊆ closedBall (0 : ℂ) R)
    (hs : 8*R+2 < y.im) (hr : 8*R+4*‖y‖+2 < r) :
    |r*actualGreenDiff a t (r*I) y| ≤ 16*(‖y‖+R) := by
  have hs0 : 0 < y.im := by linarith
  have hr0 : 0 < r := by linarith [norm_nonneg y]
  let z := (r : ℂ)*I
  have hzN : ‖z‖ = r := by simp [z,abs_of_pos hr0]
  have hyn : y.im ≤ ‖y‖ := (le_abs_self _).trans (abs_im_le_norm _)
  have hzH : z ∈ H := by change 0 < z.im; simpa [z,mul_im] using hr0
  have hyH : y ∈ H := hs0
  have hz' : z ∈ a.exterior t := highBump_survives ha hR hK (show 8*R+2 < r by linarith) le_rfl (mem_closedBall_self zero_le_one)
  have hy' : y ∈ a.exterior t := high_survives_at ha hR hK hs le_rfl (mem_closedBall_self zero_le_one)
  have hg := actual_mapOut ha t
  have hK0 := prefix_hull ha t
  have hgz := hg.norm_sub_le_of_four_mul_le hK0 (x := 0) hR (by simpa using hK) hzH
    (by simpa [hzN] using (show 4*R ≤ r by linarith))
  have hgy := hg.norm_sub_le_of_four_mul_le hK0 (x := 0) hR (by simpa using hK) hyH
    (by simp; linarith)
  have h1 : r/2 ≤ ‖a.g t z‖ := by
    have h := norm_sub_norm_le z (a.g t z)
    rw [hzN,norm_sub_rev] at h
    linarith
  have h2 : ‖a.g t y‖ ≤ ‖y‖+R := by
    have h := norm_sub_norm_le (a.g t y) y
    
    linarith
  have hne : z ≠ y := by intro h; have hh := congrArg norm h; rw [hzN] at hh; linarith
  have hb := greenH_remote_bound (y := y) (norm_pos_iff.1 (by rw [hzN]; exact hr0))
    (by rw [hzN]; linarith)
  have hb' := greenH_remote_bound (z := a.g t z) (y := a.g t y)
    (norm_pos_iff.1 (by linarith)) (by linarith)
  change |r*actualGreenDiff a t z y| ≤ _
  rw [actualGreenDiff_eq ha t hz' hy' hne,abs_mul,abs_of_pos hr0,sub_eq_add_neg]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) hr0.le).trans ?_
  rw [abs_neg]
  have h3 : |QuantumZipper.greenH z y| ≤ 4*‖y‖/r := by simpa [hzN] using hb
  have h4 : |QuantumZipper.greenH (a.g t z) (a.g t y)| ≤ 8*(‖y‖+R)/r := by
    refine hb'.trans ((div_le_div_of_nonneg_left (by positivity) (by positivity) h1).trans ?_)
    rw [show 4*‖a.g t y‖/(r/2) = 8*‖a.g t y‖/r by ring]
    exact div_le_div_of_nonneg_right (by linarith) hr0.le
  calc
    r*(|QuantumZipper.greenH z y|+|QuantumZipper.greenH (a.g t z) (a.g t y)|) ≤
      r*(4*‖y‖/r+8*(‖y‖+R)/r) := mul_le_mul_of_nonneg_left (add_le_add h3 h4) hr0.le
    _ = 4*‖y‖+8*(‖y‖+R) := by field_simp
    _ ≤ 16*(‖y‖+R) := by linarith


theorem actual_green_mixed_limit_at {a : HalfPath} (ha : a.valid) (t : ℝ≥0) {y : ℂ}
    (hs : y ∈ a.exterior t) :
    Tendsto (fun r : ℝ => r*actualGreenDiff a t (r*I) y) atTop
      (𝓝 (2*(y.im-(a.g t y).im))) := by
  have h := actual_green_first ha t (y)
  obtain ⟨R,hR,hK⟩ := bounded_prefix_radius ha t
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (max (8*R+2) y.im)] with r hr
  have hz := highBump_survives ha hR hK (show 8*R+2 < r from (le_max_left _ _).trans_lt hr)
    (t := t) le_rfl (mem_closedBall_self zero_le_one)
  have hne : (r : ℂ)*I ≠ y := by
    intro he
    have hh := congrArg im he
    simp [mul_im] at hh
    linarith [le_max_right (8*R+2) y.im]
  rw [actualGreenDiff_eq ha t hz hs hne]


end IGBlueprint.Lib.N29_4
