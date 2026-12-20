import IGBlueprint.Lib.N29_4HighPlane

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric Finset
open scoped NNReal Real

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE

theorem high_map_variation_at {a : HalfPath} (ha : a.valid) {T : ℝ≥0} {R : ℝ} {z : ℂ}
    (hR : 0 < R) (hK : fillH (a.track T) ⊆ closedBall (0 : ℂ) R) (hr : 64*R < z.im) :
    PartitionVariationBound (fun t => a.g t z) T (R/2) := by
  have hr0 : 0 < z.im := by linarith
  have hc : Monotone (fun t => (a.cap t : ℝ)/R) := fun s t hst =>
    div_le_div_of_nonneg_right (by exact_mod_cast (n29_3 a ha).2.2.2.1 hst) hR.le
  apply PartitionVariationBound.mono (PartitionVariationBound.of_control (c := fun t => (a.cap t : ℝ)/R) ?_ hc)
  · rw [(n29_3 a ha).2.1,NNReal.coe_zero,zero_div,sub_zero,div_le_iff₀ hR]
    linarith [cap_le_half_radius_sq ha T hK]
  · intro s t hst ht
    rw [←sub_div]
    exact high_map_increment ha hst ht hR hK (by change 0 < z.im; exact hr0)
      (by linarith [(le_abs_self z.im).trans (abs_im_le_norm z)])


theorem high_deriv_variation_at {a : HalfPath} (ha : a.valid) {T : ℝ≥0} {R : ℝ} {z : ℂ}
    (hR : 0 < R) (hK : fillH (a.track T) ⊆ closedBall (0 : ℂ) R) (hr : 64*R < z.im) :
    PartitionVariationBound (fun t => deriv (a.g t) z) T (R/z.im) := by
  have hr0 : 0 < z.im := by linarith
  have hc : Monotone (fun t => ((a.cap t : ℝ)/R)/(z.im/2)) := fun s t hst =>
    div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (by exact_mod_cast (n29_3 a ha).2.2.2.1 hst) hR.le) (by positivity)
  apply PartitionVariationBound.mono (PartitionVariationBound.of_control (c := fun t => ((a.cap t : ℝ)/R)/(z.im/2)) ?_ hc)
  · rw [(n29_3 a ha).2.1,NNReal.coe_zero,zero_div,zero_div,sub_zero]
    have h : (a.cap T : ℝ)/R ≤ R/2 := (div_le_iff₀ hR).2 (by linarith [cap_le_half_radius_sq ha T hK])
    exact (div_le_div_of_nonneg_right h (by positivity : 0 ≤ z.im/2)).trans_eq (by ring)
  · intro s t hst ht
    rw [←sub_div,←sub_div]
    exact high_deriv_increment_at ha hst ht hR hK hr


theorem high_moving_arg_variation_at {a : HalfPath} (ha : a.valid) {T : ℝ≥0} {R B C : ℝ} {z : ℂ}
    (hR : 0 < R) (hK : fillH (a.track T) ⊆ closedBall (0 : ℂ) R)
    {v : ℝ≥0 → ℝ} (hv : ∀ t ≤ T, |v t| ≤ B) (hvV : PartitionVariationBound v T C)
    (hr : 64*R+8*B+2 < z.im) :
    PartitionVariationBound (fun t => (a.g t z-v t).arg) T ((4/z.im)*(R/2+C)) := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hv T le_rfl)
  have hr0 : 0 < z.im := by linarith
  have hr' : 64*R < z.im := by linarith
  have hzN : z.im ≤ ‖z‖ := (le_abs_self _).trans (abs_im_le_norm _)
  have hzH : z ∈ H := hr0
  let f := fun t => a.g t z-(v t : ℂ)
  have hf (t : ℝ≥0) (ht : t ≤ T) : z.im/2 ≤ (f t).im ∧ ‖f t-z‖ ≤ R+B := by
    have hKt : fillH (a.track t) ⊆ closedBall (0 : ℂ) R :=
      (fillH_mono (image_mono (Icc_subset_Icc_right ht))).trans hK
    have h := (actual_mapOut ha t).norm_sub_le_of_four_mul_le (prefix_hull ha t) (x := 0) hR
      (by simpa using hKt) hzH (by simp; linarith)
    have hi := abs_im_le_norm (a.g t z-z)
    rw [sub_im] at hi
    refine ⟨?_,?_⟩
    · change z.im/2 ≤ (a.g t z-(v t:ℂ)).im
      rw [sub_im,ofReal_im,sub_zero]
      linarith [(abs_le.1 (hi.trans h)).1]
    · change ‖a.g t z-(v t:ℂ)-z‖ ≤ R+B
      rw [show a.g t z-(v t:ℂ)-z = (a.g t z-z)-(v t:ℂ) by ring]
      exact (norm_sub_le _ _).trans (by simpa using add_le_add h (hv t ht))
  have hfv : PartitionVariationBound f T (R/2+C) :=
    (high_map_variation_at ha hR hK hr').sub (ofReal_variation hvV)
  apply hfv.map (L := 4/z.im) (by positivity)
  intro s t hst ht
  have hs := hf s (hst.trans ht)
  have ht' := hf t ht
  have hn : z.im/2 ≤ ‖f s‖ := hs.1.trans ((le_abs_self _).trans (abs_im_le_norm _))
  have hdiff : ‖f t-f s‖ ≤ 2*(R+B) := by
    rw [show f t-f s = (f t-z)-(f s-z) by ring]
    exact (norm_sub_le _ _).trans (by linarith [hs.2,ht'.2])
  have hh := arg_increment_bound (show 0 < (f s).im by linarith [hs.1])
    (show 0 < (f t).im by linarith [ht'.1]) (by linarith)
  change ‖(f t).arg-(f s).arg‖ ≤ _
  rw [Real.norm_eq_abs]
  exact hh.trans ((div_le_div_of_nonneg_left (by positivity) (by positivity) hn).trans_eq (by ring))


theorem high_deriv_arg_variation_at {a : HalfPath} (ha : a.valid) {T : ℝ≥0} {R : ℝ} {z : ℂ}
    (hR : 0 < R) (hK : fillH (a.track T) ⊆ closedBall (0 : ℂ) R) (hr : 64*R < z.im) :
    PartitionVariationBound (fun t => a.argDeriv t z) T (4*(R/z.im)) := by
  have hr0 : 0 < z.im := by linarith
  let f := fun t => deriv (a.g t) z
  have hf (t : ℝ≥0) (ht : t ≤ T) : ‖f t-1‖ ≤ 1/8 := by
    have hKt : fillH (a.track t) ⊆ closedBall (0 : ℂ) R :=
      (fillH_mono (image_mono (Icc_subset_Icc_right ht))).trans hK
    exact (high_deriv_bound_at ha t hR hKt (by linarith)).trans ((div_le_iff₀ hr0).2 (by linarith))
  have he (t : ℝ≥0) (ht : t ≤ T) : a.argDeriv t z = (f t).arg :=
    high_arg_eq_at ha t hR ((fillH_mono (image_mono (Icc_subset_Icc_right ht))).trans hK) (by linarith)
  apply (high_deriv_variation_at ha hR hK hr).map (L := 4) (by norm_num)
  intro s t hst ht
  rw [he s (hst.trans ht),he t ht]
  have h1 := hf s (hst.trans ht)
  have h2 := hf t ht
  have hpos (u : ℝ≥0) (hu : u ≤ T) : 0 < (f u).re := by
    have h := abs_re_le_norm (f u-1)
    rw [sub_re,one_re] at h
    linarith [(abs_le.1 (h.trans (hf u hu))).1]
  have hn : 1/2 ≤ ‖f s‖ := by
    have h := norm_sub_norm_le (1:ℂ) (f s)
    rw [norm_one,norm_sub_rev] at h
    linarith
  have hd : ‖f t-f s‖ ≤ 1/4 := by
    rw [show f t-f s = (f t-1)-(f s-1) by ring]
    exact (norm_sub_le _ _).trans (by linarith)
  have hh := arg_increment_bound_right (hpos s (hst.trans ht)) (hpos t ht) (by linarith)
  change ‖(f t).arg-(f s).arg‖ ≤ _
  rw [Real.norm_eq_abs]
  exact hh.trans ((div_le_div_of_nonneg_left (by positivity) (by norm_num) hn).trans_eq (by ring))


end IGBlueprint.Lib.N29_4
