import IGBlueprint.Lib.N29_4PartitionVariation
import IGBlueprint.Lib.N29_4ArgChain
import IGBlueprint.Lib.N29_4WordBound

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric Finset
open scoped NNReal Real

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE

/-- The high mapping coordinate has a deterministic variation bound on
the bounded hull window. -/
theorem high_map_variation {a : HalfPath} (ha : a.valid) {T : ℝ≥0} {R r : ℝ}
    (hR : 0 < R) (hK : fillH (a.track T) ⊆ closedBall (0 : ℂ) R) (hr : 64*R < r) :
    PartitionVariationBound (fun t => a.g t (r*I)) T (R/2) := by
  have hr0 : 0 < r := by linarith
  have hc : Monotone (fun t => (a.cap t : ℝ)/R) := fun s t hst =>
    div_le_div_of_nonneg_right (by exact_mod_cast (n29_3 a ha).2.2.2.1 hst) hR.le
  apply PartitionVariationBound.mono (PartitionVariationBound.of_control (c := fun t => (a.cap t : ℝ)/R) ?_ hc)
  · rw [(n29_3 a ha).2.1,NNReal.coe_zero,zero_div,sub_zero,div_le_iff₀ hR]
    linarith [cap_le_half_radius_sq ha T hK]
  · intro s t hst ht
    rw [←sub_div]
    exact high_map_increment ha hst ht hR hK (by change 0 < ((r : ℂ)*I).im; simpa [mul_im] using hr0)
      (by simp [abs_of_pos hr0]; linarith)

theorem high_deriv_variation {a : HalfPath} (ha : a.valid) {T : ℝ≥0} {R r : ℝ}
    (hR : 0 < R) (hK : fillH (a.track T) ⊆ closedBall (0 : ℂ) R) (hr : 64*R < r) :
    PartitionVariationBound (fun t => deriv (a.g t) (r*I)) T (R/r) := by
  have hr0 : 0 < r := by linarith
  have hc : Monotone (fun t => ((a.cap t : ℝ)/R)/(r/2)) := fun s t hst =>
    div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (by exact_mod_cast (n29_3 a ha).2.2.2.1 hst) hR.le) (by positivity)
  apply PartitionVariationBound.mono (PartitionVariationBound.of_control (c := fun t => ((a.cap t : ℝ)/R)/(r/2)) ?_ hc)
  · rw [(n29_3 a ha).2.1,NNReal.coe_zero,zero_div,zero_div,sub_zero]
    have h : (a.cap T : ℝ)/R ≤ R/2 := (div_le_iff₀ hR).2 (by linarith [cap_le_half_radius_sq ha T hK])
    exact (div_le_div_of_nonneg_right h (by positivity : 0 ≤ r/2)).trans_eq (by ring)
  · intro s t hst ht
    rw [←sub_div,←sub_div]
    exact high_deriv_increment ha hst ht hR hK hr

/-- Any outward-moving real mark with deterministic endpoint bounds has
a quantitative variation bound. -/
theorem signed_mono_variation {f : ℝ≥0 → ℝ} {s : Side} {C : ℝ} {u : ℝ≥0}
    (hmono : Monotone (fun t => s.sign*f t)) (h0 : |f 0| ≤ C) (hT : |f u| ≤ C) :
    PartitionVariationBound f u (2*C) := by
  have hσ : s.sign = 1 ∨ s.sign = -1 := by cases s <;> simp [Side.sign]
  apply PartitionVariationBound.mono (PartitionVariationBound.of_control (c := fun t => s.sign*f t) ?_ hmono)
  · rcases hσ with hσ|hσ
    · simp only [hσ,one_mul]; linarith [(abs_le.1 h0).1,(abs_le.1 hT).2]
    · simp only [hσ,neg_mul,one_mul]; linarith [(abs_le.1 h0).2,(abs_le.1 hT).1]
  · intro a b hab _
    have h := hmono hab
    change s.sign*f a ≤ s.sign*f b at h
    rcases hσ with hσ|hσ
    · rw [hσ,one_mul,one_mul] at h ⊢
      rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.2 h)]
    · rw [hσ] at h ⊢
      rw [Real.norm_eq_abs,abs_of_nonpos (by linarith)]
      linarith

theorem mark_variation {a : HalfPath} (ha : a.valid) {T : ℝ≥0} {R : ℝ} (hR : 0 < R)
    (hK : fillH (a.track T) ⊆ closedBall (0 : ℂ) R) (htrack : a.track T ⊆ closedBall 0 R)
    {s : Side} {x : ℝ} (hx : 0 ≤ s.sign*x) :
    PartitionVariationBound (a.mark s x) T (2*(|x|+6*R)) := by
  have hm := (((n29_3 a ha).2.2.2.2.2.1 s).2.2.2 x hx)
  apply signed_mono_variation (s := s) hm.2.2
  · rw [hm.1]; linarith
  · exact mark_bound ha T hR hK htrack hx

theorem edge_variation {a : HalfPath} (ha : a.valid) {T : ℝ≥0} {R : ℝ} (hR : 0 < R)
    (hK : fillH (a.track T) ⊆ closedBall (0 : ℂ) R) (htrack : a.track T ⊆ closedBall 0 R) (s : Side) :
    PartitionVariationBound (a.edge s) T (12*R) := by
  have hm := ((n29_3 a ha).2.2.2.2.2.1 s)
  have h := signed_mono_variation (s := s) hm.2.2.1 (C := 6*R) (by rw [hm.1,abs_zero]; positivity)
    (edge_bound ha T hR hK htrack s)
  simpa only [show 2*(6*R)=12*R by ring] using h

/-- Embed a real variation coordinate into the complex state. -/
theorem ofReal_variation {f : ℝ≥0 → ℝ} {T : ℝ≥0} {C : ℝ}
    (h : PartitionVariationBound f T C) :
    PartitionVariationBound (fun t => (f t : ℂ)) T C := by
  intro p n hp ht
  simpa only [←Complex.ofReal_sub,norm_real] using h p n hp ht

/-- A remote point's argument relative to any real moving mark is of
bounded variation with a uniform quantitative bound. -/
theorem high_moving_arg_variation {a : HalfPath} (ha : a.valid) {T : ℝ≥0} {R B r C : ℝ}
    (hR : 0 < R) (hK : fillH (a.track T) ⊆ closedBall (0 : ℂ) R)
    {v : ℝ≥0 → ℝ} (hv : ∀ t ≤ T, |v t| ≤ B) (hvV : PartitionVariationBound v T C)
    (hr : 64*R+8*B+2 < r) :
    PartitionVariationBound (fun t => (a.g t (r*I)-v t).arg) T ((4/r)*(R/2+C)) := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hv T le_rfl)
  have hr0 : 0 < r := by linarith
  have hr' : 64*R < r := by linarith
  let z := (r : ℂ)*I
  have hzN : ‖z‖ = r := by simp [z,abs_of_pos hr0]
  have hzH : z ∈ H := by change 0 < z.im; simpa [z,mul_im] using hr0
  let f := fun t => a.g t z-(v t : ℂ)
  have hf (t : ℝ≥0) (ht : t ≤ T) : r/2 ≤ (f t).im ∧ ‖f t-z‖ ≤ R+B := by
    have hKt : fillH (a.track t) ⊆ closedBall (0 : ℂ) R :=
      (fillH_mono (image_mono (Icc_subset_Icc_right ht))).trans hK
    have h := (actual_mapOut ha t).norm_sub_le_of_four_mul_le (prefix_hull ha t) (x := 0) hR
      (by simpa using hKt) hzH (by simp [hzN]; linarith)
    have hi := abs_im_le_norm (a.g t z-z)
    rw [sub_im,show z.im = r by simp [z,mul_im]] at hi
    refine ⟨?_,?_⟩
    · change r/2 ≤ (a.g t z-(v t:ℂ)).im
      rw [sub_im,ofReal_im,sub_zero]
      linarith [(abs_le.1 (hi.trans h)).1]
    · change ‖a.g t z-(v t:ℂ)-z‖ ≤ R+B
      rw [show a.g t z-(v t:ℂ)-z = (a.g t z-z)-(v t:ℂ) by ring]
      exact (norm_sub_le _ _).trans (by simpa using add_le_add h (hv t ht))
  have hfv : PartitionVariationBound f T (R/2+C) :=
    (high_map_variation ha hR hK hr').sub (ofReal_variation hvV)
  apply hfv.map (L := 4/r) (by positivity)
  intro s t hst ht
  have hs := hf s (hst.trans ht)
  have ht' := hf t ht
  have hn : r/2 ≤ ‖f s‖ := hs.1.trans ((le_abs_self _).trans (abs_im_le_norm _))
  have hdiff : ‖f t-f s‖ ≤ 2*(R+B) := by
    rw [show f t-f s = (f t-z)-(f s-z) by ring]
    exact (norm_sub_le _ _).trans (by linarith [hs.2,ht'.2])
  have hh := arg_increment_bound (show 0 < (f s).im by linarith [hs.1])
    (show 0 < (f t).im by linarith [ht'.1]) (by linarith)
  change ‖(f t).arg-(f s).arg‖ ≤ _
  rw [Real.norm_eq_abs]
  exact hh.trans ((div_le_div_of_nonneg_left (by positivity) (by positivity) hn).trans_eq (by ring))

/-- The derivative argument has bounded variation at remote points,
with its actual calibration at infinity. -/
theorem high_deriv_arg_variation {a : HalfPath} (ha : a.valid) {T : ℝ≥0} {R r : ℝ}
    (hR : 0 < R) (hK : fillH (a.track T) ⊆ closedBall (0 : ℂ) R) (hr : 64*R < r) :
    PartitionVariationBound (fun t => a.argDeriv t (r*I)) T (4*(R/r)) := by
  have hr0 : 0 < r := by linarith
  let f := fun t => deriv (a.g t) (r*I)
  have hf (t : ℝ≥0) (ht : t ≤ T) : ‖f t-1‖ ≤ 1/8 := by
    have hKt : fillH (a.track t) ⊆ closedBall (0 : ℂ) R :=
      (fillH_mono (image_mono (Icc_subset_Icc_right ht))).trans hK
    exact (high_deriv_bound ha t hR hKt (by linarith)).trans ((div_le_iff₀ hr0).2 (by linarith))
  have he (t : ℝ≥0) (ht : t ≤ T) : a.argDeriv t (r*I) = (f t).arg :=
    high_arg_eq ha t hR ((fillH_mono (image_mono (Icc_subset_Icc_right ht))).trans hK) (by linarith)
  apply (high_deriv_variation ha hR hK hr).map (L := 4) (by norm_num)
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
