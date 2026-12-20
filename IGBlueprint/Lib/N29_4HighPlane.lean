import IGBlueprint.Lib.N29_4HighStateVariation

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric Finset
open scoped NNReal Real

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE

theorem high_deriv_bound_at {a : HalfPath} (ha : a.valid) (t : ℝ≥0) {R : ℝ} {z : ℂ} (hR : 0 < R)
    (hK : fillH (a.track t) ⊆ closedBall (0 : ℂ) R) (hr : 8*R < z.im) :
    ‖deriv (a.g t) z-1‖ ≤ 2*R/z.im := by
  have hK0 := prefix_hull ha t
  have hg := actual_mapOut ha t
  let r := z.im
  have hr0 : 0 < r := (by positivity : 0 < 8*R).trans hr
  have hzN : r ≤ ‖z‖ := (le_abs_self _).trans (abs_im_le_norm _)
  have hzIm : z.im = r := rfl
  have hnear (u : ℂ) (hu : u ∈ closedBall z (r/2)) : u ∈ H ∧ 4*R ≤ ‖u‖ := by
    rw [mem_closedBall,dist_eq_norm] at hu
    have h1 := norm_sub_norm_le z (z-u)
    rw [sub_sub_cancel,norm_sub_rev] at h1
    have h2 := abs_im_le_norm (u-z)
    rw [sub_im,hzIm,abs_le] at h2
    exact ⟨by change 0 < u.im; linarith [h2.1],by dsimp [r] at *; linarith⟩
  have hsub : closedBall z (r/2) ⊆ a.exterior t := fun u hu => by
    obtain ⟨hH,hN⟩ := hnear u hu
    rw [exterior_eq_fill ha]
    exact ⟨hH,ConformalImage.notMem_of_lt_norm_sub (x := 0) (by simpa using hK) (by simp; linarith)⟩
  have hd : DifferentiableOn ℂ (a.g t) (a.exterior t) := by
    rw [exterior_eq_fill ha]; exact hg.1.1
  have hD : ‖deriv (fun u => a.g t u-u) z‖ ≤ R/(r/2) := by
    refine norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity) ?_ ?_
    · refine ((hd.sub differentiableOn_id).mono ?_).diffContOnCl
      rw [closure_ball z (show r/2 ≠ 0 by positivity)]
      exact hsub
    · intro u hu
      obtain ⟨hH,hN⟩ := hnear u (sphere_subset_closedBall hu)
      exact hg.norm_sub_le_of_four_mul_le hK0 (x := 0) hR (by simpa using hK) hH (by simpa using hN)
  have hde : deriv (fun u => a.g t u-u) z = deriv (a.g t) z-1 :=
    ((hd.differentiableAt ((exterior_open ha t).mem_nhds (hsub (mem_closedBall_self (by positivity))))).hasDerivAt.sub
      (hasDerivAt_id z)).deriv
  rw [hde] at hD
  change ‖deriv (a.g t) z-1‖ ≤ 2*R/r
  convert hD using 1 <;> ring


theorem high_deriv_increment_at {a : HalfPath} (ha : a.valid) {T s t : ℝ≥0}
    (hst : s ≤ t) (ht : t ≤ T) {R : ℝ} {z : ℂ} (hR : 0 < R)
    (hK : fillH (a.track T) ⊆ closedBall (0 : ℂ) R) (hr : 64*R < z.im) :
    ‖deriv (a.g t) z-deriv (a.g s) z‖ ≤
      (((a.cap t : ℝ)-(a.cap s : ℝ))/R)/(z.im/2) := by
  let r := z.im
  have hr0 : 0 < r := by dsimp [r]; linarith
  have hzN : r ≤ ‖z‖ := (le_abs_self _).trans (abs_im_le_norm _)
  have hzIm : z.im = r := rfl
  have hnear (u : ℂ) (hu : u ∈ closedBall z (r/2)) : u ∈ H ∧ 32*R ≤ ‖u‖ := by
    rw [mem_closedBall,dist_eq_norm] at hu
    have h1 := norm_sub_norm_le z (z-u)
    rw [sub_sub_cancel,norm_sub_rev] at h1
    have h2 := abs_im_le_norm (u-z)
    rw [sub_im,hzIm,abs_le] at h2
    exact ⟨by change 0 < u.im; linarith [h2.1],by dsimp [r] at *; linarith⟩
  have hsub (v : ℝ≥0) (hv : v ≤ T) : closedBall z (r/2) ⊆ a.exterior v := fun u hu => by
    obtain ⟨hH,hN⟩ := hnear u hu
    have hKv : fillH (a.track v) ⊆ closedBall (0 : ℂ) R := (fillH_mono (image_mono (Icc_subset_Icc_right hv))).trans hK
    rw [exterior_eq_fill ha]
    exact ⟨hH,ConformalImage.notMem_of_lt_norm_sub (x := 0) (by simpa using hKv) (by simp; linarith)⟩
  have hd (v : ℝ≥0) : DifferentiableOn ℂ (a.g v) (a.exterior v) := by
    rw [exterior_eq_fill ha]; exact (actual_mapOut ha v).1.1
  have hD : ‖deriv (fun u => a.g t u-a.g s u) z‖ ≤ (((a.cap t : ℝ)-(a.cap s : ℝ))/R)/(r/2) := by
    refine norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity) ?_ ?_
    · refine ((hd t).mono ?_ |>.sub ((hd s).mono ?_)).diffContOnCl
      · rw [closure_ball z (show r/2 ≠ 0 by positivity)]; exact hsub t ht
      · rw [closure_ball z (show r/2 ≠ 0 by positivity)]; exact hsub s (hst.trans ht)
    · intro u hu
      obtain ⟨hH,hN⟩ := hnear u (sphere_subset_closedBall hu)
      exact high_map_increment ha hst ht hR hK hH hN
  have hde : deriv (fun u => a.g t u-a.g s u) z = deriv (a.g t) z-deriv (a.g s) z :=
    ((hd t).differentiableAt ((exterior_open ha t).mem_nhds (hsub t ht (mem_closedBall_self (by positivity))))).hasDerivAt.sub
      ((hd s).differentiableAt ((exterior_open ha s).mem_nhds (hsub s (hst.trans ht) (mem_closedBall_self (by positivity))))).hasDerivAt |>.deriv
  rwa [hde] at hD


/-- Every point of a sufficiently high horizontal half-plane survives,
together with its unit bump. -/
theorem high_survives_at {a : HalfPath} (ha : a.valid) {T : ℝ≥0} {R : ℝ} {z : ℂ}
    (hR : 0 < R) (hK : fillH (a.track T) ⊆ closedBall (0 : ℂ) R) (hr : 8*R+2 < z.im)
    {t : ℝ≥0} (ht : t ≤ T) : closedBall z 1 ⊆ a.exterior t := by
  intro u hu
  rw [mem_closedBall,dist_eq_norm] at hu
  have hlow : z.im-1 ≤ u.im := by
    have h := (abs_le.1 ((abs_im_le_norm (u-z)).trans hu)).1
    rw [sub_im] at h
    linarith
  rw [exterior_eq_fill ha]
  refine ⟨by change 0 < u.im; linarith,?_⟩
  intro h
  have hn := hK ((fillH_mono (image_mono (Icc_subset_Icc_right ht))) h)
  rw [mem_closedBall,dist_zero_right] at hn
  linarith [(le_abs_self u.im).trans (abs_im_le_norm u)]

theorem high_arg_eq_at {a : HalfPath} (ha : a.valid) (t : ℝ≥0) {R : ℝ} {z : ℂ}
    (hR : 0 < R) (hK : fillH (a.track t) ⊆ closedBall (0 : ℂ) R) (hr : 8*R < z.im) :
    a.argDeriv t z = (deriv (a.g t) z).arg := by
  let S : Set ℂ := {v | 8*R < v.im}
  have hS : IsPreconnected S := (convex_halfSpace_im_gt (8*R)).isPreconnected
  have hsub : S ⊆ a.exterior t := by
    intro v hv
    change 8*R < v.im at hv
    rw [exterior_eq_fill ha]
    refine ⟨by change 0 < v.im; linarith,?_⟩
    intro he
    have h := hK he
    rw [mem_closedBall,dist_zero_right] at h
    linarith [(le_abs_self v.im).trans (abs_im_le_norm v)]
  have hpos (v : ℂ) (hv : v ∈ S) : 0 < (deriv (a.g t) v).re := by
    change 8*R < v.im at hv
    have hb := high_deriv_bound_at ha t hR hK hv
    have hsmall : 2*R/v.im < 1 := (div_lt_iff₀ (by linarith)).2 (by linarith)
    have hh := abs_re_le_norm (deriv (a.g t) v-1)
    rw [sub_re,one_re] at hh
    linarith [(abs_le.1 (hh.trans hb)).1]
  have hd : DifferentiableOn ℂ (deriv (a.g t)) (a.exterior t) := by
    rw [exterior_eq_fill ha]; exact (actual_mapOut ha t).1.1.deriv (prefix_hull ha t).isOpen
  have harg := continuousOn_arg.comp (hd.continuousOn.mono hsub) (fun v hv => Or.inl (hpos v hv))
  have hs := (actual_arg_spec ha t).1
  obtain ⟨B,hB,hfar⟩ := actual_arg_far ha t
  let v₀ := ((max B (8*R)+1 : ℝ) : ℂ)*I
  have hv₀ : v₀ ∈ S := by change 8*R < v₀.im; simp [v₀,mul_im]; linarith [le_max_right B (8*R)]
  have hv₀pos : 0 < max B (8*R)+1 := by linarith [le_max_left B (8*R)]
  have h0 := hfar v₀ (by change 0 < v₀.im; simpa [v₀,mul_im] using hv₀pos)
    (by have h := (le_abs_self v₀.im).trans (abs_im_le_norm v₀)
        have he : v₀.im = max B (8*R)+1 := by simp [v₀,mul_im]
        rw [he] at h; linarith [le_max_left B (8*R)])
  letI : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hS
  have hphase (v : ℂ) (hv : v ∈ S) : Circle.exp (a.argDeriv t v) = Circle.exp (deriv (a.g t) v).arg := by
    apply Subtype.ext
    rw [Circle.coe_exp,Circle.coe_exp]
    have h1 := hs.2 v (hsub hv)
    exact mul_left_cancel₀ (by exact_mod_cast norm_ne_zero_iff.2 h1.1 : (‖deriv (a.g t) v‖ : ℂ) ≠ 0)
      (h1.2.symm.trans (norm_mul_exp_arg_mul_I _).symm)
  have he : (fun v : S => a.argDeriv t v) = fun v : S => (deriv (a.g t) v).arg :=
    Circle.isCoveringMap_exp.eq_of_comp_eq (hs.1.mono hsub).domRestrict harg.domRestrict
      (funext fun v => hphase v v.2) ⟨v₀,hv₀⟩ h0
  exact congrFun he ⟨z,hr⟩

theorem high_map_move_at {a : HalfPath} (ha : a.valid) (t : ℝ≥0) {R : ℝ} {z : ℂ}
    (hR : 0 < R) (hK : fillH (a.track t) ⊆ closedBall (0 : ℂ) R) (hr : 8*R < z.im) :
    ‖a.g t z-z‖ ≤ R :=
  (actual_mapOut ha t).norm_sub_le_of_four_mul_le (prefix_hull ha t) (x := 0) hR
    (by simpa using hK) (by change 0 < z.im; linarith)
    (by simp; linarith [(le_abs_self z.im).trans (abs_im_le_norm z)])

theorem high_map_im_at {a : HalfPath} (ha : a.valid) (t : ℝ≥0) {R : ℝ} {z : ℂ}
    (hR : 0 < R) (hK : fillH (a.track t) ⊆ closedBall (0 : ℂ) R) (hr : 8*R < z.im) :
    z.im/2 ≤ (a.g t z).im := by
  have h := (abs_im_le_norm (a.g t z-z)).trans (high_map_move_at ha t hR hK hr)
  rw [sub_im] at h
  linarith [(abs_le.1 h).1]

end IGBlueprint.Lib.N29_4
