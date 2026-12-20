import IGBlueprint.Lib.N29_4UniformHydro
import Mathlib.Topology.EMetricSpace.BoundedVariation

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric
open scoped NNReal

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE

/-- On a fixed bounded hull window, actual hydrodynamic maps at a remote
point change at most linearly with the capacity increment. -/
theorem high_map_increment {a : HalfPath} (ha : a.valid) {T s t : ℝ≥0}
    (hst : s ≤ t) (ht : t ≤ T) {R : ℝ} (hR : 0 < R)
    (hK : fillH (a.track T) ⊆ closedBall (0 : ℂ) R)
    {z : ℂ} (hz : z ∈ H) (hzR : 32*R ≤ ‖z‖) :
    ‖a.g t z-a.g s z‖ ≤ ((a.cap t : ℝ)-(a.cap s : ℝ))/R := by
  let A : HPHull := ⟨fillH (a.track s),prefix_hull ha s⟩
  let B : HPHull := ⟨fillH (a.track t),prefix_hull ha t⟩
  have hAB : A.1 ⊆ B.1 := fillH_mono (image_mono (Icc_subset_Icc_right hst))
  have hBR : B.1 ⊆ closedBall (0 : ℂ) R :=
    (fillH_mono (image_mono (Icc_subset_Icc_right ht))).trans hK
  have hAR := hAB.trans hBR
  have hgA : IsMapOut A.1 (a.g s) := actual_mapOut ha s
  have hgB : IsMapOut B.1 (a.g t) := actual_mapOut ha t
  let C : HPHull := ⟨a.g s '' (B.1 \ A.1),hgA.isHPHull_image A.2 B.2 hAB⟩
  obtain ⟨g,hg⟩ := C.2.exists_isMapOut
  have hCR : C.1 ⊆ closedBall (0 : ℂ) (6*R) := by
    rintro _ ⟨y,hy,rfl⟩
    have h := hgA.norm_sub_center_le A.2 (x := 0) hR (by simpa using hAR) ⟨B.2.1 hy.1,hy.2⟩
    have hN := hBR hy.1
    rw [mem_closedBall,dist_zero_right] at hN ⊢
    simpa using (show ‖a.g s y-(0 : ℝ)‖ ≤ 6*R by simpa using (h.trans (by simp; linarith)))
  have hzB : z ∈ QuantumZipper.H \ B.1 := ⟨hz,ConformalImage.notMem_of_lt_norm_sub (x := 0)
    (by simpa using hBR) (by simp; linarith)⟩
  have hzA : z ∈ QuantumZipper.H \ A.1 := ⟨hz,fun h => hzB.2 (hAB h)⟩
  have hzG : a.g s z ∈ QuantumZipper.H := hgA.1.2.mapsTo hzA
  have hmove := hgA.norm_sub_le_of_four_mul_le A.2 (x := 0) hR (by simpa using hAR) hz
    (by simp; linarith)
  have hfar : 24*R ≤ ‖a.g s z‖ := by
    have hh := norm_sub_norm_le z (a.g s z)
    rw [norm_sub_rev] at hh
    linarith
  have hcapA : A.hcap = 2*(a.cap s : ℝ) :=
    (N29_3.two_mul_eq_hcap ha.1 ((n29_3 a ha).1 s) A.2).symm
  have hcapB : B.hcap = 2*(a.cap t : ℝ) :=
    (N29_3.two_mul_eq_hcap ha.1 ((n29_3 a ha).1 t) B.2).symm
  have hcap : C.hcap = 2*((a.cap t : ℝ)-(a.cap s : ℝ)) := by
    have h := HPHull.hcap_eq_add hAB hgA
    change B.hcap = C.hcap+A.hcap at h
    rw [hcapA,hcapB] at h
    linarith
  have hcn := C.hcap_nonneg
  have hcmp := hgA.comp A.2 B.2 hAB hg
  have hEq : a.g t z = g (a.g s z) := IsMapOut.eqOn B.2 hgB hcmp hzB
  let D := ‖a.g s z‖
  have hD : 0 < D := by dsimp [D]; linarith
  have h1 := hg.norm_sub_sub_hcap_div_le C.2 (x := 0) (show 0 < 6*R by positivity)
    (by simpa using hCR) hzG (by simp; linarith)
  have h1' : ‖g (a.g s z)-a.g s z-(C.hcap : ℂ)/(a.g s z)‖ ≤ 72*R*C.hcap/D^2 := by
    simpa [D,show 12*(6*R)=72*R by ring] using h1
  have h2 : ‖(C.hcap : ℂ)/(a.g s z)‖ ≤ C.hcap/(24*R) := by
    rw [norm_div,norm_real,Real.norm_eq_abs,abs_of_nonneg hcn]
    exact div_le_div_of_nonneg_left hcn (by positivity) hfar
  have h3 : 72*R*C.hcap/D^2 ≤ C.hcap/(8*R) := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hD) (show 0 < 8*R by positivity)]
    have hsq : (24*R)^2 ≤ D^2 := by dsimp [D]; nlinarith
    have hn := mul_le_mul_of_nonneg_left hsq hcn
    nlinarith
  rw [hEq]
  calc
    ‖g (a.g s z)-a.g s z‖ = ‖(g (a.g s z)-a.g s z-(C.hcap : ℂ)/(a.g s z))+(C.hcap : ℂ)/(a.g s z)‖ := by rw [sub_add_cancel]
    _ ≤ _ := norm_add_le _ _
    _ ≤ C.hcap/(8*R)+C.hcap/(24*R) := add_le_add (h1'.trans h3) h2
    _ ≤ ((a.cap t : ℝ)-(a.cap s : ℝ))/R := by rw [hcap]; field_simp; nlinarith [hcn]

/-- Cauchy's integral estimate transfers the capacity-increment bound to
the derivative at high points. -/
theorem high_deriv_increment {a : HalfPath} (ha : a.valid) {T s t : ℝ≥0}
    (hst : s ≤ t) (ht : t ≤ T) {R r : ℝ} (hR : 0 < R)
    (hK : fillH (a.track T) ⊆ closedBall (0 : ℂ) R) (hr : 64*R < r) :
    ‖deriv (a.g t) (r*I)-deriv (a.g s) (r*I)‖ ≤
      (((a.cap t : ℝ)-(a.cap s : ℝ))/R)/(r/2) := by
  have hr0 : 0 < r := by linarith
  let z := (r : ℂ)*I
  have hzN : ‖z‖ = r := by simp [z,abs_of_pos hr0]
  have hzIm : z.im = r := by simp [z,mul_im]
  have hnear (u : ℂ) (hu : u ∈ closedBall z (r/2)) : u ∈ H ∧ 32*R ≤ ‖u‖ := by
    rw [mem_closedBall,dist_eq_norm] at hu
    have h1 := norm_sub_norm_le z (z-u)
    rw [sub_sub_cancel,norm_sub_rev,hzN] at h1
    have h2 := abs_im_le_norm (u-z)
    rw [sub_im,hzIm,abs_le] at h2
    exact ⟨by change 0 < u.im; linarith [h2.1],by linarith⟩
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

/-- Variation domination by a real monotone control. -/
theorem boundedVariation_of_monotone_control {f : ℝ≥0 → ℂ} {c : ℝ≥0 → ℝ} {T : ℝ≥0}
    (hc : Monotone c) (hb : ∀ s t, s ≤ t → t ≤ T → ‖f t-f s‖ ≤ c t-c s) :
    BoundedVariationOn f (Iic T) := by
  have hC : BoundedVariationOn c (Iic T) := (hc.monotoneOn (Iic T)).boundedVariationOn (C := |c 0|+|c T|) fun t ht => by
    have h1 := hc (show (0 : ℝ≥0) ≤ t from zero_le)
    have h2 := hc (show t ≤ T from ht)
    exact abs_le.2 ⟨by linarith [neg_abs_le (c 0),abs_nonneg (c T)],by linarith [le_abs_self (c T),abs_nonneg (c 0)]⟩
  apply ne_top_of_le_ne_top hC
  unfold eVariationOn
  apply iSup_le
  rintro ⟨n,u,hu,hut⟩
  apply le_iSup_of_le ⟨n,u,hu,hut⟩
  apply Finset.sum_le_sum
  intro i _
  rw [edist_dist,edist_dist,dist_eq_norm,Real.dist_eq,abs_of_nonneg (sub_nonneg.2 (hc (hu (Nat.le_succ i))))]
  exact ENNReal.ofReal_mono (hb _ _ (hu (Nat.le_succ i)) (hut (i+1)))

/-- Both the actual high chart and its derivative have bounded variation
in the original clock on bounded prefix windows. -/
theorem high_chart_boundedVariation {a : HalfPath} (ha : a.valid) {T : ℝ≥0} {R r : ℝ}
    (hR : 0 < R) (hK : fillH (a.track T) ⊆ closedBall (0 : ℂ) R) (hr : 64*R < r) :
    BoundedVariationOn (fun t => a.g t (r*I)) (Iic T) ∧
      BoundedVariationOn (fun t => deriv (a.g t) (r*I)) (Iic T) := by
  have hr0 : 0 < r := by linarith
  have hc : Monotone (fun t => (a.cap t : ℝ)/R) := fun s t hst =>
    div_le_div_of_nonneg_right (by exact_mod_cast (n29_3 a ha).2.2.2.1 hst) hR.le
  constructor
  · apply boundedVariation_of_monotone_control hc
    intro s t hst ht
    rw [←sub_div]
    exact high_map_increment ha hst ht hR hK (by change 0 < ((r : ℂ)*I).im; simpa [mul_im] using hr0)
      (by simp [abs_of_pos hr0]; linarith)
  · have hc' : Monotone (fun t => ((a.cap t : ℝ)/R)/(r/2)) := fun s t hst =>
      div_le_div_of_nonneg_right (hc hst) (by positivity)
    apply boundedVariation_of_monotone_control hc'
    intro s t hst ht
    rw [←sub_div,←sub_div]
    exact high_deriv_increment ha hst ht hR hK hr

end IGBlueprint.Lib.N29_4
