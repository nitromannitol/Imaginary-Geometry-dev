import IGBlueprint.Lib.N28_2JordanFrontier
import IGBlueprint.Lib.RadSewB

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open LQGMetric.JordanMap (IsJordanCurve)

namespace IGBlueprint.Lib.N28_2
open IGBlueprint SphereTopology

/-- A continuous conformal disk uniformization of a bounded Jordan
domain is injective on its closed disk. Use a scalar normalization
into D and the existing noncut boundary uniqueness theorem. -/
theorem closed_disk_injective_of_jordan {F : ℂ → ℂ} {U : Set ℂ}
    (hc : ContinuousOn F (closure D)) (hd : DifferentiableOn ℂ F D)
    (hb : BijOn F D U) (hU : IsOpen U) (hUb : IsBounded U)
    (hJ : IsJordanCurve (frontier U)) : InjOn F (closure D) := by
  obtain ⟨R,hR⟩ := hUb.subset_ball (0 : ℂ)
  let c : ℝ := 1/(max R 1+1)
  have hcpos : 0 < c := by dsimp [c]; positivity
  have hcne : (c : ℂ) ≠ 0 := by exact_mod_cast hcpos.ne'
  let H := Homeomorph.mulLeft₀ (c : ℂ) hcne
  let G : ℂ → ℂ := fun z => c*F z
  let V := H '' U
  have hGc : ContinuousOn G (closure D) := continuousOn_const.mul hc
  have hGd : DifferentiableOn ℂ G D := differentiableOn_const.mul hd
  have hGb : BijOn G D V := (H.injective.injOn.bijOn_image (s := U)).comp hb
  have hVo : IsOpen V := H.isOpenMap _ hU
  have hVD : V ⊆ D := by
    rintro _ ⟨z,hz,rfl⟩
    have hn := hR hz
    rw [mem_ball,dist_zero_right] at hn
    change ‖(c : ℂ)*z‖ < 1
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hcpos]
    dsimp [c]
    rw [one_div,mul_comm,← div_eq_mul_inv,div_lt_one (by positivity : 0 < max R 1+1)]
    linarith [le_max_left R 1]
  have hVJ : IsJordanCurve (frontier V) := by
    rw [← H.image_frontier]
    exact InteractingSLE.Foundations.Schoenflies.isJordanCurve_image hJ H.continuous.continuousOn H.injective.injOn
  have hboundary (z w : ℂ) (hz : z ∈ circle) (hw : w ∈ circle) (he : F z = F w) : z = w :=
    N23_1.disk_boundary_unique_of_noncut hGc hGd hGb hVo hVD
      (N23_1.isPreconnected_jordan_diff hVJ (G z)) hz hw rfl (by simp [G,he])
  have hopen : ∀ S ⊆ D, IsOpen S → IsOpen (F '' S) := fun S hS hSo =>
    SmallGammaGeodesics.CC.isOpen_image_conf hSo (hd.mono hS) (hb.injOn.mono hS)
  have hclosed : closure D = closedBall (0 : ℂ) 1 := closure_ball _ one_ne_zero
  intro z hz w hw he
  by_cases hzD : z ∈ D
  · by_cases hwD : w ∈ D
    · exact hb.injOn hzD hwD he
    · exact False.elim (RadSew.not_mem_image_of_frontier hc hb.injOn hopen hw hwD ⟨z,hzD,he⟩)
  · by_cases hwD : w ∈ D
    · exact False.elim (RadSew.not_mem_image_of_frontier hc hb.injOn hopen hz hzD ⟨w,hwD,he.symm⟩)
    · apply hboundary _ _ ?_ ?_ he
      · rw [mem_sphere_zero_iff_norm]
        rw [hclosed,mem_closedBall_zero_iff] at hz
        exact le_antisymm hz (le_of_not_gt (by simpa [D,mem_ball,dist_zero_right] using hzD))
      · rw [mem_sphere_zero_iff_norm]
        rw [hclosed,mem_closedBall_zero_iff] at hw
        exact le_antisymm hw (le_of_not_gt (by simpa [D,mem_ball,dist_zero_right] using hwD))

/-- At the actual first return the reciprocal chart of the old loop
has a single access at each boundary point, since its frontier is
Jordan and the seed is strictly on the bounded side. -/
theorem closure_chart_injective {a : PlaneRay} {u s : ℝ}
    (hg : a.geometricTo s) (hclose : a.closes u s) : InjOn (a.inv s) (closure disc) := by
  let K := a.trace s
  let f := a.inv s
  have hf : reciprocalDisk K s f := ((hg.2.2.2 s le_rfl).2.1).1
  have h0K : (0 : ℂ) ∈ K := Or.inl rfl
  have hcl := hclose.2.2.2.2.2
  have hJ : IsJordanCurve (frontier (N21_3.recipDom K)) :=
    reciprocal_jordan_frontier (hg.2.2.1.mono fun _ hx => hx.2) hclose
  have him : f '' closure disc = closure (unboundedComp K) := by
    rw [image_closure_of_isCompact isClosed_closure.isCompact hf.1.2,hf.1.1.2.2.1.image_eq]
  have hp0 : pt 0 ∉ closure (unboundedComp K) := by
    intro h
    have hfr : pt 0 ∈ frontier (unboundedComp K) := by
      rw [(hf.1.1.2.1.1).frontier_eq]
      refine ⟨h,?_⟩
      rw [hcl]
      exact hclose.2.2.2.2.1
    rw [hcl,unboundedComp_jordan_frontier (N30_1RayLoops.closes_jordan
      (hg.2.2.1.mono fun _ hx => hx.2) hclose).1] at hfr
    obtain ⟨z,hz,he⟩ := hfr
    exact hclose.2.2.2.1 (OnePoint.coe_injective he ▸ hz)
  have hne (z : Sph) (hz : z ∈ closure disc) : f z ≠ pt 0 := by
    intro he
    apply hp0
    rw [← him]
    exact ⟨z,hz,he⟩
  let F := N21_3.recipChart f
  have hFc : ContinuousOn F (closure D) := by
    intro z hz
    have hzS : pt z ∈ closure disc := by rw [N20_0.closure_disc_eq_image]; exact mem_image_of_mem _ hz
    have hfz : invert (f (pt z)) ≠ pole := by
      intro he
      apply hne _ hzS
      rw [← invert_invert (f (pt z)),he,invert_pole]
    have hcont : ContinuousWithinAt (fun w => invert (f (pt w))) (closure D) z :=
      continuous_invert.continuousAt.comp_continuousWithinAt ((hf.1.2 (pt z) hzS).comp
        OnePoint.continuous_coe.continuousWithinAt (fun x hx => by
          rw [N20_0.closure_disc_eq_image]; exact mem_image_of_mem _ hx))
    have hval : ContinuousAt value (invert (f (pt z))) := by
      induction he : invert (f (pt z)) using OnePoint.rec with
      | infty => exact False.elim (hfz he)
      | coe w => exact N1_1.continuousAt_value w
    exact hval.comp_continuousWithinAt hcont
  have hFd := N21_3.differentiableOn_recipChart hf h0K
  have hFi := N21_3.injOn_recipChart hf h0K
  have hFimg := N21_3.image_recipChart hf h0K
  have hFbij : BijOn F D (N21_3.recipDom K) := by rw [← hFimg]; exact hFi.bijOn_image
  have hbounded : IsBounded (N21_3.recipDom K) := by
    rw [← hFimg]
    exact ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn (by rwa [← closure_ball _ one_ne_zero])).isBounded.subset
      (image_mono ball_subset_closedBall)
  have hFinj := closed_disk_injective_of_jordan hFc hFd hFbij (N21_3.isOpen_recipDom hf) hbounded hJ
  rw [N20_0.closure_disc_eq_image]
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ he
  exact congrArg pt (hFinj hx hy (congrArg (value ∘ invert) he))

end IGBlueprint.Lib.N28_2
