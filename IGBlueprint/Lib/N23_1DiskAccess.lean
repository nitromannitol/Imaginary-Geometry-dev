import IGBlueprint.Lib.N15_3Access
import IGBlueprint.Lib.N20_2ColD
import IGBlueprint.Lib.N24_5Ray
import IGBlueprint.Lib.RadSewB

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N23_1
open IGBlueprint IGBlueprint.Lib.SphereTopology IGBlueprint.Lib.SphereRiemann

/-- The complement of the unit disk, with any specified boundary point
removed, is connected on the sphere. Inversion takes it to the closed
disk with a boundary point removed. -/
theorem isConnected_compl_disc_diff {y : ℂ} (hy : y ∈ circle) :
    IsConnected (discᶜ \ {pt y}) := by
  have hyn : ‖y‖ = 1 := mem_sphere_zero_iff_norm.1 hy
  have hy0 : y ≠ 0 := by
    intro h
    rw [h,norm_zero] at hyn
    norm_num at hyn
  have hin : ‖y⁻¹‖ = 1 := by rw [norm_inv,hyn,inv_one]
  let A : Set ℂ := closedBall 0 1 \ {y⁻¹}
  have hA : IsConnected A := by
    refine (Metric.isConnected_ball (x := (0 : ℂ)) (by norm_num : (0 : ℝ) < 1)).subset_closure ?_ ?_
    · intro z hz
      refine ⟨ball_subset_closedBall hz,fun h => ?_⟩
      have hz' := mem_ball_zero_iff.1 hz
      rw [mem_singleton_iff.1 h,hin] at hz'
      linarith
    · rw [closure_ball _ one_ne_zero]
      exact sdiff_subset
  have hEq : discᶜ \ {pt y} = invert '' (pt '' A) := by
    ext z
    induction z using OnePoint.rec with
    | infty =>
      refine ⟨fun _ => ⟨pt 0,⟨0,⟨mem_closedBall_self zero_le_one,by simpa using Ne.symm hy0⟩,rfl⟩,invert_pt_zero⟩,fun _ => ?_⟩
      refine ⟨?_,OnePoint.infty_ne_coe _⟩
      rintro ⟨a,ha,he⟩
      exact OnePoint.coe_ne_infty a he
    | coe z =>
      change (pt z ∈ discᶜ \ {pt y}) ↔ pt z ∈ invert '' (pt '' A)
      constructor
      · intro hz
        have hzn : 1 ≤ ‖z‖ := le_of_not_gt fun h => hz.1 ⟨z,mem_ball_zero_iff.2 h,rfl⟩
        have hz0 : z ≠ 0 := by intro h; rw [h,norm_zero] at hzn; norm_num at hzn
        refine ⟨pt z⁻¹,⟨z⁻¹,⟨mem_closedBall_zero_iff.2 (by rw [norm_inv]; exact inv_le_one_of_one_le₀ hzn),?_⟩,rfl⟩,?_⟩
        · intro h
          exact hz.2 (congrArg pt (inv_injective (mem_singleton_iff.1 h)))
        · rw [invert_pt_of_ne (inv_ne_zero hz0),inv_inv]
      · rintro ⟨_,⟨w,hw,rfl⟩,he⟩
        have hw0 : w ≠ 0 := by
          intro h
          rw [h,invert_pt_zero] at he
          exact OnePoint.coe_ne_infty z he.symm
        rw [invert_pt_of_ne hw0] at he
        have hwz : w⁻¹ = z := OnePoint.coe_injective he
        refine ⟨?_,?_⟩
        · rintro ⟨v,hv,hvz⟩
          have hvn := mem_ball_zero_iff.1 hv
          rw [OnePoint.coe_injective hvz,← hwz,norm_inv] at hvn
          exact (not_lt_of_ge ((one_le_inv₀ (norm_pos_iff.2 hw0)).2 (mem_closedBall_zero_iff.1 hw.1))) hvn
        · intro h
          have hzy : z = y := OnePoint.coe_injective (mem_singleton_iff.1 h)
          exact hw.2 (mem_singleton_iff.2 (by rw [← hzy,← hwz,inv_inv]))
  rw [hEq]
  exact (hA.image _ OnePoint.continuous_coe.continuousOn).image _ continuous_invert.continuousOn

/-- The actual inverse radial map extends as a spherical disk
uniformization of its surviving component. -/
theorem extended_radialInv {W : Angle} {t : ℝ≥0} (hc : Continuous W) (hg : diskGenerated W t) :
    Extended (pt ∘ radialInv W t ∘ value) disc (pt '' radialDomain W t) := by
  let f : SphereMap := pt ∘ radialInv W t ∘ value
  have hUopen := RadGen.isOpen_radialDomain (RadSew.contW hc t)
  have hUconn : IsConnected (radialDomain W t) := by
    rw [← hg.2.2.1.image_eq]
    exact (Metric.isConnected_ball (x := (0 : ℂ)) (by norm_num : (0 : ℝ) < 1)).image _ (hg.1.mono subset_closure)
  have hcl : ContinuousOn f (closure disc) := by
    apply ContinuousOn.mono _ closure_disc_subset
    rintro _ ⟨z,hz,rfl⟩
    have h1 : ContinuousWithinAt (radialInv W t ∘ value) (pt '' closedBall 0 1) (pt z) := by
      apply ContinuousWithinAt.comp (t := closure D)
      · exact hg.1 z (by rwa [D,closure_ball _ one_ne_zero])
      · exact (continuousAt_value z).continuousWithinAt
      · rintro _ ⟨a,ha,rfl⟩
        show a ∈ closure D
        rwa [D,closure_ball _ one_ne_zero]
    exact OnePoint.continuous_coe.continuousAt.comp_continuousWithinAt h1
  refine ⟨⟨isRegion_disc,⟨OnePoint.isOpenMap_coe _ hUopen,hUconn.image _ OnePoint.continuous_coe.continuousOn⟩,
    ⟨?_,?_,?_⟩,hcl.mono subset_closure,?_⟩,hcl⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact ⟨_,hg.2.2.1.mapsTo hz,rfl⟩
  · rintro _ ⟨z,hz,rfl⟩ _ ⟨w,hw,rfl⟩ he
    exact congrArg pt (hg.2.2.1.injOn hz hw (OnePoint.coe_injective he))
  · rintro _ ⟨z,hz,rfl⟩
    obtain ⟨w,hw,he⟩ := hg.2.2.1.surjOn hz
    exact ⟨pt w,⟨w,hw,rfl⟩,congrArg pt he⟩
  · intro z hz _
    have hzD : z ∈ D := by
      obtain ⟨u,hu,he⟩ := hz
      rwa [OnePoint.coe_injective he] at hu
    change DifferentiableAt ℂ (radialInv W t) z
    exact hg.2.1.differentiableAt (isOpen_ball.mem_nhds hzD)

/-- The plane component of the center agrees with the spherical
component of its image under the finite-point embedding. -/
theorem isComp_image_disk {K : Set ℂ} {U : Set ℂ}
    (h0 : (0 : ℂ) ∈ U) (hU : U = connectedComponentIn (D \ K) 0) :
    IsComp (disc \ pt '' K) (pt '' U) := by
  have hsub : U ⊆ D \ K := hU ▸ connectedComponentIn_subset _ _
  have hpt {z : ℂ} : pt z ∈ disc \ pt '' K ↔ z ∈ D \ K := by
    constructor
    · rintro ⟨⟨a,ha,he⟩,hk⟩
      exact ⟨OnePoint.coe_injective he ▸ ha,fun hz => hk ⟨z,hz,rfl⟩⟩
    · rintro ⟨hz,hk⟩
      exact ⟨⟨z,hz,rfl⟩,fun ⟨a,ha,he⟩ => hk (OnePoint.coe_injective he ▸ ha)⟩
  have h0' := hpt.2 (hsub h0)
  refine ⟨pt 0,h0',subset_antisymm ?_ ?_⟩
  · have hp : IsPreconnected U := hU ▸ isPreconnected_connectedComponentIn
    exact (hp.image _ OnePoint.continuous_coe.continuousOn).subset_connectedComponentIn ⟨0,h0,rfl⟩
      (by rintro _ ⟨z,hz,rfl⟩; exact hpt.2 (hsub hz))
  · intro z hz
    let C := connectedComponentIn (disc \ pt '' K) (pt 0)
    have hC : C ⊆ disc \ pt '' K := connectedComponentIn_subset _ _
    have hCr : C ⊆ range pt := by
      intro a ha
      obtain ⟨⟨v,-,rfl⟩,-⟩ := hC ha
      exact ⟨v,rfl⟩
    have hpre : IsPreconnected (pt ⁻¹' C) :=
      isPreconnected_connectedComponentIn.preimage_of_isOpenMap OnePoint.coe_injective
        OnePoint.isOpenEmbedding_coe.isOpenMap hCr
    have h : pt ⁻¹' C ⊆ U := by
      rw [hU]
      exact hpre.subset_connectedComponentIn (mem_connectedComponentIn h0')
        (fun a ha => hpt.1 (hC ha))
    obtain ⟨a,rfl⟩ := hCr hz
    exact ⟨a,h hz,rfl⟩

/-- An original circle point outside the past trace has at most one
boundary access from the surviving disk component. The connected past
is attached to the outside disk away from the specified point. -/
theorem radial_access_subsingleton {W : Angle} {t : ℝ≥0} (hc : Continuous W) (hg : diskGenerated W t)
    {K : Set ℂ} (hKc : IsCompact K) (hKconn : IsConnected K) (hanchor : ∃ z ∈ K, z ∈ circle)
    (hU : radialDomain W t = connectedComponentIn (D \ K) 0)
    {y : ℂ} (hy : y ∈ circle) (hyK : y ∉ K) :
    {z ∈ circle | radialInv W t z = y}.Subsingleton := by
  let F : Region := discᶜ ∪ pt '' K
  have hFcl : IsClosed F := isRegion_disc.1.isClosed_compl.union
    (hKc.image OnePoint.continuous_coe).isClosed
  have hFc : Fᶜ = disc \ pt '' K := by ext z; simp [F,Set.mem_sdiff]
  have hFconn : IsConnected (F \ {pt y}) := by
    have he : F \ {pt y} = (discᶜ \ {pt y}) ∪ pt '' K := by
      rw [show F = discᶜ ∪ pt '' K from rfl,union_sdiff_distrib]
      have hdis : Disjoint (pt '' K) {pt y} := by
        rw [disjoint_singleton_right]
        rintro ⟨z,hz,he⟩
        exact hyK (OnePoint.coe_injective he ▸ hz)
      rw [hdis.sdiff_eq_left]
    rw [he]
    obtain ⟨z,hz,hzc⟩ := hanchor
    have hzn := mem_sphere_zero_iff_norm.1 hzc
    apply (isConnected_compl_disc_diff hy).union _ (hKconn.image _ OnePoint.continuous_coe.continuousOn)
    refine ⟨pt z,⟨?_,?_⟩,⟨z,hz,rfl⟩⟩
    · rintro ⟨a,ha,he⟩
      have han := mem_ball_zero_iff.1 ha
      rw [OnePoint.coe_injective he,hzn] at han
      linarith
    · intro h
      exact hyK (OnePoint.coe_injective (mem_singleton_iff.1 h) ▸ hz)
  have hf := extended_radialInv hc hg
  have hcomp : IsComp Fᶜ (pt '' radialDomain W t) := by
    rw [hFc]
    exact isComp_image_disk (RadGen.zero_mem_radialDomain (RadSew.contW hc t)) hU
  have hle := SectorSeparation.accesses_le hFcl hcomp hf (pt y)
    (by rw [N15_3Acc.componentsOf_eq hFconn]; exact finite_singleton _)
  rw [N15_3Acc.componentsOf_eq hFconn,encard_singleton] at hle
  have hsubs := Set.encard_le_one_iff_subsingleton.1 hle
  intro a ha b hb
  apply OnePoint.coe_injective
  exact hsubs ⟨⟨a,ha.1,rfl⟩,congrArg pt ha.2⟩ ⟨⟨b,hb.1,rfl⟩,congrArg pt hb.2⟩

end IGBlueprint.Lib.N23_1
