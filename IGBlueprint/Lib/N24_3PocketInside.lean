import IGBlueprint.Lib.N24_3Ambient
import IGBlueprint.Lib.N24_3ActualCollar
import IGBlueprint.Lib.N30_1AttachedChart

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib SphereTopology InteractingSLE

/-- The complement of a finite open disk is preconnected on the
sphere and contains infinity. Its inversion is a finite closed disk. -/
theorem preconnected_sphere_compl_ball (r : ℝ) (hr : 0< r) :
    IsPreconnected (pt '' ball (0:ℂ) r)ᶜ := by
  have he : invertHomeo '' (pt '' closedBall (0:ℂ) r⁻¹)=(pt '' ball (0:ℂ) r)ᶜ := by
    ext x
    constructor
    · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
      change invert (pt z)∉pt '' ball (0:ℂ) r
      by_cases h : z=0
      · rw [h,invert_pt_zero]
        rintro ⟨w,hw,he⟩
        exact OnePoint.coe_ne_infty w he
      · rw [invert_pt_of_ne h]
        rintro ⟨w,hw,he⟩
        have hw' := mem_ball_zero_iff.1 hw
        rw [OnePoint.coe_injective he,norm_inv] at hw'
        have hz' := mem_closedBall_zero_iff.1 hz
        exact hw'.not_ge ((le_inv_comm₀ hr (norm_pos_iff.2 h)).2 hz')
    · intro hx
      induction x using OnePoint.rec with
      | infty =>
        exact ⟨pt 0,mem_image_of_mem pt (mem_closedBall_self (inv_pos.2 hr).le),invert_pt_zero⟩
      | coe z =>
        have hz : r≤‖z‖ := le_of_not_gt fun h=>hx (mem_image_of_mem pt (mem_ball_zero_iff.2 h))
        have hz0 : z≠0 := norm_pos_iff.1 (hr.trans_le hz)
        refine ⟨pt z⁻¹,mem_image_of_mem pt (mem_closedBall_zero_iff.2 ?_),?_⟩
        · rw [norm_inv]
          exact (inv_le_inv₀ (norm_pos_iff.2 hz0) hr).2 hz
        · change invert (pt z⁻¹)=pt z
          rw [invert_pt_of_ne (inv_ne_zero hz0),inv_inv]
  rw [←he]
  exact ((convex_closedBall (0:ℂ) r⁻¹).isPreconnected.image pt OnePoint.continuous_coe.continuousOn).image
    invertHomeo invertHomeo.continuous.continuousOn

/-- Every pocket of a compact set contained in a disk-uniformized
proper domain stays inside that domain. A single enclosing
Riemann disk level separates the full filled hull from its complement. -/
theorem compact_fill_inside {U : Window} (hU : scDomain U)
    {K : Set ℂ} (hK : IsCompact K) (hKne : K.Nonempty) (hKU : K⊆points U) :
    {z : ℂ|pt z∉unboundedComp K}⊆points U := by
  obtain ⟨j,hj⟩ := hU
  have hJ := disk_uniformization_local hj
  let F := localCoord j
  let G := Function.invFunOn F D
  have hG := isConformalBijection_invFunOn (show IsOpen D from isOpen_ball) hJ
  let L := G '' K
  have hL := hK.image_of_continuousOn (hG.1.continuousOn.mono hKU)
  obtain ⟨z,hz,hmax⟩ := hL.exists_isMaxOn (hKne.image G) continuous_norm.continuousOn
  have hzD : z∈D := by
    obtain ⟨w,hw,rfl⟩ := hz
    exact hG.2.mapsTo (hKU hw)
  let r := (‖z‖+1)/2
  have hr : 0< r := by dsimp [r];positivity
  have hr1 : r<1 := by dsimp [r];linarith [mem_ball_zero_iff.1 hzD]
  have hLr : L⊆ball 0 r := by
    intro w hw
    apply mem_ball_zero_iff.2
    have hh : ‖w‖≤‖z‖ := hmax hw
    dsimp [r]
    linarith [mem_ball_zero_iff.1 hzD]
  have hb : ball (0:ℂ) r⊆D := ball_subset_ball hr1.le
  have hcl : closedBall (0:ℂ) r⊆D := closedBall_subset_ball hr1
  obtain ⟨A,hA⟩ := N30_1AffineDiskEmbedding.exists_homeo_extending_ball hr
    (hJ.1.continuousOn.mono hcl) (hJ.2.injOn.mono hcl)
    (QuantumZipper.CA.isOpen_image_of_injOn' isOpen_ball (hJ.1.mono hb) (hJ.2.injOn.mono hb))
  have hKball : K⊆A '' ball 0 r := by
    intro w hw
    have hg := hLr (mem_image_of_mem G hw)
    exact ⟨G w,hg,(hA (ball_subset_closedBall hg)).trans (hJ.2.surjOn.rightInvOn_invFunOn (hKU hw))⟩
  have hBallU : A '' ball 0 r⊆points U := by
    rintro _ ⟨w,hw,rfl⟩
    rw [hA (ball_subset_closedBall hw)]
    exact hJ.2.mapsTo (hb hw)
  let C := A.onePointCongr '' (pt '' ball (0:ℂ) r)ᶜ
  have hC : IsPreconnected C := (preconnected_sphere_compl_ball r hr).image _
    A.onePointCongr.continuous.continuousOn
  have hp : pole∈C := ⟨pole,by rintro ⟨w,_,he⟩;exact OnePoint.coe_ne_infty w he,rfl⟩
  have hCK : C⊆(pt '' K)ᶜ := by
    rintro _ ⟨q,hq,rfl⟩ ⟨w,hw,he⟩
    obtain ⟨v,hv,hvw⟩ := hKball hw
    have hq' : q=pt v := A.onePointCongr.injective (by rw [←he,←hvw];rfl)
    exact hq ⟨v,hv,hq'.symm⟩
  have hCE := hC.subset_connectedComponentIn hp hCK
  intro w hw
  by_contra hnot
  have hAw : A.symm w∉ball 0 r := fun hh=>hnot (hBallU ⟨_,hh,A.apply_symm_apply w⟩)
  have hc : pt w∈C := by
    refine ⟨pt (A.symm w),?_ ,?_⟩
    · rintro ⟨v,hv,he⟩
      exact hAw (OnePoint.coe_injective he ▸ hv)
    · change pt (A (A.symm w))=pt w
      rw [A.apply_symm_apply]
  exact hw (hCE hc)

end IGBlueprint.Lib.N24_3
