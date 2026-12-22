import IGBlueprint.Lib.N24_3PocketInside
import IGBlueprint.Lib.N24_3UniformCollar

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
namespace IGBlueprint.Lib.N24_3
open IGBlueprint InteractingSLE SphereTopology

/-- The compact exit window admits an enclosing bounded conformal
disk whose complement is connected on the sphere, and a single
ambient chart extension agreeing on its closure. This disk supplies
the genuine interface for uniform collar clearance over all cuts. -/
theorem buffered_chart_interface {c : InteriorChart} (hc : c.good)
    {K : Set ℂ} (hK : IsCompact K) (hne : K.Nonempty) (hKU : K⊆points c.U) :
    ∃ W : ℂ≃ₜℂ,∃ O : Set ℂ,IsOpen O ∧ K⊆O ∧ IsCompact (closure O) ∧
      closure O⊆points c.U ∧ EqOn W c.f (closure O) ∧
      IsPreconnected (pt '' O)ᶜ ∧ pole∈(pt '' O)ᶜ := by
  obtain ⟨j,hj⟩ := hc.1
  have hJ := disk_uniformization_local hj
  let F := localCoord j
  let G := Function.invFunOn F D
  have hG := isConformalBijection_invFunOn (show IsOpen D from isOpen_ball) hJ
  let L := G '' K
  have hL : IsCompact L := hK.image_of_continuousOn (hG.1.continuousOn.mono hKU)
  obtain ⟨z,hz,hmax⟩ := hL.exists_isMaxOn (hne.image G) continuous_norm.continuousOn
  have hzD : z∈D := by
    obtain ⟨w,hw,rfl⟩ := hz
    exact hG.2.mapsTo (hKU hw)
  let r := (‖z‖+1)/2
  have hr : 0< r := by dsimp [r];linarith [norm_nonneg z]
  have hr1 : r<1 := by dsimp [r];linarith [mem_ball_zero_iff.1 hzD]
  have hcl : closedBall (0:ℂ) r⊆D := closedBall_subset_ball hr1
  have hbr : ball (0:ℂ) r⊆D := ball_subset_closedBall.trans hcl
  have hGr : L⊆ball 0 r := by
    intro w hw
    apply mem_ball_zero_iff.2
    have h : ‖w‖≤‖z‖ := hmax hw
    dsimp [r]
    linarith [mem_ball_zero_iff.1 hzD]
  obtain ⟨A,hA⟩ := N30_1AffineDiskEmbedding.exists_homeo_extending_ball hr
    (hJ.1.continuousOn.mono hcl) (hJ.2.injOn.mono hcl)
    (QuantumZipper.CA.isOpen_image_of_injOn' isOpen_ball (hJ.1.mono hbr) (hJ.2.injOn.mono hbr))
  let O := A '' ball 0 r
  have hO : IsOpen O := A.isOpenMap _ isOpen_ball
  have hKO : K⊆O := by
    intro w hw
    refine ⟨G w,hGr (mem_image_of_mem _ hw),?_⟩
    rw [hA (ball_subset_closedBall (hGr (mem_image_of_mem _ hw)))]
    exact hJ.2.surjOn.rightInvOn_invFunOn (hKU hw)
  have hCl : closure O=A '' closedBall 0 r := by
    change closure (A '' ball 0 r)=A '' closedBall 0 r
    rw [←A.image_closure,closure_ball _ hr.ne']
  have hCompact : IsCompact (closure O) := by
    rw [hCl]
    exact (isCompact_closedBall _ _).image A.continuous
  have hCU : closure O⊆points c.U := by
    rw [hCl]
    rintro _ ⟨w,hw,rfl⟩
    rw [hA hw]
    exact hJ.2.mapsTo (hcl hw)
  obtain ⟨W,U,hU,hClU,_,hWF⟩ := extend_chart_near_compact hc hCompact
    (hne.mono (hKO.trans subset_closure)) hCU
  have hSphere : pt '' O=A.onePointCongr '' (pt '' ball 0 r) := by
    ext x
    constructor
    · rintro ⟨_,⟨v,hv,rfl⟩,rfl⟩
      exact ⟨pt v,mem_image_of_mem _ hv,rfl⟩
    · rintro ⟨_,⟨v,hv,rfl⟩,rfl⟩
      exact ⟨A v,mem_image_of_mem _ hv,rfl⟩
  have hCompl : IsPreconnected (pt '' O)ᶜ := by
    rw [hSphere,←A.onePointCongr.image_compl]
    exact (preconnected_sphere_compl_ball r hr).image _ A.onePointCongr.continuous.continuousOn
  exact ⟨W,O,hO,hKO,hCompact,hCU,hWF.mono hClU,hCompl,fun h=>by
    obtain ⟨z,_,hz⟩ := h;exact OnePoint.coe_ne_infty z hz⟩

end IGBlueprint.Lib.N24_3
