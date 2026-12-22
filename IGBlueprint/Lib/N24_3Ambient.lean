import IGBlueprint.Lib.N24_3Proper
import IGBlueprint.Lib.N30_1AffineDiskEmbedding
import Mathlib.Topology.Homeomorph.Lemmas

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
namespace IGBlueprint.Lib.N24_3
open IGBlueprint InteractingSLE

/-- An interior chart agrees on a neighborhood of any specified
nonempty compact subset with an ambient plane homeomorphism. The
two extensions use the same enclosing Riemann disk level. -/
theorem extend_chart_near_compact {c : InteriorChart} (hc : c.good)
    {K : Set ℂ} (hK : IsCompact K) (hne : K.Nonempty)
    (hKU : K⊆points c.U) :
    ∃ W : ℂ ≃ₜ ℂ, ∃ O : Set ℂ, IsOpen O ∧ K⊆O ∧ O⊆points c.U ∧ EqOn W c.f O := by
  obtain ⟨j,hj⟩ := hc.1
  have hJ := disk_uniformization_local hj
  let j₀ := localCoord j
  let j₁ := Function.invFunOn j₀ D
  have hJ' := isConformalBijection_invFunOn (show IsOpen D from isOpen_ball) hJ
  let L := j₁ '' K
  have hL : IsCompact L := hK.image_of_continuousOn (hJ'.1.continuousOn.mono hKU)
  have hLD : L⊆D := image_subset_iff.2 fun z hz=>hJ'.2.mapsTo (hKU hz)
  obtain ⟨z,hz,hmax⟩ := hL.exists_isMaxOn (hne.image _) continuous_norm.continuousOn
  let r := (‖z‖+1)/2
  have hz1 : ‖z‖<1 := mem_ball_zero_iff.1 (hLD hz)
  have hr : 0<r := by dsimp [r];linarith [norm_nonneg z]
  have hr1 : r<1 := by dsimp [r];linarith
  have hLr : L⊆ball 0 r := by
    intro y hy
    apply mem_ball_zero_iff.2
    have h : ‖y‖ ≤ ‖z‖ := hmax hy
    dsimp [r]
    linarith
  have hcl : closedBall (0:ℂ) r⊆D := closedBall_subset_ball hr1
  have hb : ball (0:ℂ) r⊆D := ball_subset_closedBall.trans hcl
  have hF := (chart_bijections hc).1
  have hmap : MapsTo j₀ (closedBall 0 r) (points c.U) := hJ.2.mapsTo.mono_left hcl
  have hG : DifferentiableOn ℂ (c.f ∘ j₀) D := hF.1.comp hJ.1 hJ.2.mapsTo
  have hGi : InjOn (c.f ∘ j₀) D := hF.2.injOn.comp hJ.2.injOn hJ.2.mapsTo
  obtain ⟨A,hA⟩ := N30_1AffineDiskEmbedding.exists_homeo_extending_ball hr
    (hJ.1.continuousOn.mono hcl) (hJ.2.injOn.mono hcl)
    (QuantumZipper.CA.isOpen_image_of_injOn' isOpen_ball (hJ.1.mono hb) (hJ.2.injOn.mono hb))
  obtain ⟨B,hB⟩ := N30_1AffineDiskEmbedding.exists_homeo_extending_ball hr
    (hG.continuousOn.mono hcl) (hGi.mono hcl)
    (QuantumZipper.CA.isOpen_image_of_injOn' isOpen_ball (hG.mono hb) (hGi.mono hb))
  let O := j₀ '' ball 0 r
  have hO : IsOpen O := QuantumZipper.CA.isOpen_image_of_injOn' isOpen_ball
    (hJ.1.mono hb) (hJ.2.injOn.mono hb)
  refine ⟨A.symm.trans B,O,hO,?_,image_subset_iff.2 fun z hz=>hJ.2.mapsTo (hb hz),?_⟩
  · intro w hw
    have hji : j₀ (j₁ w)=w := hJ.2.surjOn.rightInvOn_invFunOn (hKU hw)
    exact ⟨j₁ w,hLr (mem_image_of_mem _ hw),hji⟩
  · rintro _ ⟨w,hw,rfl⟩
    change B (A.symm (j₀ w))=c.f (j₀ w)
    change B (A.symm (localCoord j w))=c.f (localCoord j w)
    rw [←hA (ball_subset_closedBall hw),A.symm_apply_apply,hB (ball_subset_closedBall hw)]
    exact congrArg c.f (hA (ball_subset_closedBall hw)).symm

/-- The ambient extension fixes infinity on the sphere and carries
every filled prefix to the filled image prefix. This preserves the
unbounded component even when a trace has cut off bounded pockets. -/
theorem unboundedComp_chart_image {K : Set ℂ} {f : ℂ→ℂ} {W : ℂ ≃ₜ ℂ}
    (hW : EqOn W f K) :
    W.onePointCongr '' unboundedComp K=unboundedComp (f '' K) := by
  let H := W.onePointCongr
  have hH : H pole=pole := rfl
  have himage : H '' (pt '' K)=pt '' (f '' K) := by
    ext z
    constructor
    · rintro ⟨_,⟨w,hw,rfl⟩,rfl⟩
      exact ⟨f w,mem_image_of_mem f hw,congrArg pt (hW hw).symm⟩
    · rintro ⟨_,⟨w,hw,rfl⟩,rfl⟩
      exact ⟨pt w,mem_image_of_mem pt hw,congrArg pt (hW hw)⟩
  have hp : pole∈(pt '' K)ᶜ := by
    rintro ⟨w,hw,h⟩
    exact OnePoint.coe_ne_infty w h
  unfold unboundedComp
  rw [H.image_connectedComponentIn hp,hH,H.image_compl,himage]

end IGBlueprint.Lib.N24_3
