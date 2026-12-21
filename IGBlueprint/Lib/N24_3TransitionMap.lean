import IGBlueprint.Lib.N24_3TransitionCollar
import IGBlueprint.Lib.N21_3Kern
import InteractingSLE.Foundations.Loewner.HullKernel

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib N21_3 SphereTopology InteractingSLE

/-- The transition between the actual normalized exterior maps is
continuous throughout the disk under the ambient homeomorphism.
Where the physical homeomorphism agrees with the conformal chart
the transition is holomorphic. -/
theorem actual_reciprocal_transition {K L : Set ℂ} {s t : ℝ} {f g : SphereMap}
    (hK : (0:ℂ)∈K) (hL : (0:ℂ)∈L)
    (hf : reciprocalDisk K s f) (hg : reciprocalDisk L t g)
    (W : ℂ ≃ₜ ℂ) (hW : W '' K=L)
    {F : ℂ→ℂ} {O : Set ℂ} (ho : IsOpen O) (hFO : DifferentiableOn ℂ F O)
    (hWF : EqOn W F O) :
    ∃ T : ℂ→ℂ,ContinuousOn T D ∧ MapsTo T D D ∧
      (∀ z∈D,g (pt (T z))=W.onePointCongr (f (pt z))) ∧
      DifferentiableOn ℂ T (D\{0} ∩ (localCoord f) ⁻¹' O) ∧
      (∀ z∈D\{0},T z≠0) := by
  let H := W.onePointCongr
  have hAB : H '' unboundedComp K=unboundedComp L := by
    rw [←hW]
    exact unboundedComp_chart_image (W:=W) (f:=W) (fun _ _=>rfl)
  have hG : SupercriticalConformalCovariance.IsConformalBijection
      (recipChart g) D (recipDom L) :=
    ⟨differentiableOn_recipChart hg hL,⟨
      fun z hz=>image_recipChart hg hL ▸ mem_image_of_mem _ hz,
      injOn_recipChart hg hL,
      fun z hz=>by rw [←image_recipChart hg hL] at hz;exact hz⟩⟩
  let G := Function.invFunOn (recipChart g) D
  have hGi := isConformalBijection_invFunOn (show IsOpen D from isOpen_ball) hG
  let P : ℂ→Sph := fun z=>H (f (pt z))
  let Q : ℂ→ℂ := fun z=>value (invert (P z))
  let T := G ∘ Q
  have hP (z : ℂ) (hz : z∈D) : P z∈unboundedComp L := by
    rw [←hAB]
    exact mem_image_of_mem H (hf.1.1.2.2.1.mapsTo (mem_image_of_mem pt hz))
  have hP0 (z : ℂ) (hz : z∈D) : P z≠pt 0 :=
    fun h=>unboundedComp_subset L (hP z hz) ⟨0,hL,h.symm⟩
  have hQ (z : ℂ) (hz : z∈D) : Q z∈recipDom L := by
    change invert (pt (value (invert (P z))))∈unboundedComp L
    rw [invert_pt_value_invert (hP0 z hz)]
    exact hP z hz
  have hQmaps : MapsTo Q D (recipDom L) := hQ
  have hT : MapsTo T D D := hGi.2.mapsTo.comp hQmaps
  have hEq (z : ℂ) (hz : z∈D) : g (pt (T z))=P z := by
    have he : recipChart g (T z)=Q z := hG.2.surjOn.rightInvOn_invFunOn (hQ z hz)
    have hg0 : g (pt (T z))≠pt 0 :=
      fun h=>unboundedComp_subset L (hg.1.1.2.2.1.mapsTo (mem_image_of_mem pt (hT hz))) ⟨0,hL,h.symm⟩
    calc g (pt (T z))=invert (pt (recipChart g (T z))) := by
            exact (invert_pt_value_invert hg0).symm
      _=P z := by rw [he];exact invert_pt_value_invert (hP0 z hz)
  have hPc : ContinuousOn P D :=
    H.continuous.comp_continuousOn (hf.1.1.2.2.2.1.comp OnePoint.continuous_coe.continuousOn
      (fun z hz=>mem_image_of_mem pt hz))
  have hQc : ContinuousOn Q D := by
    intro z hz
    have hi : invert (P z)≠pole := by
      intro he
      apply hP0 z hz
      rw [←invert_invert (P z),he,invert_pole]
    exact (N4_5.continuousAt_value hi).comp_continuousWithinAt
      (continuous_invert.comp_continuousOn hPc z hz)
  refine ⟨T,hGi.1.continuousOn.comp hQc hQmaps,hT,hEq,?_,?_⟩
  · intro z hz
    have hzD : z∈D := hz.1.1
    have hzne : z≠0 := hz.1.2
    have hfne : f (pt z)≠pole := by
      intro he
      exact hzne (OnePoint.coe_injective (hf.1.1.2.2.1.injOn
        (mem_image_of_mem pt hzD) (mem_image_of_mem pt (mem_ball_self one_pos)) (he.trans hf.2.1.symm)))
    have hloc : DifferentiableAt ℂ (localCoord f) z :=
      hf.1.1.2.2.2.2 z (mem_image_of_mem pt hzD) hfne
    have hF : DifferentiableAt ℂ (F ∘ localCoord f) z :=
      (hFO.differentiableAt (ho.mem_nhds hz.2)).comp z hloc
    have hF0 : F (localCoord f z)≠0 := by
      intro h
      apply hP0 z hzD
      have he : f (pt z)=pt (localCoord f z) := (SectorSeparation.pt_value_of_ne hfne).symm
      change H (f (pt z))=pt 0
      rw [he,show H (pt (localCoord f z))=pt (W (localCoord f z)) from rfl,hWF hz.2,h]
    have hQeq : Q=ᶠ[𝓝 z] (fun w=>(F (localCoord f w))⁻¹) := by
      filter_upwards [isOpen_ball.mem_nhds hzD,(isOpen_ne.mem_nhds hzne :
        {w : ℂ|w≠0}∈𝓝 z),hloc.continuousAt (ho.mem_nhds hz.2)] with w hwD hw0 hwO
      have hp : f (pt w)≠pole := by
        intro he
        exact hw0 (OnePoint.coe_injective (hf.1.1.2.2.1.injOn
          (mem_image_of_mem pt hwD) (mem_image_of_mem pt (mem_ball_self one_pos)) (he.trans hf.2.1.symm)))
      have he : f (pt w)=pt (localCoord f w) := (SectorSeparation.pt_value_of_ne hp).symm
      change value (invert (H (f (pt w))))=(F (localCoord f w))⁻¹
      rw [he,show H (pt (localCoord f w))=pt (W (localCoord f w)) from rfl,hWF hwO]
      exact N24_5Ray.value_invert _
    have hQd : DifferentiableAt ℂ Q z := (hF.inv hF0).congr_of_eventuallyEq hQeq.symm
    exact ((hGi.1.differentiableAt ((isOpen_recipDom hg).mem_nhds (hQ z hzD))).comp z hQd).differentiableWithinAt
  · intro z hz h
    have he := hEq z hz.1
    rw [h,hg.2.1] at he
    have hp : H (f (pt z))=H pole := he.symm
    have hzero := hf.1.1.2.2.1.injOn (mem_image_of_mem pt hz.1)
      (mem_image_of_mem pt (mem_ball_self one_pos)) ((H.injective hp).trans hf.2.1.symm)
    exact hz.2 (OnePoint.coe_injective hzero)

end IGBlueprint.Lib.N24_3
