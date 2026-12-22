import IGBlueprint.Lib.N25_6SlitSphereInverse

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib QuantumZipper

/-- The genuine slit inverse composed with an original chord chart
is a chord chart of the surviving slit part. Its closed boundary
extension uses the actual preexisting chart extension. -/
theorem slit_chord_chart {F L : SphereMap} {c q : Sph} {x : ℝ}
    (hF : ChordChart F (F '' half) c (realPt x))
    (hUpper : F '' half⊆half)
    (hLc : Continuous L) (hLcl : MapsTo L (closure half) (closure half))
    (hLp : L pole=pole) (hL0 : F (L (pt 0))=q)
    {J : ℂ→ℂ} (hJm : MapsTo J H H) (hJi : InjOn J H)
    (hJd : DifferentiableOn ℂ J H)
    (hLe : ∀ w∈H,L (pt w)=pt (J w)) :
    ChordChart (F ∘ L) ((F ∘ L) '' half) q (realPt x) := by
  let f:=localCoord F
  have hFin (w:ℂ) (hw:w∈H) : F (pt w)≠pole :=
    fun h=>N17_2Comp.pole_not_mem_half (h ▸ hUpper ⟨pt w,N1_1.pt_mem_half_iff.2 hw,rfl⟩)
  have hfd : DifferentiableOn ℂ f H := fun w hw=>
    (hF.1.1.2.2.2.2 w (N1_1.pt_mem_half_iff.2 hw) (hFin w hw)).differentiableWithinAt
  have hfi : InjOn f H := by
    intro u hu v hv he
    apply OnePoint.coe_injective
    apply hF.1.1.2.2.1.injOn (N1_1.pt_mem_half_iff.2 hu) (N1_1.pt_mem_half_iff.2 hv)
    exact ((N4_5.pt_value' (hFin u hu)).symm.trans (congrArg pt he)).trans (N4_5.pt_value' (hFin v hv))
  have hCoord : EqOn (localCoord (F ∘ L)) (f∘J) H := by
    intro w hw
    change value (F (L (pt w)))=_
    rw [hLe w hw]
    rfl
  have hCd : DifferentiableOn ℂ (localCoord (F ∘ L)) H :=
    (hfd.comp hJd hJm).congr hCoord
  have hCi : InjOn (localCoord (F ∘ L)) H :=
    (hfi.comp hJi hJm).congr hCoord.symm
  have hImage : (F ∘ L) '' half=pt '' ((localCoord (F ∘ L)) '' H) := by
    ext y
    constructor
    · rintro ⟨_,⟨w,hw,rfl⟩,rfl⟩
      exact ⟨localCoord (F ∘ L) w,⟨w,hw,rfl⟩,N4_5.pt_value' (by
        change F (L (pt w))≠pole
        rw [hLe w hw]
        exact hFin _ (hJm hw))⟩
    · rintro ⟨_,⟨w,hw,rfl⟩,rfl⟩
      exact ⟨pt w,N1_1.pt_mem_half_iff.2 hw,(N4_5.pt_value' (by
        change F (L (pt w))≠pole
        rw [hLe w hw]
        exact hFin _ (hJm hw))).symm⟩
  have hOpen : IsOpen ((F ∘ L) '' half) := by
    rw [hImage]
    exact OnePoint.isOpenEmbedding_coe.isOpenMap _
      (QuantumZipper.CA.isOpen_image_of_injOn' isOpen_H hCd hCi)
  have hContinuous : ContinuousOn (F ∘ L) (closure half) :=
    hF.1.2.comp hLc.continuousOn hLcl
  have hInj : InjOn (F ∘ L) half := by
    rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ he
    exact congrArg pt (hCi hu hv (congrArg value he))
  have hRegion : IsRegion ((F ∘ L) '' half) :=
    ⟨hOpen,N1_2.isRegion_half.2.image _ (hContinuous.mono subset_closure)⟩
  refine ⟨⟨⟨N1_2.isRegion_half,hRegion,hInj.bijOn_image,hContinuous.mono subset_closure,?_⟩,
    hContinuous⟩,hL0,?_⟩
  · intro w hw _
    exact hCd.differentiableAt (isOpen_H.mem_nhds (N1_1.pt_mem_half_iff.1 hw))
  · change F (L pole)=realPt x
    rw [hLp,hF.2.2]

end IGBlueprint.Lib.N25_6
