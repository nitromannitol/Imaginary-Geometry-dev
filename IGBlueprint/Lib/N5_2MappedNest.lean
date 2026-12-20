import IGBlueprint.Lib.N5_2MappedCap

set_option autoImplicit false
noncomputable section
open Set Topology

namespace IGBlueprint.Lib.N5_2
open IGBlueprint IGBlueprint.Lib.N4_1

/-- Exact image interiors and edges preserve the strict buffering
between two caps under an embedding on the larger closed cap. -/
theorem mapped_cap_within {A B C D : Cap} (hB : B.valid) (hAB : A.within B)
    {F : SphereMap} (hF : ContinuousOn F (closure (onSphere B.inside)))
    (hi : InjOn F (closure (onSphere B.inside)))
    (hC : onSphere C.inside=F '' onSphere A.inside)
    (hD : onSphere D.inside=F '' onSphere B.inside)
    (hE : D.edge.trace=F '' B.edge.trace)
    (hl : D.l<C.l) (hr : C.r<D.r) : C.within D := by
  refine ⟨hl,hr,?_,?_⟩
  · rw [hC,hD]
    exact image_mono hAB.2.2.1
  have hcl : F '' closure (onSphere A.inside)=closure (onSphere C.inside) := by
    rw [hC]
    have hc : ContinuousOn F (closure (onSphere A.inside)) := hF.mono (closure_mono hAB.2.2.1)
    exact (ContinuousWithinAt.image_closure fun z hz=>(hc z hz).mono subset_closure).antisymm
      (closure_minimal (image_mono subset_closure) (isClosed_closure.isCompact.image_of_continuousOn hc).isClosed)
  rw [←hcl,hE]
  apply disjoint_left.2
  rintro z ⟨u,hu,rfl⟩ ⟨v,hv,he⟩
  have hv' : v∈closure (onSphere B.inside) := by
    apply frontier_subset_closure
    rw [frontier_of_valid hB]
    exact Or.inl hv
  have he' := hi hv' (closure_mono hAB.2.2.1 hu) he
  exact disjoint_left.1 hAB.2.2.2 hu (he' ▸ hv)

end IGBlueprint.Lib.N5_2
