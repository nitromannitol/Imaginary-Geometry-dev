import IGBlueprint.Lib.N4_1Seg

set_option autoImplicit false
noncomputable section
open Set Topology

namespace IGBlueprint.Lib.N5_2
open IGBlueprint IGBlueprint.Lib.N4_1

/-- The component condition follows from an open connected interior and
its edge/flat frontier, with the flat contained in the physical bank. -/
theorem cap_component_of_frontier {C : Cap}
    (hC : IsConnected (onSphere C.inside)) (hH : onSphere C.inside⊆half)
    (hE : Disjoint (onSphere C.inside) C.edge.trace)
    (hf : frontier (onSphere C.inside)=C.edge.trace∪realPt '' C.flat) :
    IsComp (half \ C.edge.trace) (onSphere C.inside) := by
  let U := onSphere C.inside
  have hU := isOpen_onSphere C.inside
  have hsub : U⊆half \ C.edge.trace := fun z hz=>⟨hH hz,disjoint_left.1 hE hz⟩
  obtain ⟨x,hx⟩ := hC.nonempty
  refine ⟨x,hsub hx,subset_antisymm (hC.isPreconnected.subset_connectedComponentIn hx hsub) ?_⟩
  have hcover : half \ C.edge.trace⊆U∪(closure U)ᶜ := by
    intro z hz
    by_cases hzu : z∈U
    · exact Or.inl hzu
    · right
      intro hzc
      have hfr : z∈frontier U := hU.frontier_eq.symm ▸ ⟨hzc,hzu⟩
      rw [hf] at hfr
      rcases hfr with he|⟨r,_,rfl⟩
      · exact hz.2 he
      · obtain ⟨v,hv,he⟩ := hz.1
        have hv' : v=(r:ℂ) := OnePoint.coe_injective he
        subst v
        change 0 < (r:ℂ).im at hv
        simp at hv
  exact isPreconnected_connectedComponentIn.subset_left_of_subset_union hU
    isClosed_closure.isOpen_compl (disjoint_left.2 fun _ hu hc=>hc (subset_closure hu))
    ((connectedComponentIn_subset _ _).trans hcover) ⟨x,mem_connectedComponentIn (hsub hx),hx⟩

/-- Topological transport of a cap, given the smooth image crosscut
and the exact image interval on the flat bank. -/
theorem mapped_cap_valid {C D : Cap} (hC : C.valid) {F : SphereMap}
    (hF : ContinuousOn F (closure (onSphere C.inside)))
    (hi : InjOn F (closure (onSphere C.inside)))
    (hfin : pole∉F '' closure (onSphere C.inside))
    (hH : onSphere D.inside⊆half)
    (hI : onSphere D.inside=F '' onSphere C.inside)
    (hE : D.edge.trace=F '' C.edge.trace)
    (hB : realPt '' D.flat=F '' (realPt '' C.flat))
    (hl : D.l<0) (hr : 0<D.r) (hs : PieceSmoothCrosscut D.edge)
    (hstart : D.edge.start=realPt D.l) (hend : D.edge.finish=realPt D.r) : D.valid := by
  let U := onSphere C.inside
  let V := onSphere D.inside
  have hcl : F '' closure U=closure V := by
    change F '' closure (onSphere C.inside)=closure (onSphere D.inside)
    rw [hI]
    exact (ContinuousWithinAt.image_closure fun z hz=>(hF z hz).mono subset_closure).antisymm
      (closure_minimal (image_mono subset_closure) ((isCompact_univ.of_isClosed_subset isClosed_closure (subset_univ _)).image_of_continuousOn hF).isClosed)
  have hfr : frontier V=F '' frontier U := by
    rw [(isOpen_onSphere D.inside).frontier_eq,(isOpen_onSphere C.inside).frontier_eq,←hcl,hI]
    exact (hi.image_sdiff_subset subset_closure).symm
  rw [frontier_of_valid hC,image_union,←hE,←hB] at hfr
  have hcon : IsConnected U := by
    obtain ⟨x,hx,he⟩ := hC.2.2.2.2.2.1
    change IsConnected (onSphere C.inside)
    rw [he]
    exact ⟨⟨x,mem_connectedComponentIn hx⟩,isPreconnected_connectedComponentIn⟩
  have hcon' : IsConnected V := by
    change IsConnected (onSphere D.inside)
    rw [hI]
    exact hcon.image F (hF.mono subset_closure)
  have hdis : Disjoint V D.edge.trace := by
    apply disjoint_left.2
    intro z hz he
    have hfront : z∈frontier V := hfr.symm ▸ Or.inl he
    exact ((isOpen_onSphere D.inside).frontier_eq ▸ hfront).2 hz
  exact ⟨hl,hr,hs,hstart,hend,cap_component_of_frontier hcon' hH hdis hfr,hfr,hcl ▸ hfin⟩

end IGBlueprint.Lib.N5_2
