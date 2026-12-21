import IGBlueprint.Lib.N4_1PhysicalReferenceRead
import IGBlueprint.Lib.N4_1ClosedCurveMap
import IGBlueprint.Lib.N6_1Curve
import IGBlueprint.Lib.N61_1F

set_option autoImplicit false
noncomputable section
open Set Topology MeasureTheory
namespace IGBlueprint.Lib.N4_1
open IGBlueprint InteractingSLE

/-- A continuous injective sphere map preserves the directed cut at a closed set. -/
theorem through_map_injective {g : Sph → Sph} (hg : Continuous g) (hi : Function.Injective g)
    {E : Set Sph} (hE : IsClosed E) (c : Curve) :
    (c.map g).through (g '' E)=(c.through E).map g := by
  let τ := N6_1C.tau c E
  let p := c.rep
  let q := N17_2Chart.comp g p hg.continuousOn (fun _ => mem_univ _)
  have hp : ∀ u : unitInterval, u<τ → p u∉E := fun u hu => N6_1C.rep_not_mem_of_lt c E hu
  have he : p τ∈E ∨ τ=1 := by
    by_cases hex : ∃ u : unitInterval, c.rep u∈E
    · obtain ⟨u,hu,hm⟩ := N6_1C.exists_first hE c hex
      have h : u=τ := Subtype.ext hu
      exact Or.inl (h ▸ hm)
    · exact Or.inr (Subtype.ext (N6_1C.firstTime_eq_one (not_exists.1 hex)))
  have hq : ∀ u : unitInterval, u<τ → q u∉g '' E := fun u hu h =>
    hp u hu (hi.mem_set_image.1 h)
  have hqe : q τ∈g '' E ∨ τ=1 := he.imp (fun h => ⟨p τ,h,rfl⟩) id
  have hmap := N17_2Chart.map_eq (K:=univ) isCompact_univ (subset_univ c.trace) hg.continuousOn
  rw [hmap,N6_1.through_ofRaw q hq hqe,N6_1C.through_eq,N17_2Chart.map_ofRaw (K:=univ) isCompact_univ
    (fun _ => mem_univ _) hg.continuousOn]
  rfl

/-- The compact inverse reading is invariant when a globally injective
coordinate map is applied to the reference record inside the cap. -/
theorem referenceRecord_map_injective {N : Nest} (hN : N.valid) {F G g : Sph → Sph}
    (hFc : ContinuousOn F (closure (onSphere N.inner.inside)))
    (hFi : InjOn F (closure (onSphere N.inner.inside)))
    (hGc : ContinuousOn G (closure (onSphere N.inner.inside)))
    (hGi : InjOn G (closure (onSphere N.inner.inside)))
    (hg : Continuous g) (hi : Function.Injective g)
    (hGE : EqOn G (g ∘ F) (closure (onSphere N.inner.inside)))
    {c : Curve} (hc : (c.through (F '' N.inner.edge.trace)).trace⊆F '' closure (onSphere N.inner.inside)) :
    referenceRecord N G (c.map g)=referenceRecord N F c := by
  classical
  let K := closure (onSphere N.inner.inside)
  let d := c.through (F '' N.inner.edge.trace)
  have hK : IsCompact K := isClosed_closure.isCompact
  have hJ : N.inner.edge.trace⊆K := fun p hp => frontier_subset_closure (frontier_of_valid hN.1 ▸ Or.inl hp)
  have hFK : IsCompact (F '' K) := hK.image_of_continuousOn hFc
  have hGK : IsCompact (G '' K) := hK.image_of_continuousOn hGc
  have hFE : IsClosed (F '' N.inner.edge.trace) := ((isCompact_trace N.inner.edge).image_of_continuousOn (hFc.mono hJ)).isClosed
  have hIm : G '' K=g '' (F '' K) := by rw [← image_comp]; exact hGE.image_eq
  have hEdge : G '' N.inner.edge.trace=g '' (F '' N.inner.edge.trace) := by rw [←image_comp]; exact (hGE.mono hJ).image_eq
  have hCut : (c.map g).through (G '' N.inner.edge.trace)=d.map g := by rw [hEdge,through_map_injective hg hi hFE]
  have hMaps : MapsTo g (F '' K) (G '' K) := hIm.symm ▸ mapsTo_image _ _
  have htrace : (d.map g).trace⊆G '' K := N17_2Comp.trace_map_subset hFK hc hg.continuousOn hMaps hGK.isClosed
  let iF := Function.invFunOn F K
  let iG := Function.invFunOn G K
  have hiG := LiftedFuture.continuousOn_invFunOn hK hGc hGi
  have hEq : EqOn (iG ∘ g) iF (F '' K) := by
    rintro _ ⟨z,hz,rfl⟩
    change iG (g (F z))=iF (F z)
    rw [←show G z=g (F z) from hGE hz,show iG (G z)=z from hGi.leftInvOn_invFunOn hz,
      show iF (F z)=z from hFi.leftInvOn_invFunOn hz]
  rw [referenceRecord,hCut,compactCurveRead,if_pos htrace,referenceRecord,compactCurveRead,if_pos hc]
  exact (N17_2Chart.map_map hFK hGK hc hg.continuousOn hMaps hiG).trans (N17_2Chart.map_congr hc hEq)

end IGBlueprint.Lib.N4_1
#print axioms IGBlueprint.Lib.N4_1.through_map_injective
#print axioms IGBlueprint.Lib.N4_1.referenceRecord_map_injective
