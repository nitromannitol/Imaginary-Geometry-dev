import IGBlueprint.Lib.N59_2CoverNeighborhood
import IGBlueprint.Lib.N4_5B

set_option autoImplicit false
noncomputable section
open Set Topology
namespace IGBlueprint.Lib.N59_2

/-- The continuous injective image of a crosscut is a crosscut when its
interior stays in the half-plane and its two ends stay on the boundary. -/
theorem mapped_crosscut {C : Curve} {F : SphereMap} (hC : Crosscut half C)
    (hc : ContinuousOn F C.trace) (hi : InjOn F C.trace)
    (hm : MapsTo F C.openTrace half) (h0 : F C.start∈frontier half)
    (h1 : F C.finish∈frontier half) : Crosscut half (C.map F) := by
  let p := N17_2Chart.comp F C.rep hc (fun u => N17_2Chart.rep_mem_trace C u)
  have hp (u : unitInterval) : p u=F (C.run u) := by
    change F (C.rep u)=F (C.run u)
    rw [N17_2Chart.run_coe]
  have hpi : Function.Injective p := by
    intro u v he
    apply Subtype.ext
    exact hC.1 u.property v.property (hi ⟨u,u.property,rfl⟩ ⟨v,v.property,rfl⟩ ((hp u).symm.trans (he.trans (hp v))))
  have he : C.map F=Curve.ofRaw p := N17_2Chart.map_eq
    (isCompact_Icc.image_of_continuousOn (N1_2.continuousOn_run C)) subset_rfl hc
  rw [he]
  refine ⟨N4_5B.simple_ofRaw hpi,?_,?_,?_⟩
  · rw [N4_5B.openTrace_ofRaw hpi]
    rintro _ ⟨t,ht,rfl⟩
    rw [hp]
    exact hm ⟨t,ht,rfl⟩
  · rw [N4_3Rep.start_ofRaw,hp]
    exact h0
  · rw [N4_3Rep.finish_ofRaw,hp]
    exact h1

end IGBlueprint.Lib.N59_2
