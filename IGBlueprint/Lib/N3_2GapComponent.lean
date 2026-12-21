import IGBlueprint.Lib.N5_3PairCellGeometry
import IGBlueprint.Lib.N5_3CellChart
import IGBlueprint.Lib.N4_5K

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace IGBlueprint.Lib.N3_2
open IGBlueprint IGBlueprint.Lib.N5_3

/-- A subdivided actual pocket is an entire connected component of
the joint physical trace complement. -/
theorem nested_cell_component {c y : Curve} {s : Side} (hc : c.Simple)
    (hy : Pasted c y s) {p q : Pocket} (hp : p.ofChord c) (hs : p.side=s)
    (hq : q.ofChord (p.branch y)) :
    let U := nestedCoord p q '' IGBlueprint.H
    let V := IGBlueprint.H\(c.finiteTrace∪y.finiteTrace)
    IsOpen U ∧ ∀ z∈U,U=connectedComponentIn V z := by
  intro U V
  obtain ⟨hd,hm,hi,ha,him⟩ := nested_coord_facts hp hq
  have hU : IsOpen U := SmallGammaGeodesics.CC.isOpen_image_conf N1_1.isOpen_H hd hi
  obtain ⟨hreg,hsub,hclosed⟩ := subdivided_cell hc hy hp hs hq
  have hsub' : U⊆V := by
    intro z hz
    have hh : pt z∈half\(c.trace∪y.trace) := hsub (him ▸ mem_image_of_mem pt hz)
    exact ⟨N1_1.pt_mem_half_iff.1 hh.1,hh.2⟩
  have hclosed' : closure U∩V⊆U := by
    rintro z ⟨hz,hm⟩
    have hh : pt z∈closure (p.chart '' onSphere q.dom) := by
      rw [←him]
      exact OnePoint.continuous_coe.continuousOn.image_closure (mem_image_of_mem pt hz)
    have hz' := hclosed ⟨hh,N6_6.pt_mem_half hm.1,hm.2⟩
    rw [←him] at hz'
    obtain ⟨u,hu,he⟩ := hz'
    exact OnePoint.coe_injective he ▸ hu
  have hpre : IsPreconnected U := InteractingSLE.convex_H.isPreconnected.image _ hd.continuousOn
  refine ⟨hU,fun z hz=>le_antisymm (hpre.subset_connectedComponentIn hz hsub') ?_⟩
  have hpre' : IsPreconnected (connectedComponentIn V z) := isPreconnected_connectedComponentIn
  exact hpre'.subset_of_closure_inter_subset hU ⟨z,mem_connectedComponentIn (hsub' hz),hz⟩
    (fun w hw=>hclosed' ⟨hw.1,connectedComponentIn_subset _ _ hw.2⟩)

end IGBlueprint.Lib.N3_2
