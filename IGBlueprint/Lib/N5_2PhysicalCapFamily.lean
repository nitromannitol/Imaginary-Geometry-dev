import IGBlueprint.Lib.N5_2CountableCaps
import IGBlueprint.Lib.N4_1Seg

set_option autoImplicit false
noncomputable section
open Set Filter Topology

namespace IGBlueprint.Lib.N5_2
open IGBlueprint IGBlueprint.Lib.N4_1

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable

/-- The inner cap's relative interior in the closed half-plane includes
its open flat as well as its two-dimensional interior. -/
def innerRelative (N : Nest) : Set (closure half) :=
  interior (Subtype.val ⁻¹' closure (onSphere N.inner.inside)) \ (Subtype.val ⁻¹' N.inner.edge.trace)

/-- The compact outer region in the closed half-plane. -/
def outerRelative (N : Nest) : Set (closure half) :=
  Subtype.val ⁻¹' closure (onSphere N.outer.inside)

/-- Countably many fixed physical nests suffice to enclose compact
prefixes that are buffered within any admissible physical nest. -/
theorem countable_physical_nests :
    ∃ F : Set {N : Nest // N.valid},F.Countable ∧
      ∀ N : {N : Nest // N.valid},∀ K V : Set (closure half),IsCompact K → IsOpen V →
        K⊆innerRelative N.val → outerRelative N.val⊆V →
        ∃ M∈F,K⊆innerRelative M.val ∧ outerRelative M.val⊆V := by
  haveI : CompactSpace (closure half : Set Sph) := isCompact_iff_compactSpace.1 (isClosed_closure.isCompact)
  exact countable_buffer_family (fun N : {N : Nest // N.valid}=>innerRelative N.val)
    (fun N=>outerRelative N.val) (fun N=>isOpen_interior.sdiff ((isCompact_trace N.val.inner.edge).isClosed.preimage continuous_subtype_val))
    (fun _=>(isClosed_closure.preimage continuous_subtype_val).isCompact)

/-- Away from the cap edge, every point of the inner closed cap lies
in the relative interior, including a genuine point of the flat. -/
theorem innerRelative_of_mem {N : Nest} (hN : N.valid) {z : closure half}
    (hz : z.val∈closure (onSphere N.inner.inside)) (he : z.val∉N.inner.edge.trace) :
    z∈innerRelative N := by
  refine ⟨?_,he⟩
  change z∈interior (Subtype.val ⁻¹' closure (onSphere N.inner.inside))
  apply mem_interior_iff_mem_nhds.2
  by_cases h : z.val∈onSphere N.inner.inside
  · exact mem_of_superset ((isOpen_onSphere _).preimage continuous_subtype_val |>.mem_nhds h)
      (preimage_mono subset_closure)
  have hfront : z.val∈frontier (onSphere N.inner.inside) := (isOpen_onSphere _).frontier_eq.symm ▸ ⟨hz,h⟩
  rw [frontier_of_valid hN.1] at hfront
  obtain ⟨x,hx,hxe⟩ := hfront.resolve_left he
  obtain ⟨ε,hε,_,hhalf⟩ := nhd_inside hN.1 hx (hxe ▸ he)
  let V := pt '' Metric.ball (x:ℂ) ε
  have hVo : IsOpen V := OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball
  have hzV : z.val∈V := ⟨x,Metric.mem_ball_self hε,hxe⟩
  refine mem_of_superset ((hVo.preimage continuous_subtype_val).mem_nhds hzV) ?_
  intro w hw
  obtain ⟨v,hv,hve⟩ := hw
  have hbar : 0 ≤ v.im := by
    have he : pt v∈closure half := hve.symm ▸ w.property
    have hvcl : v∈closure H := by
      rw [OnePoint.isOpenEmbedding_coe.isEmbedding.closure_eq_preimage_closure_image]
      exact he
    change v∈closure QuantumZipper.H at hvcl
    rw [InteractingSLE.closure_H] at hvcl
    exact hvcl
  change w.val∈closure (onSphere N.inner.inside)
  rw [←hve]
  exact hhalf v hv hbar

end IGBlueprint.Lib.N5_2
