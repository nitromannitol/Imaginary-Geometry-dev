import IGBlueprint.Lib.N4_1PhysicalRecordTrace
import IGBlueprint.Lib.N4_1SegmentMap
import IGBlueprint.Lib.N15_1Simple
import IGBlueprint.Lib.N5_2L

set_option autoImplicit false
noncomputable section
open Set Filter Topology

namespace IGBlueprint.Lib.N5_2
open IGBlueprint IGBlueprint.Lib.N4_1

/-- An initial subarc that avoids a closed stopping edge is retained
in the curve stopped on that edge. -/
theorem prefix_mem_through {c : Curve} {E : Set Sph} {t : ℝ} (ht : t∈unitInterval)
    (he : ∀ s∈Icc 0 t,c.run s∉E) : c.run t∈(c.through E).trace := by
  have ht' : t ≤ c.firstTime E := by
    unfold Curve.firstTime
    apply le_csInf (insert_nonempty _ _)
    rintro s (rfl|⟨hs,hsE⟩)
    · exact ht.2
    · exact le_of_not_gt fun h=>he s ⟨hs.1,h.le⟩ hsE
  unfold Curve.through
  rw [N15_1.trace_part c le_rfl (firstTime_mem c E).1 (firstTime_mem c E).2]
  exact ⟨t,⟨ht.1,ht'⟩,rfl⟩

/-- A matched directed record in a fixed physical nest transfers every
local prefix value before its first cap exit to the actual ambient trace. -/
theorem physical_point_of_common_record {q : ℝ} {N : Nest} (hN : N.valid)
    {w : Word} (hw : w.ready) {A : Launch} (hA : A.valid N)
    {b l : Curve} (hb0 : b.start=pt 0) (hb : b.trace⊆closure half)
    (hl0 : l.start=pt 0) (hl : l.trace⊆closure half)
    (hrec : (⟨w,id,fun _=>0⟩ : Launch).segment N b=A.segment N l)
    {F : SphereMap} (hF : ∀ z∈closure (onSphere N.outer.inside),F (A.embed z)=z)
    {t : ℝ} (ht : t∈unitInterval) (hbefore : ∀ s∈Icc 0 t,F (l.run s)∉N.inner.edge.trace) :
    F (l.run t)∈b.trace := by
  have havoid (s : ℝ) (hs : s∈Icc 0 t) : l.run s∉A.embed '' N.inner.edge.trace := by
    rintro ⟨z,hz,he⟩
    have hzc : z∈closure (onSphere N.outer.inside) := closure_inner_subset hN
      (frontier_subset_closure (frontier_of_valid hN.1 ▸ Or.inl hz))
    exact hbefore s hs (he ▸ (hF z hzc).symm ▸ hz)
  have hh := prefix_mem_through ht havoid
  have hseg := launch_segment_map_spec hN hA hl0 hl
  rw [←hseg.2,trace_map_compact isClosed_closure.isCompact hseg.1 hA.2.2.1] at hh
  obtain ⟨z,hz,he⟩ := hh
  have hze := hF z (hseg.1 hz)
  have hId := launch_segment_map_spec hN (N5_2L.launch_valid_id hN hw) hb0 hb
  have hz' : z∈((⟨w,id,fun _=>0⟩ : Launch).segment N b).trace := hrec.symm ▸ hz
  have hId' : (⟨w,id,fun _=>0⟩ : Launch).segment N b=b.through N.inner.edge.trace := by
    have he := hId.2
    change (((⟨w,id,fun _=>0⟩ : Launch).segment N b).map id)=b.through (id '' N.inner.edge.trace) at he
    simpa only [N1_1.map_id,image_id] using he
  rw [hId'] at hz'
  have he' : F (l.run t)=z := by rw [←he,hze]
  rw [he']
  exact (trace_through_subset b _ hz' |> fun ha=>by
    obtain ⟨s,hs,rfl⟩ := ha
    exact ⟨s,⟨hs.1,hs.2.trans (firstTime_mem b N.inner.edge.trace).2⟩,rfl⟩)

end IGBlueprint.Lib.N5_2
