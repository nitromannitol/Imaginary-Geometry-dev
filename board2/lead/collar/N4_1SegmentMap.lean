import IGBlueprint.Lib.N4_1Seg
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N1_1Mirror

/-! The common directed observation has a measurable forward
map to each launch's actual stopped curve. This retains all
contacts in the directed record. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open IGBlueprint
namespace IGBlueprint.Lib.N4_1

theorem launch_segment_map_spec {N : Nest} (hN : N.valid) {A : Launch} (hA : A.valid N)
    {c : Curve} (h0 : c.start=pt 0) (hc : c.trace⊆closure half) :
    (A.segment N c).trace⊆closure (onSphere N.outer.inside) ∧
      (A.segment N c).map A.embed=c.through (A.embed '' N.inner.edge.trace) := by
  let K := closure (onSphere N.outer.inside)
  let J := A.embed '' closure (onSphere N.inner.inside)
  let V := InverseOn A.embed K
  let d := c.through (A.embed '' N.inner.edge.trace)
  have hd : d.trace⊆J := segment_trace_subset hN hA h0 hc
  have hV : MapsTo V J K := by
    rintro _ ⟨x,hx,rfl⟩
    exact (Classical.epsilon_spec (show ∃ p∈K, A.embed p=A.embed x from
      ⟨x,closure_inner_subset hN hx,rfl⟩)).1
  have hI : EqOn (A.embed ∘ V) id J := by
    rintro _ ⟨x,hx,rfl⟩
    exact (Classical.epsilon_spec (show ∃ p∈K, A.embed p=A.embed x from
      ⟨x,closure_inner_subset hN hx,rfl⟩)).2
  constructor
  · change (d.map V).trace⊆K
    rw [N17_2Chart.map_eq (isCompact_F hN hA) hd (continuousOn_inverseOn hN hA),trace_ofRaw]
    rintro _ ⟨u,rfl⟩
    exact hV (hd (N17_2Chart.rep_mem_trace d u))
  · change (d.map V).map A.embed=d
    rw [N17_2Chart.map_map (isCompact_F hN hA) isClosed_closure.isCompact hd
      (continuousOn_inverseOn hN hA) hV hA.2.2.1,N17_2Chart.map_congr hd hI]
    exact N1_1.map_id d

def launchRecordMap (N : Nest) (A : Launch) (z : Curve) : Curve := by
  classical
  exact if z.trace⊆closure (onSphere N.outer.inside) then z.map A.embed else z

theorem measurable_launchRecordMap {N : Nest} {A : Launch} (hA : A.valid N) :
    Measurable (launchRecordMap N A) := by
  classical
  convert (N17_2Chart.continuousOn_map isClosed_closure.isCompact hA.2.2.1).measurable_piecewise
    continuous_id.continuousOn (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet using 1
  ext z
  simp [launchRecordMap,Set.piecewise]

theorem launchRecordMap_segment {N : Nest} (hN : N.valid) {A : Launch} (hA : A.valid N)
    {c : Curve} (h0 : c.start=pt 0) (hc : c.trace⊆closure half) :
    launchRecordMap N A (A.segment N c)=c.through (A.embed '' N.inner.edge.trace) := by
  classical
  obtain ⟨hs,hmap⟩ := launch_segment_map_spec hN hA h0 hc
  rw [launchRecordMap,if_pos hs,hmap]

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.launchRecordMap_segment
#print axioms IGBlueprint.Lib.N4_1.measurable_launchRecordMap
