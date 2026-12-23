import IGBlueprint.Lib.N79_1RulPts
import IGBlueprint.Lib.N15_6
import IGBlueprint.Lib.N3_2
import IGBlueprint.Lib.N3_2FullBranch
import IGBlueprint.Lib.N17_2Layout
import IGBlueprint.Lib.N27_5FinLRImg
import IGBlueprint.Lib.N11_3FinMea
import IGBlueprint.Lib.N14_1RecordRead
import IGBlueprint.Lib.N61_3FinPln
import IGBlueprint.Lib.N27_4_ArcRead
import IGBlueprint.Lib.N5_2FinH
import IGBlueprint.Lib.N4_3Start
import IGBlueprint.Lib.N1_1LiftChart

/-!
# Node 79.1, step 1b: reading in the chart of a disk

The edge with `pole` added is closed, and a curve which avoids `pole` is stopped at the edge at the same time. The curve of the graph,
sent to the disk, starts at the entrance and stays in the closed disk.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Rul

open IGBlueprint
open IGBlueprint.Lib.N17_2Layout (mapK mapK_of measurable_mapK)
open IGBlueprint.Lib.N27_5FinLR (mapOn measurable_mapOn)

/-- The edge with the point at infinity. -/
def edge' (I : AnnularCut) : Set Sph := insert pole I.oneEdge

theorem isClosed_edge' (I : AnnularCut) : IsClosed (edge' I) :=
  N5_2Fin.isClosed_insert_pole (isClosed_eq Complex.continuous_re continuous_const)

theorem through_edge (I : AnnularCut) {c : Curve} (h : pole ∉ c.trace) : c.through I.oneEdge = c.through (edge' I) := by
  unfold Curve.through Curve.firstTime
  have e : {t ∈ unitInterval | c.run t ∈ I.oneEdge} = {t ∈ unitInterval | c.run t ∈ edge' I} := by
    ext t
    refine ⟨fun ht => ⟨ht.1, mem_insert_of_mem _ ht.2⟩, fun ht => ⟨ht.1, ht.2.resolve_left fun h0 => h ?_⟩⟩
    rw [← h0]; exact ⟨t, ht.1, rfl⟩
  rw [e]

theorem isCompact_half : IsCompact (closure half) := isClosed_closure.isCompact

section

variable {D : Chamber} (hD : D.marked)
include hD

theorem chart_strip : StripChart D.chart D.U D.enter D.leave := Classical.epsilon_spec hD

theorem chart_cont : ContinuousOn D.chart (closure half) := (chart_strip hD).1.1.2

theorem chart_inj : InjOn D.chart (closure half) := (chart_strip hD).2

theorem chart_zero : D.chart (pt 0) = D.enter := (chart_strip hD).1.2.1

theorem chart_image : D.chart '' closure half ⊆ closure D.U := by
  refine (chart_cont hD).image_closure.trans (closure_mono ?_)
  exact (chart_strip hD).1.1.1.2.2.1.image_eq.subset

theorem leave_mem : D.leave ∈ closure D.U :=
  (chart_image hD) ⟨pole, N1_1.pole_mem_closure_half, (chart_strip hD).1.2.2⟩

theorem trace_map {c : Curve} (hc : c.trace ⊆ closure half) : (c.map D.chart).trace ⊆ D.chart '' closure half := by
  rw [N61_3Fin.map_trace ((chart_cont hD).mono hc)]
  exact image_mono hc

/-- Reading back in the chart. -/
theorem map_back {c : Curve} (hc : c.trace ⊆ closure half) :
    (c.map D.chart).map (InverseOn D.chart (closure half)) = c := by
  have hi := N14_1.continuousOn_inverseOn isCompact_half (chart_cont hD) (chart_inj hD)
  rw [N17_2Chart.map_map isCompact_half (isCompact_half.image_of_continuousOn (chart_cont hD)) hc (chart_cont hD)
    (mapsTo_image _ _) hi]
  have h1 : ∀ x ∈ closure half, InverseOn D.chart (closure half) (D.chart x) = x := fun x hx => by
    obtain ⟨h1, h2⟩ := N14_1.inverseOn_spec (mem_image_of_mem D.chart hx)
    exact chart_inj hD h1 hx h2
  have h2 : c.map (InverseOn D.chart (closure half) ∘ D.chart) = c.map id := by
    show Curve.ofFun _ = Curve.ofFun _
    refine N17_2Chart.ofFun_congr fun u => ?_
    exact h1 _ (hc ⟨u, u.2, rfl⟩)
  rw [h2]; exact N1_1.map_id c

/-- `c.map chart` stopped at the edge starts at the entrance and stays in the closed disk. -/
theorem stop_spec {c : Curve} (hc : c.trace ⊆ closure half) (h0 : c.start = pt 0) (E : Set Sph) :
    ((c.map D.chart).through E).start = D.enter ∧ ((c.map D.chart).through E).trace ⊆ closure D.U := by
  constructor
  · rw [IGBlueprint.Lib.N27_4.start_through_eq]
    have h1 : (c.map D.chart).start = D.chart c.start := by
      rw [N17_2Chart.map_eq isCompact_half hc (chart_cont hD), N4_3Rep.start_ofRaw]
      show D.chart (c.rep 0) = _
      exact congrArg _ (N17_2Chart.run_coe c 0).symm
    rw [h1, h0, chart_zero hD]
  · refine Subset.trans ?_ ((trace_map hD hc).trans (chart_image hD))
    rw [IGBlueprint.Lib.N15_3Acc.trace_through_eq]
    exact image_mono (Icc_subset_Icc_right (N15_3G1Cut.firstTime_mem _ _).2)

end

/-- The image of the law of the field under the graph is the law of the chord. -/
theorem law_graph {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) : (w.field k).map (graphPath k w) = chordal k w := by
  have h := N15_6.fieldGraph_graphPath hk hw
  have h2 := N4_1.paired_snd' hk hw
  rw [← h2, Measure.map_map h.1 measurable_snd, ← N15_6.paired_fst hk hw]
  exact Measure.map_congr h.2

section

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel
attribute [-instance] curveTopology

theorem measurable_trace {K : Set Sph} (hK : IsClosed K) : MeasurableSet {c : Curve | c.trace ⊆ K} :=
  (N17_2Chart.isClosed_traceIn hK).measurableSet

theorem measurable_piece (D : Chamber) : Measurable D.piece := by
  have h1 : Measurable fun c : Curve => (c, D.enter, D.leave) := measurable_id.prodMk measurable_const
  have h2 := N14_1.measurable_between_points.comp h1
  exact h2

theorem measurable_rest (x : Sph) : Measurable fun B : Curve => B.after (B.through {x}) :=
  N11_3Fin.meas_rest measurable_id isClosed_singleton

theorem measurable_upto (x : Sph) : Measurable fun B : Curve => B.through {x} := N37_3.measurable_through isClosed_singleton

theorem measurable_edge (I : AnnularCut) : Measurable fun B : Curve => B.through (edge' I) :=
  N37_3.measurable_through (isClosed_edge' I)

end

/-- The law of the last piece, with measurable maps. -/
theorem last_law {I : AnnularCut} {D : Chamber} (hD : D.marked) (hp : pole ∉ closure D.U) {k : ℝ} (hk : 0 < k) {w : Word}
    (hw : w.ordered) : (inChart D.chart (chordal k w)).map (fun B => B.through I.oneEdge) =
      (chordal k w).map fun c => (mapK D.chart c).through (edge' I) := by
  have ht := N3_2.ae_trace hk hw
  have hm := measurable_mapK (chart_cont hD)
  have h1 : inChart D.chart (chordal k w) = (chordal k w).map (mapK D.chart) :=
    Measure.map_congr (ht.mono fun c hc => (mapK_of hc).symm)
  have h2 : ∀ᵐ B ∂(chordal k w).map (mapK D.chart), B.trace ⊆ closure D.U := by
    refine (ae_map_iff hm.aemeasurable (measurable_trace isClosed_closure)).2 (ht.mono fun c hc => ?_)
    rw [mapK_of hc]; exact (trace_map hD hc).trans (chart_image hD)
  rw [h1, Measure.map_congr (h2.mono fun B hB => through_edge I fun h => hp (hB h)), Measure.map_map (measurable_edge I) hm]
  rfl

end IGBlueprint.Lib.N79_1Rul
