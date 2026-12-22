import IGBlueprint.Lib.N8_1_ConnectMoving
import IGBlueprint.Lib.StrongMarkovJoint
import IGBlueprint.Lib.N2_3Code
import IGBlueprint.Lib.N7_3OnePass
import IGBlueprint.Lib.N8_2FoldRead
import IGBlueprint.Lib.N1_1RestartJoin
import IGBlueprint.Lib.N8_1_TravelSub
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open InteractingSLE LQGMetric N42_1RecordOperations N8_2CodeCont

attribute [local irreducible] foldChart in
theorem PieceLimit {k : ℝ} {s : Side} {p : CodedCursor} {q : ℕ → CodedCursor}
    (h : Travels k s p q)
    {a : Curve} {b : ℕ → Curve} (ht : Tendsto b atTop (𝓝 a))
    (ha : a.trace ⊆ closure half) (hb : ∀ n, (b n).trace ⊆ closure half)
    (h0 : a.start = pt 0) (h1 : ∀ n, (b n).start = pt 0) :
    Tendsto (fun n => (q n).2.2.2.join (mapCurve (q n).1 (b n))) atTop
      (𝓝 (p.2.2.2.join (mapCurve p.1 a))) := by
  have e : ∀ n, mapCurve (q n).1 (b n) = (b n).map (foldChart (q n).1) :=
    fun n => mapCurve_eq_foldChart _ (hb n)
  simp only [e]
  rw [mapCurve_eq_foldChart _ ha]
  have hm := (N8_2FoldRead.continuous_foldRead.tendsto (p.1,a)).comp (h.charts.prodMk_nhds ht)
  have j : p.2.2.2.finish = (a.map (foldChart p.1)).start := by
    rw [(N7_3OnePass.map_ends (continuous_foldChart p.1).continuousOn ha).1, h0]
    exact h.tip
  have jn : ∀ n, (q n).2.2.2.finish = ((b n).map (foldChart (q n).1)).start := by
    intro n
    rw [(N7_3OnePass.map_ends (continuous_foldChart _).continuousOn (hb n)).1, h1]
    exact h.tips n
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.1 hm ε hε, Metric.tendsto_nhds.1 h.pasts ε hε] with n h2 h3
  exact lt_of_le_of_lt (CurveMeas.dist_join_le (jn n) j) (max_lt h3 h2)

end IGBlueprint.Lib.N8_1StageAlign
