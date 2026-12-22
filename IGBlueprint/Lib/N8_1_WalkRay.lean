import IGBlueprint.Lib.N8_1_ConnectMoving
import IGBlueprint.Lib.StrongMarkovJoint
import IGBlueprint.Lib.N2_3Code
import IGBlueprint.Lib.N7_3OnePass
import IGBlueprint.Lib.N8_2FoldRead
import IGBlueprint.Lib.N1_1RestartJoin
import IGBlueprint.Lib.N8_1_CursorMoves
import IGBlueprint.Lib.N8_1_TravelSub
import IGBlueprint.Lib.N8_1_PieceLimit
import IGBlueprint.Lib.N8_1_PassCases
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open InteractingSLE LQGMetric N42_1RecordOperations N8_2CodeCont

theorem WalkRay {k : ℝ} {s : Side} {p : CodedCursor} {q : ℕ → CodedCursor}
    (h : Travels k s p q) (hk : ordinary k) (hn : ¬p.2.1.ready)
    (he : p.2.1.sites s ∩ s.ray = ∅) :
    (afterWalk k s p).2.2.1 = true ∧
    (∀ n, (afterWalk k s (q n)).2.2.1 = true) ∧
    Tendsto (fun n => (afterWalk k s (q n)).2.2.2) atTop (𝓝 (afterWalk k s p).2.2.2) := by
  obtain ⟨-, hsi, -⟩ := pass_cases h.good h.goods h.moving
  have hen : ∀ n, (q n).2.1.sites s ∩ s.ray = ∅ := fun n => (hsi n).2 he
  have hw : ∀ c : CodedCursor, c.2.1.sites s ∩ s.ray = ∅ →
      (afterWalk k s c).2.2.1 = true ∧
      (afterWalk k s c).2.2.2 = c.2.2.2.join (mapCurve c.1 (alongRay s)) := by
    intro c hc
    unfold afterWalk
    rw [if_pos hc]
    exact ⟨rfl,rfl⟩
  refine ⟨(hw p he).1,fun n => (hw _ (hen n)).1,?_⟩
  have e : (fun n => (afterWalk k s (q n)).2.2.2) =
      fun n => (q n).2.2.2.join (mapCurve (q n).1 (alongRay s)) := by
    funext n; exact (hw _ (hen n)).2
  rw [e, (hw p he).2]
  exact PieceLimit h tendsto_const_nhds (alongRay_trace_subset s)
    (fun _ => alongRay_trace_subset s) (alongRay_start s) (fun _ => alongRay_start s)

end IGBlueprint.Lib.N8_1StageAlign
