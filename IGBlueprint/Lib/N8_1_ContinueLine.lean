import IGBlueprint.Lib.N8_1_ConnectMoving
import IGBlueprint.Lib.StrongMarkovJoint
import IGBlueprint.Lib.N2_3Code
import IGBlueprint.Lib.N7_3OnePass
import IGBlueprint.Lib.N8_2FoldRead
import IGBlueprint.Lib.N6_2Assembly
import IGBlueprint.Lib.N7_4PassDilLaw
import IGBlueprint.Lib.N8_2From73
import IGBlueprint.Lib.N8_1_JourneySub
import IGBlueprint.Lib.N8_1_PassCases
import IGBlueprint.Lib.N8_1_WalkLine
import IGBlueprint.Lib.N8_1_WalkRealized
import IGBlueprint.Lib.N8_1_WalkSync

/-! 8.1/119: a walk step with a site on the ray lowers the separated site count. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open InteractingSLE LQGMetric N42_1RecordOperations N8_2CodeCont

theorem ContinueLine {k : ℝ} {s : Side} {u : Wall} {v : ℕ → Wall} {p : CodedCursor} {q : ℕ → CodedCursor}
    (h : Journey8 k s u v p q) (hk : ordinary k) (hn : ¬p.2.1.ready)
    (he : (p.2.1.sites s ∩ s.ray).Nonempty) :
    sepSiteCount s (afterWalk k s p).2.1 < sepSiteCount s p.2.1 ∧
    ∃ M : ℕ, Journey8 k s u (fun n => v (n+M)) (afterWalk k s p)
      (fun n => afterWalk k s (q (n+M))) := by
  have hc := pass_cases h.travel.good h.travel.goods h.travel.moving
  have hnq : ∀ n, ¬(q n).2.1.ready := fun n => by rw [hc.1 n]; exact hn
  have heq : ∀ n, ((q n).2.1.sites s ∩ s.ray).Nonempty := fun n => by
    rw [nonempty_iff_ne_empty, Ne, hc.2.1 n]; exact he.ne_empty
  have hword : (afterWalk k s p).2.1 = p.2.1.atNewRoot k (N7_3Geometry.connectX s p.2.1) := by
    unfold afterWalk
    rw [if_neg he.ne_empty]
    exact N42_1UpdateExact.root_eq h.travel.good.1 k _
  refine ⟨?_, ?_⟩
  · rw [hword]; exact (connect_ok hk h.travel.good hn he).2
  obtain ⟨M, hM⟩ := WalkLine h.travel hk hn he
  have hm : Tendsto (fun n : ℕ => n + M) atTop atTop := tendsto_add_atTop_nat M
  exact ⟨M, hM, WallSub h.walls hm,
    SyncSub (WalkSync h.travel h.past hk h.real h.reals) hm,
    WalkRealized hk h.travel.good h.real hn he,
    fun n => WalkRealized hk (h.travel.goods (n+M)) (h.reals (n+M)) (hnq _) (heq _)⟩

end IGBlueprint.Lib.N8_1StageAlign
