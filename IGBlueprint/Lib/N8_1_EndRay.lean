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
import IGBlueprint.Lib.N8_1_WalkRay
import IGBlueprint.Lib.N8_1_RayAffine
import IGBlueprint.Lib.N8_1_NormalLimit
import IGBlueprint.Lib.N8_1_FoldUniform
import IGBlueprint.Lib.N8_1_WalkSync

/-! 8.1/118: a walk step along the ray ends every journey. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open InteractingSLE LQGMetric N42_1RecordOperations N8_2CodeCont

theorem EndRay {k : ℝ} {s : Side} {u : Wall} {v : ℕ → Wall} {p : CodedCursor} {q : ℕ → CodedCursor}
    (h : Journey8 k s u v p q) (hk : ordinary k) (hn : ¬p.2.1.ready)
    (he : p.2.1.sites s ∩ s.ray = ∅) :
    End8 s u v (afterWalk k s p) (fun n => afterWalk k s (q n)) := by
  have hc := pass_cases h.travel.good h.travel.goods h.travel.moving
  have hnq : ∀ n, ¬(q n).2.1.ready := fun n => by rw [hc.1 n]; exact hn
  have heq : ∀ n, (q n).2.1.sites s ∩ s.ray = ∅ := fun n => (hc.2.1 n).2 he
  have hA := RayAffine hk h.walls.1 h.travel.good h.real hn he
  have hAq := fun n =>
    RayAffine hk (h.walls.2.1 n).1 (h.travel.goods n) (h.reals n) (hnq n) (heq n)
  have free : ∀ (w : Wall) (C : Curve), ArcGood8 s w C → Free8 s C := by
    rintro w C ⟨P, rfl, -, hp, rfl⟩
    exact ⟨hp.2.2.1, hp.2.1, hp.2.2.2.1⟩
  obtain ⟨hd, hdq, -⟩ := WalkRay h.travel hk hn he
  exact ⟨hA.1, fun n => (hAq n).1, WalkSync h.travel h.past hk h.real h.reals,
    NormalLimit (free _ _ hA.1) (fun n => free _ _ (hAq n).1) hA.2 (fun n => (hAq n).2)
      (FoldUniform h.travel.charts), hd, hdq⟩

end IGBlueprint.Lib.N8_1StageAlign
