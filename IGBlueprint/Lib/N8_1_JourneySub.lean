import IGBlueprint.Lib.N8_1_ConnectMoving
import IGBlueprint.Lib.StrongMarkovJoint
import IGBlueprint.Lib.N2_3Code
import IGBlueprint.Lib.N7_3OnePass
import IGBlueprint.Lib.N8_2FoldRead
import IGBlueprint.Lib.N6_2Assembly
import IGBlueprint.Lib.N7_4PassDilLaw
import IGBlueprint.Lib.N8_2From73
import IGBlueprint.Lib.N8_1_SyncSub
import IGBlueprint.Lib.N8_1_WallSub
import IGBlueprint.Lib.N8_1_RealInverse
import IGBlueprint.Lib.N8_1_BeginRealized

/-! 8.1/116: a journey (moving cursors with their anchors) passes to subsequences. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open InteractingSLE LQGMetric N42_1RecordOperations N8_2CodeCont

structure Journey8 (k : ℝ) (s : Side) (u : Wall) (v : ℕ → Wall)
    (p : CodedCursor) (q : ℕ → CodedCursor) : Prop where
  travel : Travels k s p q
  walls : WallMoving u v
  past : Sync8 s u v p.2.2.2 (fun n => (q n).2.2.2)
  real : Realized k s u p
  reals : ∀ n, Realized k s (v n) (q n)

def End8 (s : Side) (u : Wall) (v : ℕ → Wall) (p : CodedCursor) (q : ℕ → CodedCursor) : Prop :=
  ArcGood8 s u p.2.2.2 ∧ (∀ n, ArcGood8 s (v n) (q n).2.2.2) ∧
  Sync8 s u v p.2.2.2 (fun n => (q n).2.2.2) ∧
  Uniform8 (inc8 s p.2.2.2) (fun n => inc8 s (q n).2.2.2) ∧
  p.2.2.1 = true ∧ ∀ n, (q n).2.2.1 = true

theorem JourneySub {k : ℝ} {s : Side} {u : Wall} {v : ℕ → Wall} {p : CodedCursor} {q : ℕ → CodedCursor}
    (h : Journey8 k s u v p q)
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) :
    Journey8 k s u (fun i => v (m i)) p (fun i => q (m i)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨TravelSub h1 hm, WallSub h2 hm, SyncSub h3 hm, h4, fun n => h5 _⟩

end IGBlueprint.Lib.N8_1StageAlign
