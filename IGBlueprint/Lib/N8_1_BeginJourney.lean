import IGBlueprint.Lib.N8_1_ConnectMoving
import IGBlueprint.Lib.StrongMarkovJoint
import IGBlueprint.Lib.N2_3Code
import IGBlueprint.Lib.N7_3OnePass
import IGBlueprint.Lib.N8_2FoldRead
import IGBlueprint.Lib.N6_2Assembly
import IGBlueprint.Lib.N7_4PassDilLaw
import IGBlueprint.Lib.N8_2From73
import IGBlueprint.Lib.N8_1_JourneySub
import IGBlueprint.Lib.N8_1_PassWallMoving

/-! 8.1/117: the start cursors of moving words form a journey. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open InteractingSLE LQGMetric N42_1RecordOperations N8_2CodeCont

theorem BeginJourney {k : ℝ} (hk : ordinary k) (s : Side) {u : Wall} {v : ℕ → Wall} (hw : WallMoving u v) :
    Journey8 k s u v (start8 (passWord k s u)) (fun n => start8 (passWord k s (v n))) :=
  ⟨StartTravel (passWord_ok hk s hw.1) (fun n => passWord_ok hk s (hw.2.1 n).1)
      (PassWallMoving k s hw), hw, Or.inl ⟨rfl, fun _ => rfl⟩, BeginRealized hk s hw.1,
    fun n => BeginRealized hk s (hw.2.1 n).1⟩

end IGBlueprint.Lib.N8_1StageAlign
