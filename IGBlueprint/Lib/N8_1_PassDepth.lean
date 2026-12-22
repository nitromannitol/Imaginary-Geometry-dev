import IGBlueprint.Lib.N8_1_ConnectMoving
import IGBlueprint.Lib.StrongMarkovJoint
import IGBlueprint.Lib.N2_3Code
import IGBlueprint.Lib.N7_3OnePass
import IGBlueprint.Lib.N8_2FoldRead
import IGBlueprint.Lib.N6_2Assembly
import IGBlueprint.Lib.N7_4PassDilLaw
import IGBlueprint.Lib.N7_2Algebra
import IGBlueprint.Lib.N8_1_WallCoords

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open InteractingSLE LQGMetric N42_1RecordOperations N8_2CodeCont

theorem PassDepth {u : Wall} {v : ℕ → Wall} (h : WallMoving u v) (k : ℝ) (s : Side) :
    sepSiteCount s (passWord k s u) < u.steps.length + 1 ∧
    ∀ n, sepSiteCount s (passWord k s (v n)) < u.steps.length + 1 :=
  ⟨Nat.lt_succ_of_le (sepSiteCount_passWord_le k s u), fun n => by
    rw [← ((WallCoords h).1 n).1]; exact Nat.lt_succ_of_le (sepSiteCount_passWord_le k s (v n))⟩

end IGBlueprint.Lib.N8_1StageAlign
