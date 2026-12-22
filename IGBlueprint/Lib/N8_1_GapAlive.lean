import IGBlueprint.Lib.N8_1_ConnectMoving
import IGBlueprint.Lib.StrongMarkovJoint
import IGBlueprint.Lib.N2_3Code
import IGBlueprint.Lib.N7_3OnePass
import IGBlueprint.Lib.N8_2FoldRead
import IGBlueprint.Lib.N6_2Assembly
import IGBlueprint.Lib.N7_4PassDilLaw
import IGBlueprint.Lib.N61_1B
import InteractingSLE.Spec.Supplement.GW2NuConv
import InteractingSLE.Spec.Supplement.GW2SmkMarks
import InteractingSLE.Spec.Sec7.ColCovIncoming
import InteractingSLE.Spec.Sec7.Lemma76EJunction
import InteractingSLE.Spec.Restart.FlowStopIdentLLTerminal
import InteractingSLE.Spec.Supplement.LPProbReflect
import IGBlueprint.Lib.N8_1_ZeroGap
import IGBlueprint.Lib.N8_1_OppositeAlive

/-! Card 44 of node 8.1: a positive point with nonzero gap is alive. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open InteractingSLE LQGMetric N42_1RecordOperations N8_2CodeCont
open InteractingSLE.MartChar.RealFlow

theorem GapAlive {k : ℝ} {s : Side} {w : Word} {a : Stage}
    (ha : FireOK k s w a) (ht : a.life ≠ ⊤) (hw : w.ordered) (hk : ordinary k) (hp : 0 < a.life) (r : Side) {x : ℝ} (hx : 0 < x) (hz : gapAt a r x ≠ 0) :
    MartChar.RealFlow.Alive (sideW a r) x a.life.toNNReal := by
  have h2 : r = s ∨ r = s.opp := by cases s <;> cases r <;> simp [Side.opp]
  rcases h2 with rfl | rfl
  · by_contra hna
    have heq := InteractingSLE.Theorem14.GW2Nu.rightImg_eq_of_not_alive_of_le
      (sideW_continuous ha.2.1 r) a.life.toNNReal.coe_nonneg hx.le hna
    have h0 := ZeroGap ha ht hw hk
    unfold gapAt at h0 hz
    rw [heq] at h0
    exact hz h0
  · exact OppositeAlive ha ht hp hx

end IGBlueprint.Lib.N8_1StageAlign
