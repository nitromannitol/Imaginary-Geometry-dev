import IGBlueprint.Lib.N8_1_ConnectMoving
import IGBlueprint.Lib.StrongMarkovJoint
import IGBlueprint.Lib.N2_3Code
import IGBlueprint.Lib.N7_3OnePass
import IGBlueprint.Lib.N8_2FoldRead
import IGBlueprint.Lib.N6_2Assembly
import IGBlueprint.Lib.N7_4PassDilLaw
import IGBlueprint.Lib.N8_2Couple
import IGBlueprint.Lib.N8_1_TravelSub
/-! 8.1/55: the start cursors of a moving family of words travel. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open InteractingSLE LQGMetric N42_1RecordOperations N8_2CodeCont

def start8 (w : Word) : CodedCursor := (idCode,w,false,Curve.const (pt 0))

theorem StartTravel {k : ℝ} {s : Side} {w : Word} {v : ℕ → Word}
    (hw : PassWordOK k s w) (hv : ∀ n, PassWordOK k s (v n)) (hm : PassMoving w v) :
    Travels k s (start8 w) (fun n => start8 (v n)) := by
  have h00 : pt 0 ∈ closure half := N1_1.pt_mem_cl le_rfl
  have htip : ∀ u : Word, AtTip (start8 u) := by
    intro u
    change (Curve.const (pt 0)).finish = foldChart idCode (pt 0)
    have h1 : (Curve.const (pt 0)).finish = pt 0 := N7_3Base.curve_const_run _ _
    rw [h1]
    unfold foldChart
    rw [Function.comp_apply, foldS_eqOn h00]
    simp [N42_1ChartRead.eval, h00, idCode]
  exact ⟨rfl, fun _ => rfl, htip w, fun n => htip (v n), hw, hv, hm,
    tendsto_const_nhds, tendsto_const_nhds⟩

end IGBlueprint.Lib.N8_1StageAlign
