import IGBlueprint.Lib.N8_1_ConnectMoving
import IGBlueprint.Lib.StrongMarkovJoint
import IGBlueprint.Lib.N2_3Code
import IGBlueprint.Lib.N7_3OnePass
import IGBlueprint.Lib.N8_2FoldRead
import IGBlueprint.Lib.N6_2Assembly
import IGBlueprint.Lib.N7_4PassDilLaw
import IGBlueprint.Lib.N7_2Algebra
import IGBlueprint.Lib.N8_1_TravelSub

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open InteractingSLE LQGMetric N42_1RecordOperations N8_2CodeCont

theorem WordMarks (k : ℝ) (s : Side) {u : Wall} (h : u.valid) (t : Side) :
    (passWord k s u).atSide t = if t = s then
      (0,-2+u.bottom) :: u.steps.map (fun x => (s.sign*x.1,x.2)) else [(0,avoid k)] := by
  have hstep : (u.change (fun x => -2+x)).steps = u.steps := by
    refine List.ext_getElem (by simp [Wall.change]) fun i h1 h2 => ?_
    have hv : u.val (u.steps[i]).1 - u.prior (u.steps[i]).1 = (u.steps[i]).2 :=
      N7_2Algebra.Wall.val_sub_prior_pos h ⟨i, h2⟩
    simp only [Wall.change, List.getElem_map]
    refine Prod.ext rfl ?_
    show (-2 + u.val (u.steps[i]).1) - (-2 + u.prior (u.steps[i]).1) = (u.steps[i]).2
    linarith
  have hb : (u.change (fun x => -2+x)).bottom = -2+u.bottom := rfl
  unfold passWord
  simp only [Wall.marks, hstep, hb]
  cases s <;> cases t <;> simp [Word.atSide, Side.select]

end IGBlueprint.Lib.N8_1StageAlign
