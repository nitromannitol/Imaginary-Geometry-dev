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

theorem WallCoords {u : Wall} {v : ℕ → Wall} (h : WallMoving u v) :
    (∀ n, (v n).steps.length = u.steps.length ∧ (v n).top = u.top) ∧
    ∀ i : u.Idx, Tendsto (fun n => ((v n).steps.getD i.val (0,0)).1) atTop (𝓝 (u.pos i)) := by
  have hlen : ∀ n, (v n).steps.length = u.steps.length := fun n => by
    simpa using congrArg List.length (h.2.1 n).2.2
  refine ⟨fun n => ⟨hlen n, ?_⟩, fun i => ?_⟩
  · have htop : ∀ w : Wall, w.top = w.bottom + (w.steps.map Prod.snd).sum := fun w => by
      rw [← Fin.sum_univ_fun_getElem w.steps Prod.snd]
      rfl
    rw [htop, htop, (h.2.1 n).2.1, (h.2.1 n).2.2]
  · have hp : u.pos i = (u.steps.getD i.val (0,0)).1 := by
      rw [List.getD_eq_getElem _ _ i.2]; rfl
    rw [hp]; exact h.2.2 i.val

end IGBlueprint.Lib.N8_1StageAlign
