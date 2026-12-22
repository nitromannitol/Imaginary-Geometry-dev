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

theorem FlipMoving {u : Wall} {v : ℕ → Wall} (h : WallMoving u v) :
    WallMoving u.flip (fun n => (v n).flip) := by
  obtain ⟨hc, -⟩ := WallCoords h
  have hlen : ∀ n, (v n).steps.length = u.steps.length := fun n => (hc n).1
  refine ⟨N7_2Algebra.Wall.valid_flip h.1,
    fun n => ⟨N7_2Algebra.Wall.valid_flip (h.2.1 n).1, ?_, ?_⟩, fun i => ?_⟩
  · rw [N7_2Algebra.Wall.bottom_flip_eq, N7_2Algebra.Wall.bottom_flip_eq, (hc n).2]
  · rw [N7_2Algebra.Wall.flip_steps_eq (h.2.1 n).1, N7_2Algebra.Wall.flip_steps_eq h.1]
    simp only [List.map_map, Function.comp_def, List.map_reverse]
    exact congrArg List.reverse (h.2.1 n).2.2
  · by_cases hi : i < u.steps.length
    · have key : ∀ w : Wall, w.valid → w.steps.length = u.steps.length →
          (w.flip.steps.getD i (0,0)).1 = ((w.steps.getD (u.steps.length-1-i) (0,0)).1)⁻¹ := by
        intro w hw hl
        have h1 : i < w.flip.steps.length := by
          rw [N7_2Algebra.Wall.flip_steps_eq hw]; simpa [hl] using hi
        have h2 : u.steps.length-1-i < w.steps.length := by omega
        rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2]
        simp only [N7_2Algebra.Wall.flip_steps_eq hw, List.getElem_map, List.getElem_reverse, hl]
      have hj : u.steps.length-1-i < u.steps.length := by omega
      have hne : (u.steps.getD (u.steps.length-1-i) (0,0)).1 ≠ 0 := by
        rw [List.getD_eq_getElem _ _ hj]
        exact (h.1.2 ⟨_, hj⟩).ne'
      rw [key u h.1 rfl]
      exact Tendsto.congr (fun n => (key (v n) (h.2.1 n).1 (hlen n)).symm) ((h.2.2 _).inv₀ hne)
    · have key : ∀ w : Wall, w.valid → w.steps.length = u.steps.length →
          w.flip.steps.getD i (0,0) = (0,0) := by
        intro w hw hl
        refine List.getD_eq_default _ _ ?_
        rw [N7_2Algebra.Wall.flip_steps_eq hw]
        simpa [hl] using not_lt.1 hi
      rw [key u h.1 rfl]
      exact Tendsto.congr (fun n => by rw [key (v n) (h.2.1 n).1 (hlen n)]) tendsto_const_nhds

end IGBlueprint.Lib.N8_1StageAlign
