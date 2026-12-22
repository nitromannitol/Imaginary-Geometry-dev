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
import IGBlueprint.Lib.N8_1_EndCoordinates

/-! Card 45 of node 8.1: continuity and injectivity of the gap at alive points. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open InteractingSLE LQGMetric N42_1RecordOperations N8_2CodeCont
open InteractingSLE.MartChar.RealFlow

theorem AliveGapLimit {a : Stage} (ha : Continuous a.W) (r : Side) {x : ℝ} (hx : 0 < x)
    (hl : MartChar.RealFlow.Alive (sideW a r) x a.life.toNNReal) :
    ContinuousAt (gapAt a r) x ∧ ∀ y, gapAt a r y = gapAt a r x → y = x := by
  have hD : Continuous (sideW a r) := sideW_continuous ha r
  have hT : (0 : ℝ) ≤ a.life.toNNReal := a.life.toNNReal.coe_nonneg
  refine ⟨?_, fun y hy => ?_⟩
  · obtain ⟨y0, _, hy0x, hal⟩ := InteractingSLE.Sec7.ColCov.exists_alive_lt hD hT hl hx
    have key : ∀ z z', y0 < z → z < z' →
        |gapAt a r z' - gapAt a r z| ≤ |z' - z| := by
      intro z z' hz hzz
      have h1 : MartChar.RealFlow.Alive (sideW a r) z a.life.toNNReal := hal.of_le hD hz.le hT
      have h2 : MartChar.RealFlow.Alive (sideW a r) z' a.life.toNNReal := h1.of_le hD hzz.le hT
      have h3 := cflow_lt_and_sub_le hD h1 hzz hT (s := (a.life.toNNReal : ℝ)) ⟨hT, le_rfl⟩
      have h4 : gapAt a r z' - gapAt a r z = cflow (sideW a r) z' a.life.toNNReal -
          cflow (sideW a r) z a.life.toNNReal := by
        unfold gapAt
        rw [rightImg_eq_gImg hD hT h1, rightImg_eq_gImg hD hT h2]
        unfold gImg; ring
      rw [h4, abs_of_nonneg (by linarith [h3.1]), abs_of_nonneg (by linarith)]
      exact h3.2
    have hlip : LipschitzOnWith 1 (gapAt a r) (Ioi y0) := by
      refine LipschitzOnWith.of_dist_le_mul fun z hz z' hz' => ?_
      rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
      rcases lt_trichotomy z z' with h | h | h
      · rw [abs_sub_comm, abs_sub_comm z]; exact key z z' hz h
      · subst h; simp
      · exact key z' z hz' h
    exact hlip.continuousOn.continuousAt (Ioi_mem_nhds hy0x)
  · refine InteractingSLE.Sec7.ColCov.eq_of_rightImg_eq_gImg hD hT hl ?_
    unfold gapAt at hy
    rw [← rightImg_eq_gImg hD hT hl]
    linarith

end IGBlueprint.Lib.N8_1StageAlign
