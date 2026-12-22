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
import IGBlueprint.Lib.N8_1_ScalePath
import IGBlueprint.Lib.N8_1_EndCoordinates

/-! Card 46 of node 8.1: the gap scales with the stage. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open InteractingSLE LQGMetric N42_1RecordOperations N8_2CodeCont
open InteractingSLE.MartChar.RealFlow

theorem GapDilation {k : ℝ} {s : Side} {w v : Word} {a b : Stage}
    (ha : FireOK k s w a) (hb : FireOK k s v b) {d : ℝ≥0} (h : ScaledHit w v a b d)
    (r : Side) (y : ℝ) :
    gapAt b r y = (d : ℝ) * gapAt a r (y / (d : ℝ)) := by
  have _ := ha
  have hd : (0 : ℝ) < d := NNReal.coe_pos.2 h.pos
  have hlife : b.life.toNNReal = d^2 * a.life.toNNReal := by
    rw [h.life, ENNReal.toNNReal_mul, ENNReal.toNNReal_pow, ENNReal.toNNReal_coe]
  have hS : EqOn (sideW a r) (fun u => sideW b r ((d : ℝ)^2 * u) / d)
      (Icc 0 (a.life.toNNReal : ℝ)) := by
    intro u hu
    have h1 : ((d : ℝ)^2 * u).toNNReal = d^2 * u.toNNReal := by
      rw [Real.toNNReal_mul (by positivity), ← NNReal.coe_pow, Real.toNNReal_coe]
    change r.sign * a.W u.toNNReal = r.sign * b.W ((d : ℝ)^2 * u).toNNReal / d
    rw [h1, h.driver]
    push_cast
    field_simp
  have key := InteractingSLE.Theorem14.GW2Smk.rightImg_scale_of_eqOn
    (sideW_continuous hb.2.1 r) hd hS (y / d) (u := (a.life.toNNReal : ℝ))
    ⟨a.life.toNNReal.coe_nonneg, le_rfl⟩
  have hy : (d : ℝ) * (y / d) = y := by field_simp
  have hTb : (b.life.toNNReal : ℝ) = (d : ℝ)^2 * a.life.toNNReal := by
    rw [hlife]; push_cast; ring
  rw [hy, ← hTb] at key
  have hend : sideW b r b.life.toNNReal = (d : ℝ) * sideW a r a.life.toNNReal := by
    rw [sideW_coe, sideW_coe, hlife, h.driver]; ring
  unfold gapAt
  rw [key, hend]
  ring

end IGBlueprint.Lib.N8_1StageAlign
