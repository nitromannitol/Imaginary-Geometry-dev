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
import IGBlueprint.Lib.N8_1_ZeroGap

/-! Card 42 of node 8.1: the collided marks form the interval up to the real tip. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open InteractingSLE LQGMetric N42_1RecordOperations N8_2CodeCont
open InteractingSLE.MartChar.RealFlow

theorem HitInterval {k : ℝ} {s : Side} {w : Word} {a : Stage}
    (ha : FireOK k s w a) (ht : a.life ≠ ⊤) (hw : w.ordered) (hk : ordinary k) (hp : 0 < a.life) :
    let X := s.sign * (a.η a.life.toNNReal).re
    (a.η a.life.toNNReal).im = 0 ∧ ∀ x : ℝ, gapAt a s x = 0 ↔ x ≤ X := by
  intro X
  have hgen : a.generated := ha.1
  have hW : Continuous a.W := ha.2.1
  have hW0 : a.W 0 = 0 := ha.2.2.1
  have hT : (a.life.toNNReal : ℝ≥0∞) = a.life := ENNReal.coe_toNNReal ht
  have hTpos : 0 < a.life.toNNReal := ENNReal.toNNReal_pos hp.ne' ht
  have h0 := ZeroGap ha ht hw hk
  have hWc : Continuous a.toDrive.realDriver := hW.comp continuous_real_toNNReal
  have hW0' : a.toDrive.realDriver 0 = 0 := by simpa [Drive.realDriver] using hW0
  have hη := InteractingSLE.GB7a.isLoewnerTraceLT_of_agree hgen.1 hT.le
    (U := a.toDrive.realDriver) fun _ _ _ => rfl
  have hηc : ContinuousOn (fun r : ℝ => a.η r.toNNReal) (Icc 0 (a.life.toNNReal : ℝ)) :=
    hgen.1.2.1.comp continuous_real_toNNReal.continuousOn fun r hr =>
      (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hr.2)).trans hT.le
  have hgap : ∀ x : ℝ, gapAt a s x = 0 ↔
      rightImg (sideW a s) x a.life.toNNReal = sideW a s a.life.toNNReal :=
    fun x => sub_eq_zero
  cases s with
  | right =>
    have hfun : sideW a .right = a.toDrive.realDriver := by funext u; simp [sideW, Side.sign]
    have hB := InteractingSLE.TraceClose.hasBdryLimits_of_isLoewnerTraceLT hη hWc hW0'
      (NNReal.coe_pos.2 hTpos) hηc
    have htip : extendFrom QuantumZipper.H
        (QuantumZipper.fwdMapInv a.toDrive.realDriver a.life.toNNReal) 0 = a.η a.life.toNNReal := by
      simpa only [Real.toNNReal_coe] using InteractingSLE.TraceClose.extendFrom_zero_eq hη hWc hW0'
        (NNReal.coe_pos.2 hTpos) hηc
    have hz := (hgap 0).1 h0
    rw [hfun] at hz
    have h1 := InteractingSLE.Restart.FlowStopIdentLL.real_tip_of_rightImg_eq hWc hW0'
      a.life.toNNReal.coe_nonneg hB htip hz
    refine ⟨h1.1, fun x => ?_⟩
    rw [hgap, hfun]
    have h2 := InteractingSLE.Restart.FlowStopIdentLL.rightImg_eq_iff_of_zero_collision hWc hW0'
      a.life.toNNReal.coe_nonneg hB htip hz x
    have hX : X = (a.η a.life.toNNReal).re := by
      change (1 : ℝ) * _ = _; rw [one_mul]
    rw [hX]; exact h2
  | left =>
    have hfun : sideW a .left = -a.toDrive.realDriver := by
      funext u; simp [sideW, Side.sign]
    have hη' := InteractingSLE.Theorem14.SB.Vo.isLoewnerTraceLT_reflect hη
    have hηc' := InteractingSLE.LP.continuous_reflectC.continuousOn.comp hηc
      fun _ _ => mem_univ _
    have hB := InteractingSLE.TraceClose.hasBdryLimits_of_isLoewnerTraceLT hη' hWc.neg
      (by simp [hW0']) (NNReal.coe_pos.2 hTpos) hηc'
    have htip : extendFrom QuantumZipper.H
        (QuantumZipper.fwdMapInv (-a.toDrive.realDriver) a.life.toNNReal) 0 =
        InteractingSLE.LP.reflectC (a.η a.life.toNNReal) := by
      simpa only [Real.toNNReal_coe] using InteractingSLE.TraceClose.extendFrom_zero_eq hη' hWc.neg
        (by simp [hW0']) (NNReal.coe_pos.2 hTpos) hηc'
    have hz := (hgap 0).1 h0
    rw [hfun] at hz
    have h1 := InteractingSLE.Restart.FlowStopIdentLL.real_tip_of_rightImg_eq hWc.neg
      (by simp [hW0']) a.life.toNNReal.coe_nonneg hB htip hz
    have h2 := InteractingSLE.Restart.FlowStopIdentLL.rightImg_eq_iff_of_zero_collision hWc.neg
      (by simp [hW0']) a.life.toNNReal.coe_nonneg hB htip hz
    have hre : (InteractingSLE.LP.reflectC (a.η a.life.toNNReal)).re = X := by
      change _ = (-1 : ℝ) * _
      simp [InteractingSLE.LP.reflectC]
    refine ⟨?_, fun x => ?_⟩
    · simpa [InteractingSLE.LP.reflectC] using h1.1
    · rw [hgap, hfun, ← hre]
      exact h2 x

end IGBlueprint.Lib.N8_1StageAlign
