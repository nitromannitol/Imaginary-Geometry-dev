import IGBlueprint.Lib.N4_1ProtectedImageTrace
import IGBlueprint.Lib.N4_1ClosedHorizonStage
import InteractingSLE.Spec.Sec7.ContinuityProb2Restart
import InteractingSLE.Spec.Supplement.LPTrace

/-! Uniqueness identifies the entire closed image prefix of the
continued chordal stage, including its terminal observation. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex
open scoped NNReal ENNReal
open InteractingSLE QuantumZipper ConformalImage Zhan.Retarget InteractingSLE.ZhanGT4
namespace IGBlueprint.Lib.N4_1
open IGBlueprint

theorem continued_trace_agrees {w : ℝ≥0 → ℝ} {η : ℝ≥0 → ℂ}
    {S : ℝ≥0} {b : Stage} (hη : IsGeneratingTrace w S η)
    (hb : b.generated) (hS : (S:ℝ≥0∞)≤b.life)
    (hw : ContinuousOn w (Iio S)) (hw0 : w 0=0)
    (hW : ∀ t<S, b.W t=w t) :
    EqOn b.η η (Icc 0 S) := by
  have hgen : IsGeneratingTrace w S b.η :=
    Sec7.IsGeneratingTrace.congr_lt (hb.1.mono_horizon hS)
      (fun t ht => (hW t (ENNReal.coe_lt_coe.1 ht)).symm)
  intro t ht
  exact IsGeneratingTrace.eq_of_le hgen hη
    (hw.mono fun u hu => ENNReal.coe_lt_coe.1 hu) hw0 (ENNReal.coe_le_coe.2 ht.2)


end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.continued_trace_agrees
