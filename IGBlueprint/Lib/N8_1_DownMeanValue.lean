import IGBlueprint.Lib.N8_1_ConnectMoving
import IGBlueprint.Lib.StrongMarkovJoint
import IGBlueprint.Lib.N2_3Code
import IGBlueprint.Lib.N7_3OnePass
import IGBlueprint.Lib.N8_2FoldRead
import IGBlueprint.Lib.N6_2Assembly
import IGBlueprint.Lib.N7_4PassDilLaw
import IGBlueprint.Lib.N8_2From73
import IGBlueprint.Lib.N8_2Couple
import IGBlueprint.Lib.N8_1_MovingTest
import IGBlueprint.Lib.N8_1_DownMeas
import IGBlueprint.Lib.N8_1_StartTravel
import IGBlueprint.Lib.N8_1_PassValueMeas
import IGBlueprint.Lib.N7_3Base
/-! 8.1/114: the downward mean is a continuation value of the turned pass. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open InteractingSLE LQGMetric N42_1RecordOperations N8_2CodeCont
theorem DownMeanValue {k : ℝ} (hk : ordinary k) (s : Side) (C : Curve) {w : Wall} (hw : w.valid)
    {φ : Curve → ℝ} (hc : Continuous φ) :
    downMean8 k s φ C w =
      passValue k s.opp (w.flip.steps.length+1) (mapped8 φ (downCode8 s C))
        (start8 (passWord k s.opp w.flip)) := by
  obtain ⟨hae, hmap⟩ := N7_3Base.hasLawOn_turnedField hk.1 s hw
  have hf : Measurable fun h : HField => mapped8 φ (downCode8 s C)
      ((stepCode k s.opp)^[w.flip.steps.length+1] (start8 (passWord k s.opp w.flip), h)).1 := by
    have harc : Measurable fun h : HField => N8_2PassPrem.codedArc k s.opp
        (passWord k s.opp w.flip) (w.flip.steps.length+1) h :=
      N8_2PassPrem.measurable_codedArc _ _ _ _
    have h := N8_2FoldRead.continuous_foldRead.measurable.comp
      ((measurable_const (a := downCode8 s C)).prodMk harc)
    exact hc.measurable.comp h
  unfold passValue runTest
  change _ = ∫ h, mapped8 φ (downCode8 s C)
    ((stepCode k s.opp)^[w.flip.steps.length+1] (start8 (passWord k s.opp w.flip), h)).1
    ∂(passWord k s.opp w.flip).field k
  rw [← hmap, integral_map hae hf.aestronglyMeasurable]
  rfl

end IGBlueprint.Lib.N8_1StageAlign
