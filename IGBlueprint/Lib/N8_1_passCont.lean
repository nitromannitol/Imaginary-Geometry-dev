import IGBlueprint.Lib.N8_1_ConnectMoving
import IGBlueprint.Lib.StrongMarkovJoint
import IGBlueprint.Lib.N2_3Code
import IGBlueprint.Lib.N7_3OnePass
import IGBlueprint.Lib.N8_2FoldRead
import IGBlueprint.Lib.N6_2Assembly
import IGBlueprint.Lib.N7_4PassDilLaw
import IGBlueprint.Lib.N8_2Couple
import IGBlueprint.Lib.N8_1_ValueLimit
import IGBlueprint.Lib.N8_1_StartTravel
/-! 8.1/56: continuity of the pass law in the starting word. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open InteractingSLE LQGMetric N42_1RecordOperations N8_2CodeCont

theorem passCont {k : ℝ} (hk : ordinary k) :
    N8_2PassPrem.PassCont k := by
  intro s w v hw hv hm N _ φ hφ hC
  obtain ⟨C, hC⟩ := hC
  have hcont : Continuous φ := N8_2Couple.continuous_of_pointwise hφ
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC (Curve.const (pt 0)))
  have key : ∀ u : Word, ∫ x, φ x ∂((u.field k).map (codedArc k s u N)) =
      passValue k s N (arcTest φ) (start8 u) := by
    intro u
    rw [integral_map (measurable_codedArc k s u N).aemeasurable hcont.aestronglyMeasurable]
    rfl
  have e : (fun n => ∫ x, φ x ∂(((v n).field k).map (codedArc k s (v n) N))) =
      fun n => passValue k s N (arcTest φ) (start8 (v n)) := funext fun n => key (v n)
  rw [e, key w]
  exact ValueLimit hk (StartTravel hw hv hm) N hcont hC0 hC

end IGBlueprint.Lib.N8_1StageAlign
