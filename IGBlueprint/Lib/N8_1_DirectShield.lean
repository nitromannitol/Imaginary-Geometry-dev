import IGBlueprint.Lib.N8_1_DirectLimit
import IGBlueprint.Lib.N8_2Shield
import IGBlueprint.Lib.N17_2Rev

/-! 8.1/127: the shields converge in law -/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open InteractingSLE LQGMetric N42_1RecordOperations N8_2CodeCont

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable

theorem DirectShield {k : ℝ} (hk : ordinary k) (s : Side) {u : Wall} {v : ℕ → Wall} (hw : WallMoving u v) :
    WeakFor Curve.fd atTop (fun n => (directWalkLaw k s (v n)).map shield)
      ((directWalkLaw k s u).map shield) := by
  have h := DirectLimit hk s hw
  have e : ∀ w : Wall, (directWalkLaw k s w).map shield =
      ((directWalkLaw k s w).map Prod.snd).map Curve.rev := fun w =>
    (Measure.map_map N17_2Rev.continuous_rev.measurable measurable_snd).symm
  simp only [e]
  exact N8_2Shield.weakFor_map N17_2Rev.continuous_rev h

end IGBlueprint.Lib.N8_1StageAlign
