import IGBlueprint.Lib.N8_1_DirectShield
import IGBlueprint.Lib.N8_1_MiddleMoving
import IGBlueprint.Lib.N8_2Shield
import IGBlueprint.Lib.N8_2Half
import IGBlueprint.Lib.N8_2From73
import IGBlueprint.Lib.N7_3OnePass

/-! 8.1/129: the shield clause -/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open InteractingSLE LQGMetric N42_1RecordOperations N8_2CodeCont

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable

theorem ShieldClause {k : ℝ} (hk : ordinary k) (s : Side) {u : Wall} {v : ℕ → Wall} (hw : WallMoving u v) :
    WeakFor Curve.fd atTop (fun n => (directWalkLaw k s (v n)).map shield)
      ((directWalkLaw k s u).map shield) ∧ ∀ C, Middle C → ShieldLimit u v k s C := by
  refine ⟨DirectShield hk s hw, fun C hC => ?_⟩
  obtain ⟨hch, hm⟩ := MiddleMoving s hw hC
  exact N8_2Shield.shieldLimit_of_walks hch
    (N8_2Half.walksInHalf_of_n73 N8_2From73.n73 hk s hm.1
      (N7_3OnePass.aemeasurable_bothPasses hk hm.1))
    (fun n => N8_2Half.walksInHalf_of_n73 N8_2From73.n73 hk s (hm.2.1 n).1
      (N7_3OnePass.aemeasurable_bothPasses hk (hm.2.1 n).1))
    (DirectLimit hk s hm)

end IGBlueprint.Lib.N8_1StageAlign
