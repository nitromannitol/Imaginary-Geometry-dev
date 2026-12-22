import IGBlueprint.Lib.N8_1_JourneyLimit
import IGBlueprint.Lib.N8_1_BeginJourney
import IGBlueprint.Lib.N8_1_PassDepth
import IGBlueprint.Lib.N8_1_WallCoords
import IGBlueprint.Lib.N8_1_DirectValue
import IGBlueprint.Lib.N8_2Couple

/-! 8.1/126: the downward arcs converge in law -/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open InteractingSLE LQGMetric N42_1RecordOperations N8_2CodeCont

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable

theorem DirectLimit {k : ℝ} (hk : ordinary k) (s : Side) {u : Wall} {v : ℕ → Wall} (hw : WallMoving u v) :
    WeakFor Curve.fd atTop (fun n => (directWalkLaw k s (v n)).map Prod.snd)
      ((directWalkLaw k s u).map Prod.snd) := by
  intro f hf ⟨B, hB⟩
  have hc : Continuous f := N8_2Couple.continuous_of_pointwise hf
  have hm : 0 ≤ B := le_trans (abs_nonneg _) (hB (Curve.const (pt 0)))
  have hlen := (WallCoords hw).1
  have e0 := DirectValue hk s hw.1 (u.steps.length + 1) (Nat.lt_succ_self _) hc hm hB
  have en : ∀ n, (∫ C, f C ∂(directWalkLaw k s (v n)).map Prod.snd) =
      passValue k s (u.steps.length + 1) (downTest8 k s (v n) f) (start8 (passWord k s (v n))) :=
    fun n => DirectValue hk s (hw.2.1 n).1 (u.steps.length + 1)
      (by rw [(hlen n).1]; exact Nat.lt_succ_self _) hc hm hB
  rw [e0]
  simp only [en]
  exact JourneyLimit (BeginJourney hk s hw) hk _ (PassDepth hw k s).1 hc hm hB

end IGBlueprint.Lib.N8_1StageAlign
