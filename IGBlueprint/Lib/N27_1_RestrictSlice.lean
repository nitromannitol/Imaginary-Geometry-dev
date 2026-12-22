import IGBlueprint.Lib.N27_1_WallLevels
import IGBlueprint.Lib.N27_1Route
import IGBlueprint.Lib.N27_1Law
import IGBlueprint.Lib.N27_1Data
import IGBlueprint.Lib.N25_6MaxCutGrounded
import IGBlueprint.Lib.N25_6MaxFiberCode
import IGBlueprint.Lib.N25_6ConditionalReadEq
import IGBlueprint.Lib.N22_1CutContinuity
import IGBlueprint.Lib.N2_3Restrict
import IGBlueprint.Lib.CurveBorel

/-! 27.1: the restricted field law from the grounded marginal. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric
open N25_6

theorem RestrictSlice {V : Window} (hv : V ≤ WallU) {L : Measure WallRead} {g : ℂ → ℝ}
    (hl : (L.map Prod.fst).map (restrictField V) = gffLaw V g) :
    Measurable (fun z : WallRead => restrictField V z.1) ∧
      L.map (fun z => restrictField V z.1) = gffLaw V g := by

  have hm : Measurable fun z : WallRead => restrictField V z.1 :=
    (N2_3R.measurable_restrictField hv).comp measurable_fst
  refine ⟨hm, ?_⟩
  rw [← hl, Measure.map_map (N2_3R.measurable_restrictField hv) measurable_fst]
  rfl

end IGBlueprint.Lib.N27_1
