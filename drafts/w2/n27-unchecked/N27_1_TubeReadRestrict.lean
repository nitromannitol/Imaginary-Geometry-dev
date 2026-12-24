import IGBlueprint.Lib.N27_1_HitOpen
import IGBlueprint.Lib.N27_1_WindowCodeInj
import IGBlueprint.Lib.N27_1Decoder
import IGBlueprint.Lib.N3_2ChartGraph
import IGBlueprint.Lib.N27_1_HitSubset
import IGBlueprint.Lib.N27_1_TubeReadMeas

/-! 27.1: the route-window reading only uses the field on that window. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

theorem TubeReadRestrict (U : ℕ → Window) (p : HitCode) (T : HField) :
    tubeRead U p T = windowCode U (hitObs p) (restrictField (hitObs p) T) := by
  funext n
  unfold tubeRead windowCode
  split_ifs with h
  · exact (N21_2.restrictField_trans h (HitSubset p) T).symm
  · rfl

end IGBlueprint.Lib.N27_1
