import IGBlueprint.Lib.N27_1CorridorFit
import IGBlueprint.Lib.N27_1_WindowTube
import IGBlueprint.Lib.N27_1_BridgeCrosscut
import Mathlib.Topology.MetricSpace.Thickening
import IGBlueprint.Lib.N27_1_TubePoints

/-! 27.1: the closure of a route window stays in the doubled tube. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

theorem TubeClosure {w : C(ℝ, ℂ)} {r : ℝ} (hr : 0 < r) :
    closure (points (routeObs w r)) ⊆ routeTube w (2*r) := by
  rw [(TubePoints w r).1]
  refine (closure_mono (inter_subset_left.trans (thickening_subset_cthickening _ _))).trans ?_
  rw [isClosed_cthickening.closure_eq]
  exact cthickening_subset_thickening' (by linarith) (by linarith) _

end IGBlueprint.Lib.N27_1
