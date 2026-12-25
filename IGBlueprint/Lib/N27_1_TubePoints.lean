import IGBlueprint.Lib.N27_1CorridorFit
import IGBlueprint.Lib.N27_1_WindowTube
import IGBlueprint.Lib.N27_1_BridgeCrosscut
import Mathlib.Topology.MetricSpace.Thickening

/-! 27.1: the thickened route and the window it cuts from the half plane. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

def routeTrace (w : C(ℝ, ℂ)) := w '' Icc (0 : ℝ) 1
def routeTube (w : C(ℝ, ℂ)) (r : ℝ) := thickening r (routeTrace w)
def routeObs (w : C(ℝ, ℂ)) (r : ℝ) := win (routeTube w r ∩ IGBlueprint.H)

theorem TubePoints (w : C(ℝ, ℂ)) (r : ℝ) :
    points (routeObs w r) = routeTube w r ∩ IGBlueprint.H ∧
      IsCompact (closure (points (routeObs w r))) ∧
      pt '' routeTube w r ⊆ tubeOf (routeObs w r) := by
  have hH : IsOpen IGBlueprint.H := isOpen_lt continuous_const Complex.continuous_im
  have hp : points (routeObs w r) = routeTube w r ∩ IGBlueprint.H :=
    (isOpen_thickening.inter hH).interior_eq
  have hK : IsCompact (routeTrace w) := isCompact_Icc.image w.continuous
  refine ⟨hp, ?_, image_mono fun z hz => ?_⟩
  · refine (hK.cthickening (r := r)).of_isClosed_subset isClosed_closure ?_
    rw [hp]
    exact closure_minimal (inter_subset_left.trans (thickening_subset_cthickening _ _))
      isClosed_cthickening
  · refine mem_interior_iff_mem_nhds.2
      (Filter.mem_of_superset (isOpen_thickening.mem_nhds hz) fun u hu hH => ?_)
    rw [hp]; exact ⟨hu, hH⟩

end IGBlueprint.Lib.N27_1
