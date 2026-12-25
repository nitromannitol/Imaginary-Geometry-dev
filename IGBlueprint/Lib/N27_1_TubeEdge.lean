import IGBlueprint.Lib.N27_1CorridorFit
import IGBlueprint.Lib.N27_1_WindowTube
import IGBlueprint.Lib.N27_1_BridgeCrosscut
import Mathlib.Topology.MetricSpace.Thickening
import IGBlueprint.Lib.N27_1_TubePoints

/-! 27.1: real points near a real route point are reached by the route window. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

theorem TubeEdge {w : C(ℝ, ℂ)} {r : ℝ} (hr : 0 < r) {x : ℝ} (hx : (x : ℂ) ∈ routeTrace w)
    {t : ℝ} (ht : |t-x| < r) :
    realPt t ∈ tubeOf (routeObs w r) ∧ (t : ℂ) ∈ closure (points (routeObs w r)) := by
  have htube : (t : ℂ) ∈ routeTube w r := mem_thickening_iff.2
    ⟨x, hx, by rw [Complex.isometry_ofReal.dist_eq, Real.dist_eq]; exact ht⟩
  refine ⟨(TubePoints w r).2.2 ⟨(t : ℂ), htube, rfl⟩, ?_⟩
  rw [(TubePoints w r).1]
  have hcl : (t : ℂ) ∈ closure IGBlueprint.H := by
    rw [show IGBlueprint.H = {z : ℂ | 0 < z.im} from rfl, Complex.closure_setOf_lt_im]
    simp
  exact isOpen_thickening.inter_closure ⟨htube, hcl⟩

end IGBlueprint.Lib.N27_1
