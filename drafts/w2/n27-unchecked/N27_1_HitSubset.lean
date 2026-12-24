import IGBlueprint.Lib.N27_1_HitOpen
import IGBlueprint.Lib.N27_1_WindowCodeInj
import IGBlueprint.Lib.N27_1Decoder
import IGBlueprint.Lib.N3_2ChartGraph

/-! 27.1: a route window lies in the half plane. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

theorem HitSubset (p : HitCode) :
    hitObs p ≤ hWin := by
  intro z hz
  have h : z ∈ points (hitObs p) := hz
  rw [show points (hitObs p) = routeTube p.2.1 p.2.2 ∩ IGBlueprint.H
    from (TubePoints _ _).1] at h
  have hH : IsOpen IGBlueprint.H := isOpen_lt continuous_const Complex.continuous_im
  show z ∈ interior IGBlueprint.H
  rw [hH.interior_eq]
  exact h.2

end IGBlueprint.Lib.N27_1
