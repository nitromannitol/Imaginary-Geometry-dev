import IGBlueprint.Lib.N27_1CorridorFit
import IGBlueprint.Lib.N5_4ActualCorridor
import IGBlueprint.Lib.N25_6CorridorArc
import IGBlueprint.Lib.N17_2Far
import IGBlueprint.Lib.N27_1_WindowTube

/-! 27.1: a window tube is open and its half-plane part is in the window. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric
open InteractingSLE.Foundations.ThetaCurve

theorem TubeOpen (obs : Window) :
    IsOpen (tubeOf obs) ∧ tubeOf obs ∩ half ⊆ pt '' points obs := by
  refine ⟨OnePoint.isOpenMap_coe _ isOpen_interior, ?_⟩
  rintro q ⟨⟨z, hz, rfl⟩, w, hw, hwz⟩
  have e : w = z := OnePoint.coe_injective hwz
  subst e
  have h2 : w ∈ IGBlueprint.H → w ∈ points obs :=
    interior_subset (s := {z : ℂ | z ∈ IGBlueprint.H → z ∈ points obs}) hz
  exact ⟨w, h2 hw, rfl⟩

end IGBlueprint.Lib.N27_1
