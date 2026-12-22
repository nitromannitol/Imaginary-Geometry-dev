import IGBlueprint.Lib.N27_1Route
import IGBlueprint.Lib.N27_1Data
import IGBlueprint.Lib.N25_6MaxCutGrounded
import InteractingSLE.GFF.Markov
import IGBlueprint.Lib.N27_1_WallLevels

/-! 27.1: the residual window of a cut is Greenian. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric
open N25_6

theorem ResidualGreen {r : ℝ × PlaneRay} (ha : points (cutResidual WallU r) = points WallU \ r.2.trace r.1)
    {f : ℂ → ℂ} (hf : MapsTo f IGBlueprint.H (points (cutResidual WallU r))) :
    cutResidual WallU r ≤ WallU ∧ Greenian (cutResidual WallU r) := by

  have hle : cutResidual WallU r ≤ WallU := by
    show points (cutResidual WallU r) ⊆ points WallU
    rw [ha]
    exact diff_subset
  have hI : Complex.I ∈ IGBlueprint.H := by
    show 0 < Complex.I.im
    simp
  exact ⟨hle, ⟨f Complex.I, hf hI⟩,
    InteractingSLE.GFF.zbAdmissible_mono hle (properData_aroundI 0).1.2⟩

end IGBlueprint.Lib.N27_1
