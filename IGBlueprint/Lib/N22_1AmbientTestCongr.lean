import IGBlueprint.Lib.N22_1AmbientIso

set_option autoImplicit false
noncomputable section
open Set Topology TopologicalSpace
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N30_2EnergyDistribution N30_2AmbientCov

/-- The same compact test function has the same ambient Riesz energy
regardless of the larger test window in which it was packaged. -/
theorem ambientVector_congr_test {A U V : Window} (φ : Test U) (ψ : Test V)
    (h : (φ:ℂ→ℝ)=ψ) : ambientVector A φ=ambientVector A ψ := by
  apply Subtype.ext
  change ambientRiesz A φ=ambientRiesz A ψ
  unfold ambientRiesz
  rw [h]

end IGBlueprint.Lib.N22_1
