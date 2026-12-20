import IGBlueprint.Lib.N22_1AmbientResidual
import IGBlueprint.Lib.N22_1GroundPlateau

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped RealInnerProductSpace
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm InteractingSLE.GFF
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N30_2AmbientCov N30_2EnergyDistribution N30_2CompletedMultiplier

/-- The ambient Green source correction has the same limit along the
common collar tests as on the retained test. The residual energy is
supported inside the plateau, where the source vanishes. -/
theorem grounded_predictor_limit {U V : Opens ℂ} (hU : ZBAdmissible U)
    (hVU : V≤U) (hVne : (V:Set ℂ).Nonempty)
    {B : Set ℂ} (S φ : TestOn U) (hS : Disjoint (tsupport S) B)
    (χ : ℕ→TestOn U) {v : gradClosure V (zeroSpace V)}
    (hv : v∈supportedEnergy V B)
    (hχ : Tendsto (fun n=>ambientVector V (χ n)) atTop (𝓝 (ambientVector V φ-v))) :
    Tendsto (fun n=>greenCov (points V) S (χ n)) atTop
      (𝓝 (greenCov (points V) S φ)) := by
  have ho := ambientVector_inner_supported_zero hU hVU hVne S hS hv
  have h : Tendsto (fun n=>⟪ambientVector V S,ambientVector V (χ n)⟫) atTop (𝓝 ⟪ambientVector V S,ambientVector V φ-v⟫) :=
    tendsto_const_nhds.inner hχ
  rw [inner_sub_right,ho,sub_zero] at h
  have he (ψ : TestOn U) : greenCov (points V) S ψ=⟪ambientVector V S,ambientVector V ψ⟫ := by
    exact ambient_cov_eq_inner hU hVU S ψ
  simp_rw [he]
  exact h

end IGBlueprint.Lib.N22_1
