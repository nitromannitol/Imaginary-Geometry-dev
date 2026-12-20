import IGBlueprint.Lib.N22_1AmbientResidual
import IGBlueprint.Lib.N22_1CollarTransport

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped RealInnerProductSpace
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm InteractingSLE.GFF
namespace IGBlueprint.Lib.N22_1
open N30_2CompletedMultiplier N30_2MultiplierRiesz N30_2AmbientCov N30_2EnergyDistribution

/-- Moving a smooth compact multiplier to the ambient test in an energy
pairing is valid even when the test crosses the removed trace. -/
theorem inner_ambientVector_mulGrad {U V : Opens ℂ} (hU : ZBAdmissible U)
    (hVU : V≤U) (hVne : (V:Set ℂ).Nonempty) {χ : ℂ→ℝ}
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχK : HasCompactSupport (fderiv ℝ χ))
    {P : ℝ} (hP : 0≤P) (hval : ∀ z,|χ z|≤P) (φ : TestOn U)
    (v : gradClosure V (zeroSpace V)) :
    ⟪ambientVector V φ,mulGrad V χ hχ v⟫=⟪ambientVector V (cutoffTest χ hχ φ),v⟫ := by
  refine (denseRange_gradLin V).induction_on v ?_ (fun f=>?_)
  · exact isClosed_eq (continuous_const.inner (mulGrad V χ hχ).continuous) (continuous_const.inner continuous_id)
  · rw [actual_mulGrad_test hVne (zbAdmissible_mono hVU hU) hχ hχK hP hval]
    change ⟪ambientRiesz V φ,gradFeat V (testMul V χ hχ f)⟫=⟪ambientRiesz V (cutoffTest χ hχ φ),gradFeat V f⟫
    have hp := exists_pos_energy_zeroSpace_m7d V.isOpen hVne
    rw [inner_ambientRiesz_gradFeat hU hVU hp φ (testMul V χ hχ f).2,
      inner_ambientRiesz_gradFeat hU hVU hp _ f.2]
    apply integral_congr_ae
    exact ae_of_all _ fun z=>by change χ z*f.1 z*φ z=f.1 z*(χ z*φ z);ring

end IGBlueprint.Lib.N22_1
