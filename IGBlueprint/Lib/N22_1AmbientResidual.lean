import IGBlueprint.Lib.N22_1AmbientIso
import IGBlueprint.Lib.N22_1EnergyRange

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped RealInnerProductSpace
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm InteractingSLE.GFF
namespace IGBlueprint.Lib.N22_1
open N30_2AmbientCov N30_2EnergyDistribution N30_2MultiplierRiesz N30_2CompletedMultiplier

/-- The ambient test pairing is preserved by the completed energy
inclusion, also for a test crossing the traced set. -/
theorem ambientVector_inner_incl {U V A : Opens ℂ}
    (hU : ZBAdmissible U) (hVU : V≤U) (hAV : A≤V)
    (hAne : (A:Set ℂ).Nonempty) (φ : TestOn U) (v : gradClosure A (zeroSpace A)) :
    ⟪ambientVector V φ,inclEnergy hAV v⟫=⟪ambientVector A φ,v⟫ := by
  refine (denseRange_gradLin A).induction_on v ?_ (fun f=>?_)
  · exact isClosed_eq (continuous_const.inner (inclEnergy hAV).continuous) (continuous_const.inner continuous_id)
  · have hVne : (V:Set ℂ).Nonempty := hAne.mono hAV
    rw [inclEnergy_gradLin]
    change ⟪ambientRiesz V φ,gradFeat V (inclEnergyTest hAV f).1⟫=⟪ambientRiesz A φ,gradFeat A f.1⟫
    rw [inner_ambientRiesz_gradFeat hU hVU (exists_pos_energy_zeroSpace_m7d V.isOpen hVne) _ (inclEnergyTest hAV f).2,
      inner_ambientRiesz_gradFeat hU (hAV.trans hVU) (exists_pos_energy_zeroSpace_m7d A.isOpen hAne) _ f.2]
    rfl

/-- An ambient test whose support is disjoint from a completed supported
energy has zero pairing with it in the surviving domain. -/
theorem ambientVector_inner_supported_zero {U V : Opens ℂ}
    (hU : ZBAdmissible U) (hVU : V≤U) (hVne : (V:Set ℂ).Nonempty)
    {B : Set ℂ} (φ : TestOn U) (hφ : Disjoint (tsupport φ) B)
    {v : gradClosure V (zeroSpace V)} (hv : v∈supportedEnergy V B) :
    ⟪ambientVector V φ,v⟫=0 := by
  let T : Submodule ℝ (gradClosure V (zeroSpace V)) :=
    ((zsSub ((V:Set ℂ)∩B)).comap (zsSub V).subtype).map (gradLin V)
  have hT : (T:Set _)⊆{w|⟪ambientVector V φ,w⟫=0} := by
    rintro _ ⟨f,hf,rfl⟩
    change f.1∈zeroSpace ((V:Set ℂ)∩B) at hf
    change ⟪ambientRiesz V φ,gradFeat V f⟫=0
    rw [inner_ambientRiesz_gradFeat hU hVU (exists_pos_energy_zeroSpace_m7d V.isOpen hVne) _ f.2]
    have he (z : ℂ) : f.1 z*φ z=0 := by
      by_cases hz : z∈B
      · rw [image_eq_zero_of_notMem_tsupport (fun h=>Set.disjoint_left.1 hφ h hz),mul_zero]
      · rw [image_eq_zero_of_notMem_tsupport (fun h=>hz (hf.2.2 h).2),zero_mul]
    simp [he]
  exact closure_minimal hT (isClosed_eq (continuous_const.inner continuous_id) continuous_const) hv

end IGBlueprint.Lib.N22_1
