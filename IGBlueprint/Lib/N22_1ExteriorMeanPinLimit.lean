import IGBlueprint.Lib.N22_1ExteriorPredictor
import IGBlueprint.Lib.N22_1RestoreMeanPin

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovGauss
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N30_2EnergyTesting N30_2EnergyHarmonic

/-- On the untouched exterior, restoring the common mass of the
collar predictors converts the finite-energy pinned mean limit
into the full distributional mean limit. -/
theorem exterior_mean_pin_limit {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω→PlaneField} (hh : IsWholePlaneGFF h P) {D B : Window}
    (hD : ZBAdmissible D) (hBD : B≤D)
    {f : ℂ→ℝ} {v : gradClosure D (zeroSpace D)}
    (hRep : EnergyRep v f) (hH : Harmonic (points B) f)
    (hPair : ∀ φ : TestC0,⟪(memLp_pair hh φ).toLp (pairProc h φ),cmIso hh D v⟫=∫ z,f z*φ.1 z)
    {M : PlaneField} {E : Set ℂ} (hM : Represents M E f)
    (α : PlaneTest) (hα : mass α=1) (hαE : tsupport α⊆E)
    (φ : PlaneTest) (hφ : tsupport φ⊆E) (χ : ℕ→PlaneTest)
    (hχ : ∀ n,tsupport (χ n)⊆E) (hmass : ∀ n,mass (χ n)=mass φ)
    (w : gradClosure B (zeroSpace B))
    (hLim : Tendsto (fun n=>(memLp_pair hh (pinZeroTest α hα (χ n))).toLp
      (pairProc h (pinZeroTest α hα (χ n)))) atTop
      (𝓝 ((memLp_pair hh (pinZeroTest α hα φ)).toLp
        (pairProc h (pinZeroTest α hα φ))-cmIso hh B w))) :
    Tendsto (fun n=>M (χ n)) atTop (𝓝 (M φ)) := by
  have hpin (ξ : PlaneTest) (hξ : tsupport ξ⊆E) :
      tsupport (pinZeroTest α hα ξ).1⊆E := by
    change tsupport (fun z=>ξ z-mass ξ*α z)⊆E
    exact (tsupport_sub _ _).trans
      (union_subset hξ ((tsupport_smul_subset_right (fun _ : ℂ=>mass ξ) (⇑α)).trans hαE))
  have h := plane_harmonic_predictor_limit hh hD hBD hRep hH hPair
    (pinZeroTest α hα φ) (fun n=>pinZeroTest α hα (χ n)) w hLim
  rw [←hM _ (hpin φ hφ)] at h
  apply restore_mean_pin_limit M α hα φ χ hmass
  exact h.congr fun n=>(hM _ (hpin (χ n) (hχ n))).symm

end IGBlueprint.Lib.N22_1
