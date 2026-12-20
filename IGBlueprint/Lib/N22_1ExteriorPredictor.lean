import IGBlueprint.Lib.N22_1ExteriorEnergyRep
import IGBlueprint.Lib.N22_1PlaneCollarRange

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace ProbabilityTheory
open scoped RealInnerProductSpace
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovGauss
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N30_2EnergyTesting N30_2EnergyHarmonic N30_2CompletedMultiplier N30_2EnergyDistribution

/-- The cut exterior bank mean has the same limiting pairing along
the whole-plane collar predictor, since its harmonic energy pairing
with the residual on the exterior side is zero. -/
theorem plane_harmonic_predictor_limit {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω→PlaneField} (hh : IsWholePlaneGFF h P)
    {D B : Window} (hD : ZBAdmissible D) (hBD : B≤D)
    {f : ℂ→ℝ} {v : gradClosure D (zeroSpace D)}
    (hRep : EnergyRep v f) (hH : Harmonic (points B) f)
    (hPair : ∀ φ : TestC0,⟪(memLp_pair hh φ).toLp (pairProc h φ),cmIso hh D v⟫=∫ z,f z*φ.1 z)
    (φ : TestC0) (χ : ℕ→TestC0) (w : gradClosure B (zeroSpace B))
    (hLim : Tendsto (fun n=>(memLp_pair hh (χ n)).toLp (pairProc h (χ n))) atTop
      (𝓝 ((memLp_pair hh φ).toLp (pairProc h φ)-cmIso hh B w))) :
    Tendsto (fun n=>∫ z,f z*(χ n).1 z) atTop (𝓝 (∫ z,f z*φ.1 z)) := by
  have hH' : Harmonic (points D∩points B) f := fun z hz=>hH z hz.2
  have hv := harmonic_energy_orthogonal hD hRep hH'
  have hw : inclEnergy hBD w∈supportedEnergy D (points B) := by
    change inclEnergy hBD w∈supportedEnergy D (B:Set ℂ)
    rw [supportedEnergy_eq_range hBD]
    exact ⟨w,rfl⟩
  have hZ : ⟪cmIso hh B w,cmIso hh D v⟫=0 := by
    rw [←cmIso_inclEnergy hh hBD,LinearIsometry.inner_map_map]
    exact (Submodule.mem_orthogonal _ _).1 hv _ hw
  have h : Tendsto (fun n=>⟪(memLp_pair hh (χ n)).toLp (pairProc h (χ n)),cmIso hh D v⟫) atTop
      (𝓝 ⟪(memLp_pair hh φ).toLp (pairProc h φ)-cmIso hh B w,cmIso hh D v⟫) :=
    hLim.inner (tendsto_const_nhds (x:=cmIso hh D v))
  rw [inner_sub_left,hZ,sub_zero] at h
  simp_rw [hPair] at h
  exact h

end IGBlueprint.Lib.N22_1
