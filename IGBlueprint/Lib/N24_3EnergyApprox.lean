import IGBlueprint.Lib.N24_3EnergyChart
import IGBlueprint.Lib.N30_2EnergyDistribution

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped RealInnerProductSpace
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB
namespace IGBlueprint.Lib.N24_3
open IGBlueprint N30_2EnergyTesting N30_2MultiplierRiesz N30_2EnergyDistribution
open N30_2AmbientCov

/-- Source-window compact approximants define a zero-extended
completed energy on any ambient window. Actual compact-test
pairing limits specify its representative even on tests crossing
the artificial boundary of a collar patch. -/
theorem ambient_energyRep_of_approx {A U : Window} (hAU : A≤U)
    (hU : ZBAdmissible U) (hUne : (points U).Nonempty)
    (f : ℕ→zsSub A) (v : gradClosure A (zeroSpace A))
    (hf : Tendsto (fun n=>gradLin A (f n)) atTop (𝓝 v))
    (q : ℂ→ℝ)
    (hq : ∀ φ : Test U,Tendsto (fun n=>∫ z,(f n).1 z*φ z) atTop
      (𝓝 (∫ z,q z*φ z))) :
    EnergyRep (inclEnergy hAU v) q := by
  intro φ
  have h := Filter.Tendsto.inner (𝕜:=ℝ) (tendsto_const_nhds (x:=testVector φ))
    (((inclEnergy hAU).continuous.tendsto v).comp hf)
  change Tendsto (fun n=>⟪testVector φ,inclEnergy hAU (gradLin A (f n))⟫) atTop
    (𝓝 ⟪testVector φ,inclEnergy hAU v⟫) at h
  have he (n : ℕ) : ⟪testVector φ,inclEnergy hAU (gradLin A (f n))⟫=∫ z,(f n).1 z*φ z := by
    rw [inclEnergy_gradLin]
    exact inner_zbRiesz_gradFeat hU (exists_pos_energy_zeroSpace_m7d U.isOpen hUne) φ
      (inclEnergyTest hAU (f n)).2
  simp_rw [he] at h
  exact tendsto_nhds_unique h (hq φ)

/-- A finite set of actual collar energy representatives can be
summed inside the common surviving window. The test integral
hypotheses retain ordinary local integrability of the patches. -/
theorem energyRep_finset_sum {D : Window} {ι : Type*} (J : Finset ι)
    {v : ι→ gradClosure D (zeroSpace D)} {q : ι→ℂ→ℝ}
    (hRep : ∀ i∈J, EnergyRep (v i) (q i))
    (hInt : ∀ (φ : Test D) i,i∈J→Integrable (fun z=>q i z*φ z)) :
    EnergyRep (∑ i∈J,v i) (fun z=>∑ i∈J,q i z) := by
  intro φ
  rw [inner_sum]
  have he : (fun z=>(∑ i∈J,q i z)*φ z)=fun z=>∑ i∈J,q i z*φ z := by
    funext z
    rw [Finset.sum_mul]
  rw [he,integral_finset_sum _ (fun i hi=>hInt φ i hi)]
  apply Finset.sum_congr rfl
  intro i hi
  exact hRep i hi φ

end IGBlueprint.Lib.N24_3
