import IGBlueprint.Lib.N24_3EnergyChart
import IGBlueprint.Lib.N4_1Corr

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped RealInnerProductSpace
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB
namespace IGBlueprint.Lib.N24_3
open IGBlueprint N30_2EnergyTesting N30_2MultiplierRiesz

/-- The existing genuine half-plane collar approximation represents
the cut-off zero-trace function by an element of completed
zero-boundary energy; retaining its scalar test pairing is needed
for grounded-mean uniqueness. -/
theorem halfCut_energyRep {W : Window} {G : ℂ→ℝ} (hWH : points W⊆H)
    (hne : (points W).Nonempty) (hG : N4_1.HalfCut W G) :
    ∃ v : gradClosure W (zeroSpace W),EnergyRep v G := by
  have hW := zbAdmissible_of_subset_H hWH
  obtain ⟨v,hv⟩ := N4_1.exists_tendsto_gradFeat_cutH_half hG hWH
  let f : ℕ→zsSub W := fun n=>⟨N4_1.cutC G n,N4_1.mem_zeroSpace_cutH_half hG n⟩
  have hm : v∈gradClosure W (zeroSpace W) :=
    (Submodule.isClosed_topologicalClosure _).mem_of_tendsto hv
      (Eventually.of_forall fun n=>(gradLin W (f n)).2)
  let v' : gradClosure W (zeroSpace W) := ⟨v,hm⟩
  have hlim : Tendsto (fun n=>gradLin W (f n)) atTop (𝓝 v') :=
    tendsto_subtype_rng.2 hv
  refine ⟨v',fun φ=>?_⟩
  have H := Filter.Tendsto.inner (𝕜:=ℝ) (tendsto_const_nhds (x:=testVector φ)) hlim
  change Tendsto (fun n=>⟪testVector φ,gradLin W (f n)⟫) atTop
    (𝓝 ⟪testVector φ,v'⟫) at H
  have he (n : ℕ) : ⟪testVector φ,gradLin W (f n)⟫=
      ∫ z,N4_1.cutC G n z*φ z :=
    inner_zbRiesz_gradFeat hW (exists_pos_energy_zeroSpace_m7d W.isOpen hne) φ (f n).2
  simp_rw [he] at H
  exact tendsto_nhds_unique H (N4_1.tendsto_integral_cutH_half hG hWH φ)

/-- Transfer each local zero-trace collar patch back to its actual
physical domain with the identical energy representation. -/
theorem collar_patch_energyRep {U V : Window} {F : ℂ→ℂ} (hF :
    SupercriticalConformalCovariance.IsConformalBijection F (points U) (points V))
    (hU : ZBAdmissible U) (hUne : (points U).Nonempty)
    (hVH : points V⊆H) {G : ℂ→ℝ} (hG : N4_1.HalfCut V G) :
    ∃ v : gradClosure U (zeroSpace U),EnergyRep v (G ∘ F) := by
  have hVne : (points V).Nonempty := by
    obtain ⟨z,hz⟩ := hUne
    exact ⟨F z,hF.2.mapsTo hz⟩
  obtain ⟨v,hv⟩ := halfCut_energyRep hVH hVne hG
  exact ⟨pullEnergy hF v,energyRep_pullEnergy hF hU (zbAdmissible_of_subset_H hVH) hUne hVne hv⟩

end IGBlueprint.Lib.N24_3
