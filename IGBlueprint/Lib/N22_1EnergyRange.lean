import IGBlueprint.Lib.N22_1EnergyOrthogonal

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped RealInnerProductSpace
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm
namespace IGBlueprint.Lib.N22_1
open N30_2CompletedMultiplier N30_2EnergyDistribution N30_2MultiplierRiesz

/-- The closed supported energy subspace on an open side of a collar is
exactly the isometric image of its own completed Dirichlet space. -/
theorem supportedEnergy_eq_range {U A : Opens ℂ} (hAU : A≤U) :
    supportedEnergy U (A:Set ℂ)=LinearMap.range (inclEnergy hAU).toLinearMap := by
  have hE : (U:Set ℂ)∩(A:Set ℂ)=(A:Set ℂ) := inter_eq_right.mpr hAU
  apply le_antisymm
  · unfold supportedEnergy
    rw [hE]
    apply Submodule.topologicalClosure_minimal
    · rintro v ⟨f,hf,rfl⟩
      change f.1∈zeroSpace A at hf
      refine ⟨gradLin A ⟨f.1,hf⟩,?_⟩
      rw [LinearIsometry.coe_toLinearMap,inclEnergy_gradLin]
      rfl
    · exact (inclEnergy hAU).isometry.isClosedEmbedding.isClosed_range
  · rintro v ⟨w,rfl⟩
    change inclEnergy hAU w∈supportedEnergy U (A:Set ℂ)
    refine (denseRange_gradLin A).induction_on w ?_ (fun f=>?_)
    · exact (Submodule.isClosed_topologicalClosure _).preimage (inclEnergy hAU).continuous
    · rw [inclEnergy_gradLin]
      apply Submodule.le_topologicalClosure
      refine ⟨inclEnergyTest hAU f,?_,rfl⟩
      change f.1∈zeroSpace ((U:Set ℂ)∩(A:Set ℂ))
      rw [hE]
      exact f.2

/-- A test disjoint from the support of a completed energy vector has
zero pairing with that energy. -/
theorem testVector_inner_supported_zero {U : Opens ℂ} (hUne : (U:Set ℂ).Nonempty) (hU : ZBAdmissible U)
    {B : Set ℂ} (φ : TestOn U) (hφ : Disjoint (tsupport φ) B)
    {v : gradClosure U (zeroSpace U)} (hv : v∈supportedEnergy U B) : ⟪testVector φ,v⟫=0 := by
  let T : Submodule ℝ (gradClosure U (zeroSpace U)) := ((zsSub ((U:Set ℂ)∩B)).comap (zsSub U).subtype).map (gradLin U)
  have hT : (T : Set _)⊆{w|⟪testVector φ,w⟫=0} := by
    rintro _ ⟨f,hf,rfl⟩
    change f.1∈zeroSpace ((U:Set ℂ)∩B) at hf
    change ⟪zbRiesz U φ,gradFeat U f⟫=0
    rw [inner_zbRiesz_gradFeat hU (exists_pos_energy_zeroSpace_m7d U.isOpen hUne) φ f.2]
    have he (z : ℂ) : f.1 z*φ z=0 := by
      by_cases hz : z∈B
      · have hn : z∉tsupport φ := fun h=>Set.disjoint_left.1 hφ h hz
        rw [image_eq_zero_of_notMem_tsupport hn,mul_zero]
      · have hn : z∉tsupport f.1 := fun h=>hz (hf.2.2 h).2
        rw [image_eq_zero_of_notMem_tsupport hn,zero_mul]
    simp [he]
  have hclosed : IsClosed {w : gradClosure U (zeroSpace U)|⟪testVector φ,w⟫=0} := isClosed_eq (continuous_const.inner continuous_id) continuous_const
  exact closure_minimal hT hclosed hv

end IGBlueprint.Lib.N22_1
