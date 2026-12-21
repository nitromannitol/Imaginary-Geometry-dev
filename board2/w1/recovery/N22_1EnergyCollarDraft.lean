import IGBlueprint.Lib.N30_2EnergyDistribution
import IGBlueprint.Lib.N30_2EnergyHarmonic

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped RealInnerProductSpace
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm
namespace IGBlueprint.Lib.N22_1
open N30_2MultiplierRiesz N30_2CompletedMultiplier N30_2EnergyDistribution

/-- The compact distribution pairings separate all completed Dirichlet
energy vectors. -/
theorem energy_test_separates {U : Opens ℂ} (hU : ZBAdmissible U)
    {v w : gradClosure U (zeroSpace U)} (h : ∀ φ : TestOn U,⟪testVector φ,v⟫=⟪testVector φ,w⟫) : v=w := by
  obtain ⟨Ω,_,P,z,hP,hZ⟩ := GFFExist.exists_wholePlaneGFF
  refine ext_inner_left ℝ fun u=>?_ 
  refine (denseRange_gradLin U).induction_on u ?_ (fun f=>?_)
  · exact isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)
  · have he : testVector (cmTestOn f)=gradLin U f := Subtype.ext (zbRiesz_cmTestOn hZ hU f)
    simpa only [he] using h (cmTestOn f)

/-- A smooth multiplier with compactly supported derivative lands in the
closed energy subspace of its support, even for an unbounded support such
as the exterior of a collar. -/
theorem mulGrad_mem_supported_of_compact_deriv {U : Opens ℂ} (hUne : (U:Set ℂ).Nonempty) (hU : ZBAdmissible U)
    {ψ : ℂ→ℝ} (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ) (hψgradK : HasCompactSupport (fderiv ℝ ψ))
    {P : ℝ} (hP : 0≤P) (hval : ∀ z,|ψ z|≤P) {B : Set ℂ} (hψB : tsupport ψ⊆B)
    (v : gradClosure U (zeroSpace U)) : mulGrad U ψ hψ v∈supportedEnergy U B := by
  refine (denseRange_gradLin U).induction_on v ?_ (fun f=>?_)
  · exact (Submodule.isClosed_topologicalClosure _).preimage (mulGrad U ψ hψ).continuous
  · rw [actual_mulGrad_test hUne hU hψ hψgradK hP hval]
    apply Submodule.le_topologicalClosure
    refine ⟨testMul U ψ hψ f,?_ ,rfl⟩
    change (fun z=>ψ z*f.1 z)∈zeroSpace ((U : Set ℂ)∩B)
    exact ⟨hψ.mul f.2.1,f.2.2.1.mul_left,
      subset_inter (tsupport_mul_subset_right.trans f.2.2.2) (tsupport_mul_subset_left.trans hψB)⟩

/-- An energy vector annihilating all tests in an open separating collar
splits by smooth cutoffs into energies supported on the two sides.
The transition cutoffs may be chosen disjointly inside that collar. -/
theorem energy_split_of_collar {U : Opens ℂ} (hUne : (U:Set ℂ).Nonempty) (hU : ZBAdmissible U)
    {Y B C : Set ℂ} {ψ θ : ℂ→ℝ}
    (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ) (hθ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) θ)
    (hψK : HasCompactSupport (fderiv ℝ ψ)) (hθK : HasCompactSupport (fderiv ℝ θ))
    {P Q : ℝ} (hP : 0≤P) (hQ : 0≤Q) (hvalψ : ∀ z,|ψ z|≤P) (hvalθ : ∀ z,|θ z|≤Q)
    (hψB : tsupport ψ⊆B) (hθC : tsupport θ⊆C)
    (hcut : tsupport (fun z=>1-ψ z-θ z)⊆Y)
    {v : gradClosure U (zeroSpace U)}
    (hv : ∀ φ : TestOn U,tsupport φ⊆Y → ⟪testVector φ,v⟫=0) :
    ∃ v₁∈supportedEnergy U B,∃ v₂∈supportedEnergy U C,
      v=v₁+v₂ ∧ (∀ φ : TestOn U,tsupport φ⊆Y → ⟪testVector φ,v₁⟫=0 ∧ ⟪testVector φ,v₂⟫=0) := by
  let v₁ := mulGrad U ψ hψ v
  let v₂ := mulGrad U θ hθ v
  have hv₁ := mulGrad_mem_supported_of_compact_deriv hUne hU hψ hψK hP hvalψ hψB v
  have hv₂ := mulGrad_mem_supported_of_compact_deriv hUne hU hθ hθK hQ hvalθ hθC v
  refine ⟨v₁,hv₁,v₂,hv₂,?_ ,?_⟩
  · apply energy_test_separates hU
    intro φ
    rw [inner_add_right,show ⟪testVector φ,v₁⟫=⟪testVector (cutoffTest ψ hψ φ),v⟫ from inner_mulGrad_test hUne hU hψ hψK hP hvalψ φ v,
      show ⟪testVector φ,v₂⟫=⟪testVector (cutoffTest θ hθ φ),v⟫ from inner_mulGrad_test hUne hU hθ hθK hQ hvalθ φ v]
    have hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z=>1-ψ z-θ z) := (contDiff_const.sub hψ).sub hθ
    let ξ := cutoffTest (fun z=>1-ψ z-θ z) hχ φ
    have hξY : tsupport ξ⊆Y := tsupport_mul_subset_left.trans hcut
    have hξ := hv ξ hξY
    have hsum : φ=cutoffTest ψ hψ φ+cutoffTest θ hθ φ+ξ := by
      ext z
      change φ z=ψ z*φ z+θ z*φ z+(1-ψ z-θ z)*φ z
      ring
    let D := energyDist hUne hU v
    change D φ=D (cutoffTest ψ hψ φ)+D (cutoffTest θ hθ φ)
    change D ξ=0 at hξ
    conv_lhs => rw [hsum]
    rw [map_add,map_add,hξ,add_zero]
  · intro φ hφY
    constructor
    · rw [show ⟪testVector φ,v₁⟫=⟪testVector (cutoffTest ψ hψ φ),v⟫ from inner_mulGrad_test hUne hU hψ hψK hP hvalψ φ v]
      exact hv _ (tsupport_mul_subset_right.trans hφY)
    · rw [show ⟪testVector φ,v₂⟫=⟪testVector (cutoffTest θ hθ φ),v⟫ from inner_mulGrad_test hUne hU hθ hθK hQ hvalθ φ v]
      exact hv _ (tsupport_mul_subset_right.trans hφY)

end IGBlueprint.Lib.N22_1
