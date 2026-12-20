import IGBlueprint.Lib.N22_1CollarTransport

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped RealInnerProductSpace
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm InteractingSLE.GFF
namespace IGBlueprint.Lib.N22_1
open N30_2MultiplierRiesz N30_2EnergyDistribution

/-- Riesz representatives are linear as a function of the actual
ambient smooth test, as follows from the distributional energy pairing. -/
def testVectorLin {U : Opens ℂ} (hUne : (U:Set ℂ).Nonempty) (hU : ZBAdmissible U) :
    TestOn U →ₗ[ℝ] gradClosure U (zeroSpace U) where
  toFun := testVector
  map_add' φ ψ := by
    apply ext_inner_right ℝ
    intro v
    change ⟪testVector (φ+ψ),v⟫=⟪testVector φ+testVector ψ,v⟫
    rw [inner_add_left]
    change energyDist hUne hU v (φ+ψ)=energyDist hUne hU v φ+energyDist hUne hU v ψ
    rw [map_add]
  map_smul' c φ := by
    apply ext_inner_right ℝ
    intro v
    rw [RingHom.id_apply,real_inner_smul_left]
    change energyDist hUne hU v (c • φ)=c*energyDist hUne hU v φ
    rw [map_smul,smul_eq_mul]

/-- A projection onto the closed span of a collar's actual smooth
field tests is approached by a sequence of individual collar tests. -/
theorem exists_collar_approx {U Y : Opens ℂ} (hUne : (U:Set ℂ).Nonempty) (hU : ZBAdmissible U) (hYU : Y≤U)
    {v : gradClosure U (zeroSpace U)} (hv : v∈(collarNull U (Y:Set ℂ))ᗮ) :
    ∃ f : ℕ→TestOn Y,Tendsto (fun n=>testVector (testIncl Y U (f n))) atTop (𝓝 v) := by
  let T := (testVectorLin hUne hU).comp (testIncl Y U).toLinearMap
  have hRange : (Set.range T)=testVector '' {φ : TestOn U|tsupport φ⊆(Y:Set ℂ)} := by
    ext w
    constructor
    · rintro ⟨φ,rfl⟩
      refine ⟨testIncl Y U φ,?_,rfl⟩
      change tsupport (⇑(testIncl Y U φ))⊆(Y:Set ℂ)
      rw [coe_testIncl hYU]
      exact φ.tsupport_subset
    · rintro ⟨φ,hφ,rfl⟩
      let ψ : TestOn Y := ⟨φ,φ.contDiff,φ.hasCompactSupport,hφ⟩
      refine ⟨ψ,?_⟩
      change testVector (testIncl Y U ψ)=testVector φ
      congr 1
      ext z
      rw [coe_testIncl hYU]
      rfl
  have hS : Submodule.span ℝ (testVector '' {φ : TestOn U|tsupport φ⊆(Y:Set ℂ)})=LinearMap.range T := by
    rw [←hRange]
    change Submodule.span ℝ (↑(LinearMap.range T):Set (gradClosure U (zeroSpace U)))=_
    exact Submodule.span_eq _
  unfold collarNull at hv
  rw [hS,Submodule.orthogonal_orthogonal_eq_closure] at hv
  obtain ⟨g,hg,hlim⟩ := mem_closure_iff_seq_limit.1 hv
  choose f hf using hg
  refine ⟨f,?_⟩
  change Tendsto (fun n=>T (f n)) atTop (𝓝 v)
  simpa only [hf] using hlim

end IGBlueprint.Lib.N22_1
