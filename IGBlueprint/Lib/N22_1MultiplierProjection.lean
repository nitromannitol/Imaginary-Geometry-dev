import IGBlueprint.Lib.N22_1EnergyRange
import IGBlueprint.Lib.N22_1CollarTransport
import Mathlib.Analysis.InnerProductSpace.Adjoint

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped RealInnerProductSpace
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm
namespace IGBlueprint.Lib.N22_1
open N30_2CompletedMultiplier N30_2MultiplierRiesz N30_2EnergyDistribution

/-- A multiplier equal to one on the support of an energy vector leaves
its energy pairing with every other vector unchanged. -/
theorem inner_mulGrad_of_supported {U : Opens ℂ} (hUne : (U:Set ℂ).Nonempty) (hU : ZBAdmissible U)
    {χ : ℂ→ℝ} (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχK : HasCompactSupport (fderiv ℝ χ))
    {P : ℝ} (hP : 0≤P) (hval : ∀ z,|χ z|≤P) {B : Set ℂ} (hone : EqOn χ (fun _=>1) B)
    {v : gradClosure U (zeroSpace U)} (hv : v∈supportedEnergy U B)
    (w : gradClosure U (zeroSpace U)) : ⟪v,mulGrad U χ hχ w⟫=⟪v,w⟫ := by
  let S := ((zsSub ((U:Set ℂ)∩B)).comap (zsSub U).subtype).map (gradLin U)
  have hS : (S:Set _)⊆{v : gradClosure U (zeroSpace U)|⟪v,mulGrad U χ hχ w⟫=⟪v,w⟫} := by
    rintro _ ⟨f,hf,rfl⟩
    change f.1∈zeroSpace ((U:Set ℂ)∩B) at hf
    obtain ⟨Ω,_,Q,Z,hQ,hZ⟩ := GFFExist.exists_wholePlaneGFF
    letI := hQ
    have he : testVector (cmTestOn f)=gradLin U f := Subtype.ext (zbRiesz_cmTestOn hZ hU f)
    change ⟪gradLin U f,mulGrad U χ hχ w⟫=⟪gradLin U f,w⟫
    rw [←he,inner_mulGrad_test hUne hU hχ hχK hP hval]
    have hcut : cutoffTest χ hχ (cmTestOn f)=cmTestOn f := by
      ext z
      change χ z*cmTestOn f z=cmTestOn f z
      by_cases hz : z∈B
      · rw [hone hz,one_mul]
      · have hzero : cmTestOn f z=0 := image_eq_zero_of_notMem_tsupport (fun h=>hz (hf.2.2 (tsupport_cmTest_subset f.2 h)).2)
        rw [hzero,mul_zero]
    rw [hcut]
  have hc : IsClosed {v : gradClosure U (zeroSpace U)|⟪v,mulGrad U χ hχ w⟫=⟪v,w⟫} :=
    isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)
  exact closure_minimal hS hc hv

/-- Restricting a completed ambient energy to a smooth compactly
supported common interior, and embedding it in the other ambient
energy, transports the corresponding compact-test Riesz vectors. -/
def localEnergyTransport {U V A : Opens ℂ} (hAU : A≤U) (hAV : A≤V)
    (χ : ℂ→ℝ) (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) :
    gradClosure V (zeroSpace V)→L[ℝ] gradClosure U (zeroSpace U) :=
  (inclEnergy hAU).toContinuousLinearMap.comp ((inclEnergy hAV).toContinuousLinearMap.adjoint.comp (mulGrad V χ hχ))

/-- On a compactly supported inner residual energy, the adjoint of
localization is just the other ambient isometric inclusion. -/
theorem localEnergyTransport_adjoint_supported {U V A : Opens ℂ} (hAU : A≤U) (hAV : A≤V)
    (hVne : (V:Set ℂ).Nonempty) (hV : ZBAdmissible V)
    {χ : ℂ→ℝ} (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχK : HasCompactSupport (fderiv ℝ χ))
    {P : ℝ} (hP : 0≤P) (hval : ∀ z,|χ z|≤P) {B : Set ℂ} (hone : EqOn χ (fun _=>1) B)
    {v : gradClosure A (zeroSpace A)} (hv : inclEnergy hAV v∈supportedEnergy V B) :
    (localEnergyTransport hAU hAV χ hχ).adjoint (inclEnergy hAU v)=inclEnergy hAV v := by
  unfold localEnergyTransport
  rw [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_adjoint]
  have he : (inclEnergy hAU).toContinuousLinearMap.adjoint (inclEnergy hAU v)=v := by
    apply ext_inner_left ℝ
    intro w
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact (inclEnergy hAU).inner_map_map w v
  rw [he]
  apply ext_inner_left ℝ
  intro w
  rw [ContinuousLinearMap.adjoint_inner_right]
  rw [real_inner_comm]
  change ⟪inclEnergy hAV v,mulGrad V χ hχ w⟫=⟪w,inclEnergy hAV v⟫
  rw [inner_mulGrad_of_supported hVne hV hχ hχK hP hval hone hv,real_inner_comm]

/-- Common compact tests are transported exactly by the adjoint of
the local energy map. -/
theorem localEnergyTransport_adjoint_test {U V A : Opens ℂ} (hAU : A≤U) (hAV : A≤V)
    (hUne : (U:Set ℂ).Nonempty) (hU : ZBAdmissible U)
    (hVne : (V:Set ℂ).Nonempty) (hV : ZBAdmissible V) (hAne : (A:Set ℂ).Nonempty)
    {χ : ℂ→ℝ} (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχK : HasCompactSupport (fderiv ℝ χ))
    {P : ℝ} (hP : 0≤P) (hval : ∀ z,|χ z|≤P) (hχA : tsupport χ⊆(A:Set ℂ))
    (φ : TestOn U) (ψ : TestOn V) (hφA : tsupport φ⊆(A:Set ℂ)) (hψA : tsupport ψ⊆(A:Set ℂ))
    (hφψ : (φ:ℂ→ℝ)=ψ) (hone : EqOn χ (fun _=>1) (tsupport ψ)) :
    (localEnergyTransport hAU hAV χ hχ).adjoint (testVector φ)=testVector ψ := by
  apply ext_inner_left ℝ
  intro w
  rw [ContinuousLinearMap.adjoint_inner_right,real_inner_comm]
  unfold localEnergyTransport
  simp only [ContinuousLinearMap.comp_apply]
  have hRange : mulGrad V χ hχ w∈LinearMap.range (inclEnergy hAV).toLinearMap := by
    rw [←supportedEnergy_eq_range hAV]
    exact mulGrad_mem_supported_of_compact_deriv hVne hV hχ hχK hP hval hχA w
  obtain ⟨u,hu⟩ := hRange
  change inclEnergy hAV u=mulGrad V χ hχ w at hu
  have hAdj : (inclEnergy hAV).toContinuousLinearMap.adjoint (mulGrad V χ hχ w)=u := by
    rw [←hu]
    apply ext_inner_left ℝ
    intro y
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact (inclEnergy hAV).inner_map_map y u
  rw [hAdj]
  rw [real_inner_comm (testVector ψ) w]
  change ⟪testVector φ,inclEnergy hAU u⟫=⟪testVector ψ,w⟫
  rw [inner_inclEnergy_local hUne hU hAne hAU φ hφA]
  have hlocal : localTest φ hφA=localTest ψ hψA := by
    ext z
    exact congrFun hφψ z
  rw [hlocal,←inner_inclEnergy_local hVne hV hAne hAV ψ hψA,hu,inner_mulGrad_test hVne hV hχ hχK hP hval]
  have he : cutoffTest χ hχ ψ=ψ := by
    ext z
    change χ z*ψ z=ψ z
    by_cases hz : z∈tsupport ψ
    · rw [hone hz,one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hz,mul_zero]
  rw [he]

end IGBlueprint.Lib.N22_1
