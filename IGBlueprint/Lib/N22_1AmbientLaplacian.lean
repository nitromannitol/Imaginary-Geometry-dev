import IGBlueprint.Lib.N30_2EnergyDistribution
import IGBlueprint.Lib.N2_2PTest

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped RealInnerProductSpace
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm InteractingSLE.GFF
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N30_2AmbientCov N30_2EnergyDistribution N30_2LocalEnergySpace

/-- The ambient Riesz representation of a test is linear, even if its
support meets the removed set. -/
theorem ambientRiesz_sub {U A : Opens ℂ} (hU : ZBAdmissible U) (hAU : A≤U) (φ ψ : TestOn U) :
    ambientRiesz A (φ-ψ)=ambientRiesz A φ-ambientRiesz A ψ := by
  by_cases hp : ∃ g∈zeroSpace A,0<dirichletEnergyOn A g
  · let v : gradClosure A (zeroSpace A) := ⟨ambientRiesz A (φ-ψ),ambientRiesz_mem A (φ-ψ)⟩
    let w : gradClosure A (zeroSpace A) := ⟨ambientRiesz A φ-ambientRiesz A ψ,sub_mem (ambientRiesz_mem A φ) (ambientRiesz_mem A ψ)⟩
    suffices h : v=w from congrArg Subtype.val h
    apply ext_inner_left ℝ
    intro u
    refine (denseRange_gradLin A).induction_on u ?_ (fun f=>?_)
    · exact isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)
    · rw [real_inner_comm,show ⟪gradLin A f,w⟫=⟪w,gradLin A f⟫ from real_inner_comm _ _]
      change ⟪ambientRiesz A (φ-ψ),gradFeat A f⟫=⟪ambientRiesz A φ-ambientRiesz A ψ,gradFeat A f⟫
      rw [inner_sub_left,inner_ambientRiesz_gradFeat hU hAU hp _ f.2,inner_ambientRiesz_gradFeat hU hAU hp _ f.2,
        inner_ambientRiesz_gradFeat hU hAU hp _ f.2,←integral_sub]
      · congr 1
        funext z
        change f.1 z*(φ z-ψ z)=f.1 z*φ z-f.1 z*ψ z
        ring
      · exact (f.2.1.continuous.mul φ.continuous).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left
      · exact (f.2.1.continuous.mul ψ.continuous).integrable_of_hasCompactSupport ψ.hasCompactSupport.mul_left
  · rw [eq_zero_of_mem_gradClosure_of_nopos (isDNSpace_zeroSpace A) hp (ambientRiesz_mem A (φ-ψ)),
      eq_zero_of_mem_gradClosure_of_nopos (isDNSpace_zeroSpace A) hp (ambientRiesz_mem A φ),
      eq_zero_of_mem_gradClosure_of_nopos (isDNSpace_zeroSpace A) hp (ambientRiesz_mem A ψ),sub_zero]

theorem ambientCov_sub {U A : Opens ℂ} (hU : ZBAdmissible U) (hAU : A≤U) (φ ψ χ : TestOn U) :
    greenCov (points A) (φ-ψ) χ=greenCov (points A) φ χ-greenCov (points A) ψ χ := by
  change zeroGFFTestCov A ((φ-ψ : TestOn U):ℂ→ℝ) χ=zeroGFFTestCov A φ χ-zeroGFFTestCov A ψ χ
  rw [ambient_cov_eq_inner hU hAU (φ-ψ) χ,ambient_cov_eq_inner hU hAU φ χ,ambient_cov_eq_inner hU hAU ψ χ,ambientRiesz_sub hU hAU,inner_sub_left]

/-- Inverting the normalized Laplacian of a compactly supported smooth
function in the surviving open domain returns that very function on
all ambient tests. -/
theorem ambient_green_laplacian {U A : Opens ℂ} (hU : ZBAdmissible U) (hAU : A≤U)
    (f : zsSub A) (φ : TestOn U) : greenCov (points A) (negLap f.1) φ=∫ z,f.1 z*φ z := by
  let ψ := testIncl A U (cmTestOn f)
  have hψ : (ψ:ℂ→ℝ)=negLap f.1 := by
    funext z
    rw [coe_testIncl hAU,cmTestOn_apply,cmTest_apply,N2_2Integrand.negLap_eq (f.2.1.of_le (by simp))]
    rfl
  rw [←hψ]
  change zeroGFFTestCov A ψ φ=_
  rw [ambient_cov_eq_inner hU hAU]
  by_cases hp : ∃ g∈zeroSpace A,0<dirichletEnergyOn A g
  · have hA := zbAdmissible_mono hAU hU
    obtain ⟨Ω,_,P,h,hP,hG⟩ := GFFExist.exists_wholePlaneGFF
    letI := hP
    have hR : ambientRiesz A ψ=zbRiesz A (cmTestOn f) := by
      let v : gradClosure A (zeroSpace A) := ⟨ambientRiesz A ψ,ambientRiesz_mem A ψ⟩
      let w : gradClosure A (zeroSpace A) := ⟨zbRiesz A (cmTestOn f),zbRiesz_mem _⟩
      suffices h : v=w from congrArg Subtype.val h
      apply ext_inner_left ℝ
      intro u
      refine (denseRange_gradLin A).induction_on u ?_ (fun g=>?_)
      · exact isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)
      · rw [real_inner_comm,show ⟪gradLin A g,w⟫=⟪w,gradLin A g⟫ from real_inner_comm _ _]
        change ⟪ambientRiesz A ψ,gradFeat A g⟫=⟪zbRiesz A (cmTestOn f),gradFeat A g⟫
        rw [inner_ambientRiesz_gradFeat hU hAU hp _ g.2,inner_zbRiesz_gradFeat hA hp (cmTestOn f) g.2]
        rw [show (ψ:ℂ→ℝ)=cmTestOn f from coe_testIncl hAU (cmTestOn f)]
    rw [hR,zbRiesz_cmTestOn hG hA,real_inner_comm,inner_ambientRiesz_gradFeat hU hAU hp φ f.2]
  · have hff : f.1=0 := by
      have hv : gradLin A f=0 := Subtype.ext (eq_zero_of_mem_gradClosure_of_nopos (isDNSpace_zeroSpace A) hp (gradLin A f).2)
      have hEn : dirichletEnergyOn A f.1=0 := by rw [←norm_gradLin_sq,hv,norm_zero,zero_pow (by norm_num)]
      funext z
      by_cases hz : z∈(A:Set ℂ)
      · exact zeroSpace_eq_zero_of_energy_zero A.isOpen f.2.1 f.2.2.1 f.2.2.2 hEn z hz
      · exact image_eq_zero_of_notMem_tsupport (fun h=>hz (f.2.2.2 h))
    rw [eq_zero_of_mem_gradClosure_of_nopos (isDNSpace_zeroSpace A) hp (ambientRiesz_mem A ψ),inner_zero_left,hff]
    simp

end IGBlueprint.Lib.N22_1
