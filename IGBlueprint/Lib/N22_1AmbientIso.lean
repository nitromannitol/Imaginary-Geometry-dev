import IGBlueprint.Lib.N22_1GaussianEnergy
import IGBlueprint.Lib.N22_1AmbientGaussian

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal RealInnerProductSpace
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm LQGMetric.MarkovGauss InteractingSLE.GFF
namespace IGBlueprint.Lib.N22_1
open N30_2ZeroBoundaryIso N30_2MultiplierRiesz N30_2AmbientCov N30_2EnergyDistribution

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {U A : Opens ℂ} {h : Ω→DistOn U}

def ambientVector (A : Opens ℂ) (φ : TestOn U) : gradClosure A (zeroSpace A) :=
  ⟨ambientRiesz A φ,ambientRiesz_mem A φ⟩

theorem ambientVector_incl {U A : Opens ℂ} (hU : ZBAdmissible U) (hAU : A≤U) (φ : TestOn A) :
    ambientVector A (testIncl A U φ)=testVector φ := by
  have hA := zbAdmissible_mono hAU hU
  by_cases hpos : ∃ g∈zeroSpace A,0<dirichletEnergyOn A g
  · apply ext_inner_left ℝ
    intro v
    refine (denseRange_gradLin A).induction_on v ?_ (fun f=>?_)
    · exact isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)
    · rw [real_inner_comm,show ⟪gradLin A f,testVector φ⟫=⟪testVector φ,gradLin A f⟫ from real_inner_comm _ _]
      change ⟪ambientRiesz A (testIncl A U φ),gradFeat A f⟫=⟪zbRiesz A φ,gradFeat A f⟫
      rw [inner_ambientRiesz_gradFeat hU hAU hpos _ f.2,inner_zbRiesz_gradFeat hA hpos φ f.2,coe_testIncl hAU]
  · apply Subtype.ext
    exact (eq_zero_of_mem_gradClosure_of_nopos (isDNSpace_zeroSpace A) hpos (ambientVector A (testIncl A U φ)).2).trans
      (eq_zero_of_mem_gradClosure_of_nopos (isDNSpace_zeroSpace A) hpos (testVector φ).2).symm

/-- The actual zero-extended Gaussian field has the same energy isometry
on every ambient test, even a test meeting the removed area. -/
theorem zbIso_ambient (hU : ZBAdmissible U) (hAU : A≤U) (hh : IsZBGFFExtOn A U h P) (φ : TestOn U) :
    zbIso (hh.isZeroBoundaryGFF_restrictDist hAU) (zbAdmissible_mono hAU hU) (ambientVector A φ)=
      (hh.gaussian.hasGaussianLaw_eval φ).memLp_two.toLp (fun ω=>h ω φ) := by
  let h' := hh.isZeroBoundaryGFF_restrictDist hAU
  let X := zbIso h' (zbAdmissible_mono hAU hU)
  let v := ambientVector A φ
  let w := (hh.gaussian.hasGaussianLaw_eval φ).memLp_two.toLp (fun ω=>h ω φ)
  have hnorm : ‖w‖^2=‖v‖^2 := by
    rw [←real_inner_self_eq_norm_sq,←real_inner_self_eq_norm_sq]
    change ⟪w,w⟫=⟪ambientRiesz A φ,ambientRiesz A φ⟫
    rw [show ⟪w,w⟫=cov[fun ω=>h ω φ,fun ω=>h ω φ;P] from inner_toLp_eq_cov _ _ (hh.centered φ),hh.covariance_eq',ambient_cov_eq_inner hU hAU]
  have hinner : ∀ u : gradClosure A (zeroSpace A),⟪w,X u⟫=⟪v,u⟫ := by
    intro u
    refine (denseRange_gradLin A).induction_on u ?_ (fun f=>?_)
    · exact isClosed_eq (continuous_const.inner X.continuous) (continuous_const.inner continuous_id)
    · obtain ⟨Ξ,_,Q,Z,hQ,hZ⟩ := GFFExist.exists_wholePlaneGFF
      letI := hQ
      change ⟪w,zbIso h' (zbAdmissible_mono hAU hU) (gradLin A f)⟫=⟪v,gradLin A f⟫
      rw [zbIso_gradLin]
      let ψ := testIncl A U (cmTestOn f)
      have he : zbLin h' f=(hh.gaussian.hasGaussianLaw_eval ψ).memLp_two.toLp (fun ω=>h ω ψ) := by
        apply MemLp.toLp_congr (memLp_eval h' (cmTestOn f)) _
        exact ae_of_all P fun ω=>restrictDist_apply A (h ω) (cmTestOn f)
      rw [he,show ⟪w,(hh.gaussian.hasGaussianLaw_eval ψ).memLp_two.toLp (fun ω=>h ω ψ)⟫=
        cov[fun ω=>h ω φ,fun ω=>h ω ψ;P] from inner_toLp_eq_cov _ _ (hh.centered φ),hh.covariance_eq',ambient_cov_eq_inner hU hAU]
      change ⟪v,ambientVector A ψ⟫=⟪v,gradLin A f⟫
      rw [ambientVector_incl hU hAU]
      congr 1
      exact Subtype.ext (zbRiesz_cmTestOn hZ (zbAdmissible_mono hAU hU) f)
  have he : ‖w-X v‖^2=0 := by
    rw [norm_sub_sq_real,hinner v,real_inner_self_eq_norm_sq,X.norm_map,hnorm]
    ring
  exact (sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [sq_nonneg ‖w-X v‖]))).symm

end IGBlueprint.Lib.N22_1
