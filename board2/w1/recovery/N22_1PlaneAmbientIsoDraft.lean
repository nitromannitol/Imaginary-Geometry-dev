import IGBlueprint.Lib.N22_1PlaneAmbientEnergy

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal RealInnerProductSpace
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm LQGMetric.MarkovGauss InteractingSLE.GFF
namespace IGBlueprint.Lib.N22_1
open IGBlueprint SupercriticalConformalCovariance.Markov N30_2ZeroBoundaryIso N30_2MultiplierRiesz N30_2AmbientCov N30_2EnergyDistribution

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {U A : Opens ℂ} {h : Ω→DistOn U}

theorem plane_ambientVector_incl {A : Opens ℂ} (hA : ZBAdmissible A) (φ : TestOn A) :
    ambientVector A (testIncl A ⊤ φ)=testVector φ := by
  obtain ⟨Ω',_,P',h',hP',hh'⟩ := GFFExist.exists_wholePlaneGFF
  letI := hP'
  by_cases hpos : ∃ g∈zeroSpace A,0<dirichletEnergyOn A g
  · apply ext_inner_left ℝ
    intro v
    refine (denseRange_gradLin A).induction_on v ?_ (fun f=>?_)
    · exact isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)
    · rw [real_inner_comm,show ⟪gradLin A f,testVector φ⟫=⟪testVector φ,gradLin A f⟫ from real_inner_comm _ _]
      change ⟪ambientRiesz A (testIncl A ⊤ φ),gradFeat A f⟫=⟪zbRiesz A φ,gradFeat A f⟫
      rw [ambientRiesz_eq_plane_rieszFun,inner_rieszFun_indicator_gradFeat hh' hA hpos (testIncl A ⊤ φ) f.2,inner_zbRiesz_gradFeat hA hpos φ f.2,coe_testIncl le_top]
      exact integral_congr_ae (ae_of_all _ fun z=>mul_comm _ _)
  · apply Subtype.ext
    exact (eq_zero_of_mem_gradClosure_of_nopos (isDNSpace_zeroSpace A) hpos (ambientVector A (testIncl A ⊤ φ)).2).trans
      (eq_zero_of_mem_gradClosure_of_nopos (isDNSpace_zeroSpace A) hpos (testVector φ).2).symm

/-- The actual zero-extended Gaussian field has the same energy isometry
on every ambient test, even a test meeting the removed area. -/
theorem plane_zbIso_ambient {h : Ω→PlaneField} (hA : ZBAdmissible A) (hh : IsZBGFFExtOn A ⊤ h P) (φ : PlaneTest) :
    zbIso (hh.isZeroBoundaryGFF_restrictDist le_top) hA (ambientVector A φ)=
      (hh.gaussian.hasGaussianLaw_eval φ).memLp_two.toLp (fun ω=>h ω φ) := by
  let h' := hh.isZeroBoundaryGFF_restrictDist le_top
  let X := zbIso h' hA
  let v := ambientVector A φ
  let w := (hh.gaussian.hasGaussianLaw_eval φ).memLp_two.toLp (fun ω=>h ω φ)
  have hnorm : ‖w‖^2=‖v‖^2 := by
    rw [←real_inner_self_eq_norm_sq,←real_inner_self_eq_norm_sq]
    change ⟪w,w⟫=⟪ambientRiesz A φ,ambientRiesz A φ⟫
    rw [show ⟪w,w⟫=cov[fun ω=>h ω φ,fun ω=>h ω φ;P] from inner_toLp_eq_cov _ _ (hh.centered φ),hh.covariance_eq']
    exact plane_ambient_cov_eq_inner hA φ φ
  have hinner : ∀ u : gradClosure A (zeroSpace A),⟪w,X u⟫=⟪v,u⟫ := by
    intro u
    refine (denseRange_gradLin A).induction_on u ?_ (fun f=>?_)
    · exact isClosed_eq (continuous_const.inner X.continuous) (continuous_const.inner continuous_id)
    · obtain ⟨Ξ,_,Q,Z,hQ,hZ⟩ := GFFExist.exists_wholePlaneGFF
      letI := hQ
      change ⟪w,zbIso h' hA (gradLin A f)⟫=⟪v,gradLin A f⟫
      rw [zbIso_gradLin]
      let ψ := testIncl A ⊤ (cmTestOn f)
      have he : zbLin h' f=(hh.gaussian.hasGaussianLaw_eval ψ).memLp_two.toLp (fun ω=>h ω ψ) := by
        apply MemLp.toLp_congr (memLp_eval h' (cmTestOn f)) _
        exact ae_of_all P fun ω=>restrictDist_apply A (h ω) (cmTestOn f)
      rw [he,show ⟪w,(hh.gaussian.hasGaussianLaw_eval ψ).memLp_two.toLp (fun ω=>h ω ψ)⟫=
        cov[fun ω=>h ω φ,fun ω=>h ω ψ;P] from inner_toLp_eq_cov _ _ (hh.centered φ),hh.covariance_eq']
      change greenCov (points A) φ ψ=⟪v,gradLin A f⟫
      rw [plane_ambient_cov_eq_inner hA φ ψ]
      change ⟪v,ambientVector A ψ⟫=⟪v,gradLin A f⟫
      rw [plane_ambientVector_incl hA]
      congr 1
      exact Subtype.ext (zbRiesz_cmTestOn hZ hA f)
  have he : ‖w-X v‖^2=0 := by
    rw [norm_sub_sq_real,hinner v,real_inner_self_eq_norm_sq,X.norm_map,hnorm]
    ring
  exact (sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [sq_nonneg ‖w-X v‖]))).symm

end IGBlueprint.Lib.N22_1
