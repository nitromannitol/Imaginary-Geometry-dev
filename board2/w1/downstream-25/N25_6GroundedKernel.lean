import IGBlueprint.Lib.N22_1AmbientLaplacian
import IGBlueprint.Lib.N22_1FieldChar
import IGBlueprint.Lib.N21_2ConditionalGaussianAll
import IGBlueprint.Lib.N21_2ConditionalGaussian
import IGBlueprint.Lib.N22_1GreenPush

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal RealInnerProductSpace
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N22_1 N21_2 LQGMetric N30_2AmbientCov

/-- The covariance of a proper surviving domain is continuous on all
ambient tests, dominated by its fixed Greenian ambient covariance. -/
theorem proper_cov_tendsto {U A : Window} (hU : ZBAdmissible U) (hAU : A≤U)
    (hbase : ∀ {ψ : ℕ→Test U},Tendsto ψ atTop (𝓝 0)→
      Tendsto (fun n=>greenCov (points U) (ψ n) (ψ n)) atTop (𝓝 0))
    {φ : Test U} {ψ : ℕ→Test U} (hψ : Tendsto ψ atTop (𝓝 φ)) :
    Tendsto (fun n=>greenCov (points A) (ψ n) (ψ n)) atTop
      (𝓝 (greenCov (points A) φ φ)) := by
  have hd:=hbase (show Tendsto (fun n=>ψ n-φ) atTop (𝓝 0) from by simpa using hψ.sub_const φ)
  have hnorm : Tendsto (fun n=>‖ambientRiesz A (ψ n-φ)‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _=>norm_nonneg _) (fun n=>?_) (by simpa using hd.sqrt)
    rw [←Real.sqrt_sq (norm_nonneg _)]
    apply Real.sqrt_le_sqrt
    rw [←real_inner_self_eq_norm_sq,←ambient_cov_eq_inner hU hAU]
    exact (ambient_cov_bounds hU hAU (ψ n-φ)).2
  have hR : Tendsto (fun n=>ambientRiesz A (ψ n)) atTop (𝓝 (ambientRiesz A φ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa only [ambientRiesz_sub hU hAU] using hnorm
  simpa only [ambient_cov_eq_inner hU hAU] using hR.inner hR

/-- The conditional distribution of the actual proper field has the
grounded Gaussian character simultaneously for every test on one
full event. Countable ambient tests and the true covariance continuity
are what permit subsequent deterministic fiber-dependent collars. -/
theorem grounded_kernel_chars {U : Window} (hU : ZBAdmissible U)
    {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} [IsProbabilityMeasure P] {R : Ω→X} {F M : Ω→Fld U}
    {K : Kernel X (Fld U)} [IsMarkovKernel K] (hGiven : Given P R F K) {A : Ω→Window}
    (hAU : ∀ᵐ ω∂P,A ω≤U)
    (hG : GreenGiven P (readSigma P R) F M (fun ω=>points (A ω)))
    (hbase : ∀ {ψ : ℕ→Test U},Tendsto ψ atTop (𝓝 0)→
      Tendsto (fun n=>greenCov (points U) (ψ n) (ψ n)) atTop (𝓝 0)) :
    ∀ᵐ ω∂P,∀ φ : Test U,
      (∫ f,cis (f φ)∂K (R ω))=
        charGaussian (M ω φ) (greenCov (points (A ω)) φ φ) := by
  have hComb (c : CoordJ) : ∀ᵐ ω∂P,
      (∫ f,cis (f (comb U c))∂K (R ω))=
        charGaussian (M ω (comb U c)) (greenCov (points (A ω)) (comb U c) (comb U c)) := by
    let u (f:Fld U):=cis (f (comb U c))
    have hu : Measurable u:=(show Measurable cis from by unfold cis;fun_prop).comp (measurable_distOn_apply _)
    exact (condExp_readSigma_given_ae hGiven hu (fun _=>(norm_cis _).le)).symm.trans (hG.2.2 _)
  filter_upwards [ae_all_iff.2 hComb,hAU] with ω hω hsub
  intro φ
  obtain ⟨c,hc⟩:=N22_1.exists_comb_tendsto φ
  let ν:=K (R ω)
  have hleft : Tendsto (fun n=>∫ f,cis (f (comb U (c n)))∂ν) atTop
      (𝓝 (∫ f,cis (f φ)∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun _=>1) (fun n=>?_) (integrable_const _)
      (fun n=>ae_of_all _ fun _=>(norm_cis _).le) (ae_of_all _ fun f=>?_)
    · exact ((show Measurable cis from by unfold cis;fun_prop).comp
        (measurable_distOn_apply _)).aestronglyMeasurable
    · exact (continuous_cis.tendsto _).comp ((f.continuous.tendsto φ).comp hc)
  have hright : Tendsto (fun n=>charGaussian (M ω (comb U (c n)))
      (greenCov (points (A ω)) (comb U (c n)) (comb U (c n)))) atTop
      (𝓝 (charGaussian (M ω φ) (greenCov (points (A ω)) φ φ))) := by
    have hcont : Continuous (fun a:ℝ×ℝ=>charGaussian a.1 a.2):=by unfold charGaussian;fun_prop
    exact hcont.continuousAt.tendsto.comp
      (((M ω).continuous.tendsto φ |>.comp hc).prodMk_nhds (proper_cov_tendsto hU hsub hbase hc))
  exact tendsto_nhds_unique hleft (hright.congr fun n=>(hω (c n)).symm)

end IGBlueprint.Lib.N25_6
