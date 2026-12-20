import IGBlueprint.Lib.N30_2EnergyTesting
import LQGMetric.Field.ZeroBoundaryVar

/-! The covariance of ambient tests against zero-boundary noise on an
arbitrary open subdomain of a Greenian domain. The test need not be
supported in the surviving subdomain. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace
open QuantumZipper QuantumZipper.K3 LQGMetric

namespace IGBlueprint.Lib.N30_2AmbientCov

/-- Restricting an ambient admissible dual measure gives an admissible
dual measure on any open subdomain, including a disconnected one. -/
theorem admissible_restrict {U A : TopologicalSpace.Opens ℂ} (hAU : (A : Set ℂ) ⊆ U)
    {μ : Measure ℂ} (hμ : IsAdmissibleDual U (zeroSpace U) μ) :
    IsAdmissibleDual A (zeroSpace A) (μ.restrict A) := by
  obtain ⟨hfin,⟨K,hK,_,hKc⟩,hdual⟩ := hμ
  haveI := hfin
  refine ⟨inferInstance,⟨K ∩ closure (A : Set ℂ),hK.inter_right isClosed_closure,inter_subset_right,?_⟩,?_⟩
  · rw [Measure.restrict_apply' A.isOpen.measurableSet]
    exact measure_mono_null (fun z hz hzK => hz.1 ⟨hzK,subset_closure hz.2⟩) hKc
  · rw [← dualNormSq_zeroSpace_restrict A.isOpen]
    exact (dualNormSq_zeroSpace_mono A.isOpen hAU).trans_lt hdual

/-- The Riesz vector of an ambient test in subdomain energy. -/
def ambientRiesz {U : TopologicalSpace.Opens ℂ} (A : TopologicalSpace.Opens ℂ) (φ : TestOn U) : GradSpace A :=
  rieszVec A (zeroSpace A) ((testMeasPos φ).restrict A) - rieszVec A (zeroSpace A) ((testMeasNeg φ).restrict A)

/-- The subdomain test Riesz vector belongs to completed Dirichlet energy. -/
theorem ambientRiesz_mem {U : TopologicalSpace.Opens ℂ} (A : TopologicalSpace.Opens ℂ) (φ : TestOn U) :
    ambientRiesz A φ ∈ gradClosure A (zeroSpace A) := sub_mem rieszVec_mem rieszVec_mem

/-- For individually admissible tests, the subdomain covariance is the Gram
form of the actual subdomain Riesz vectors. -/
theorem ambient_cov_eq_inner_of_adm {U A : TopologicalSpace.Opens ℂ}
    (hAU : (A : Set ℂ) ⊆ U) (φ ψ : TestOn U)
    (hφ : IsAdmissibleDual U (zeroSpace U) (testMeasPos φ) ∧
      IsAdmissibleDual U (zeroSpace U) (testMeasNeg φ))
    (hψ : IsAdmissibleDual U (zeroSpace U) (testMeasPos ψ) ∧
      IsAdmissibleDual U (zeroSpace U) (testMeasNeg ψ)) :
    zeroGFFTestCov A φ ψ = ⟪ambientRiesz A φ,ambientRiesz A ψ⟫ := by
  haveI := hφ.1.1
  haveI := hφ.2.1
  haveI := hψ.1.1
  haveI := hψ.2.1
  have hV := isDNSpace_zeroSpace (A : Set ℂ)
  have hp := admissible_restrict hAU hφ.1
  have hn := admissible_restrict hAU hφ.2
  have hpp := admissible_restrict hAU hψ.1
  have hpn := admissible_restrict hAU hψ.2
  unfold zeroGFFTestCov ambientRiesz
  rw [dualCov_zeroSpace_restrict A.isOpen (μ := testMeasPos φ) (ν := testMeasPos ψ),
    dualCov_zeroSpace_restrict A.isOpen (μ := testMeasPos φ) (ν := testMeasNeg ψ),
    dualCov_zeroSpace_restrict A.isOpen (μ := testMeasNeg φ) (ν := testMeasPos ψ),
    dualCov_zeroSpace_restrict A.isOpen (μ := testMeasNeg φ) (ν := testMeasNeg ψ),
    dualCov_eq_inner_rieszVec hV hp hpp,dualCov_eq_inner_rieszVec hV hp hpn,
    dualCov_eq_inner_rieszVec hV hn hpp,dualCov_eq_inner_rieszVec hV hn hpn]
  simp only [inner_sub_left,inner_sub_right]
  ring

/-- Full ambient covariance is the Gram form of the actual subdomain
energy Riesz vectors, by restricting the two measures of each test. -/
theorem ambient_cov_eq_inner {U A : TopologicalSpace.Opens ℂ} (hU : ZBAdmissible U)
    (hAU : (A : Set ℂ) ⊆ U) (φ ψ : TestOn U) :
    zeroGFFTestCov A φ ψ = ⟪ambientRiesz A φ,ambientRiesz A ψ⟫ :=
  ambient_cov_eq_inner_of_adm hAU φ ψ (hU φ) (hU ψ)

/-- Exact Dirichlet pairing for an individually admissible ambient test. -/
theorem inner_ambientRiesz_gradFeat_of_adm {U A : TopologicalSpace.Opens ℂ}
    (hAU : (A : Set ℂ) ⊆ U) (hpos : ∃ g ∈ zeroSpace A, 0 < dirichletEnergyOn A g)
    (φ : TestOn U)
    (hφ : IsAdmissibleDual U (zeroSpace U) (testMeasPos φ) ∧
      IsAdmissibleDual U (zeroSpace U) (testMeasNeg φ)) {f : ℂ → ℝ} (hf : f ∈ zeroSpace A) :
    ⟪ambientRiesz A φ,gradFeat A f⟫ = ∫ z, f z*φ z := by
  have hV := isDNSpace_zeroSpace (A : Set ℂ)
  have hp := admissible_restrict hAU hφ.1
  have hn := admissible_restrict hAU hφ.2
  rw [ambientRiesz,inner_sub_left,pair_rieszVec hV hp hpos f hf,pair_rieszVec hV hn hpos f hf]
  have hvan : ∀ z ∉ (A : Set ℂ), f z = 0 := fun z hz => image_eq_zero_of_notMem_tsupport (fun hs => hz (hf.2.2 hs))
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hvan,setIntegral_eq_integral_of_forall_compl_eq_zero hvan]
  exact integral_mul_test_eq φ ⟨hf.1,hf.2.1,hf.2.2.trans hAU⟩

/-- Exact Dirichlet test pairing even when the ambient test crosses
holes or the observed trace. -/
theorem inner_ambientRiesz_gradFeat {U A : TopologicalSpace.Opens ℂ} (hU : ZBAdmissible U)
    (hAU : (A : Set ℂ) ⊆ U) (hpos : ∃ g ∈ zeroSpace A, 0 < dirichletEnergyOn A g)
    (φ : TestOn U) {f : ℂ → ℝ} (hf : f ∈ zeroSpace A) :
    ⟪ambientRiesz A φ,gradFeat A f⟫ = ∫ z, f z*φ z :=
  inner_ambientRiesz_gradFeat_of_adm hAU hpos φ (hU φ) hf

set_option maxHeartbeats 1000000 in
/-- Covariance scales quadratically for an individually admissible test
and its admissible scalar multiple. -/
theorem ambient_cov_smul_self_of_adm {U A : TopologicalSpace.Opens ℂ}
    (hAU : (A : Set ℂ) ⊆ U) (t : ℝ) (φ : TestOn U)
    (hφ : IsAdmissibleDual U (zeroSpace U) (testMeasPos φ) ∧
      IsAdmissibleDual U (zeroSpace U) (testMeasNeg φ))
    (htφ : IsAdmissibleDual U (zeroSpace U) (testMeasPos (t • φ)) ∧
      IsAdmissibleDual U (zeroSpace U) (testMeasNeg (t • φ))) :
    zeroGFFTestCov A (t • φ) (t • φ) = t^2 * zeroGFFTestCov A φ φ := by
  have he : ambientRiesz A (t • φ) = t • ambientRiesz A φ := by
    by_cases hp : ∃ g ∈ zeroSpace A, 0 < dirichletEnergyOn A g
    · refine LQGMetric.eq_of_mem_gradClosure (ambientRiesz_mem A _) (Submodule.smul_mem _ _ (ambientRiesz_mem A φ)) (fun f hf => ?_)
      have h1 := inner_ambientRiesz_gradFeat_of_adm (U := U) (A := A) hAU hp (t • φ) htφ hf
      have h2 := inner_ambientRiesz_gradFeat_of_adm (U := U) (A := A) hAU hp φ hφ hf
      rw [h1,real_inner_smul_left,h2,← integral_const_mul]
      congr 1
      funext z
      change f z*(t*φ z) = t*(f z*φ z)
      ring
    · rw [eq_zero_of_mem_gradClosure_of_nopos (isDNSpace_zeroSpace (A : Set ℂ)) hp (ambientRiesz_mem A (t • φ)),
        eq_zero_of_mem_gradClosure_of_nopos (isDNSpace_zeroSpace (A : Set ℂ)) hp (ambientRiesz_mem A φ),smul_zero]
  change zeroGFFTestCov (A : Set ℂ) ((t • φ : TestOn U) : ℂ → ℝ) ((t • φ : TestOn U) : ℂ → ℝ) =
    t^2 * zeroGFFTestCov (A : Set ℂ) φ φ
  have h1 := ambient_cov_eq_inner_of_adm (U := U) (A := A) hAU (t • φ) (t • φ) htφ htφ
  have h2 := ambient_cov_eq_inner_of_adm (U := U) (A := A) hAU φ φ hφ hφ
  rw [h1,h2,he,real_inner_smul_left,real_inner_smul_right]
  ring

/-- Covariance scales quadratically for genuine ambient tests on any
open surviving subdomain. -/
theorem ambient_cov_smul_self {U A : TopologicalSpace.Opens ℂ} (hU : ZBAdmissible U)
    (hAU : (A : Set ℂ) ⊆ U) (t : ℝ) (φ : TestOn U) :
    zeroGFFTestCov A (t • φ) (t • φ) = t^2 * zeroGFFTestCov A φ φ :=
  ambient_cov_smul_self_of_adm hAU t φ (hU φ) (hU (t • φ))

/-- The surviving subdomain covariance of every ambient test is
nonnegative and bounded by its original Greenian covariance. -/
theorem ambient_cov_bounds {U A : TopologicalSpace.Opens ℂ} (hU : ZBAdmissible U)
    (hAU : (A : Set ℂ) ⊆ U) (φ : TestOn U) :
    0 ≤ zeroGFFTestCov A φ φ ∧ zeroGFFTestCov A φ φ ≤ zeroGFFTestCov U φ φ := by
  rw [ambient_cov_eq_inner hU hAU,zeroGFFTestCov_eq_inner hU,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
  refine ⟨sq_nonneg _,?_⟩
  by_cases hp : ∃ g ∈ zeroSpace A, 0 < dirichletEnergyOn A g
  · have hpU : ∃ g ∈ zeroSpace U, 0 < dirichletEnergyOn U g := by
      obtain ⟨g,hg,hgE⟩ := hp
      have hgU : g ∈ zeroSpace U := ⟨hg.1,hg.2.1,hg.2.2.trans hAU⟩
      refine ⟨g,hgU,?_⟩
      rwa [energy_eq_of_tsupport_subset hgU.2.2,← energy_eq_of_tsupport_subset hg.2.2]
    have hbound (f : ℂ → ℝ) (hf : f ∈ zeroSpace A) :
        ⟪ambientRiesz A φ,gradFeat A f⟫ ≤ ‖zbRiesz U φ‖*‖gradFeat A f‖ := by
      have hfU : f ∈ zeroSpace U := ⟨hf.1,hf.2.1,hf.2.2.trans hAU⟩
      have hnorm : ‖gradFeat A f‖ = ‖gradFeat U f‖ := by
        apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1
        rw [norm_gradFeat_sq ((isDNSpace_zeroSpace A).smooth _ hf) ((isDNSpace_zeroSpace A).energy _ hf),
          norm_gradFeat_sq ((isDNSpace_zeroSpace U).smooth _ hfU) ((isDNSpace_zeroSpace U).energy _ hfU),
          energy_eq_of_tsupport_subset hf.2.2,energy_eq_of_tsupport_subset hfU.2.2]
      rw [inner_ambientRiesz_gradFeat hU hAU hp φ hf,← inner_zbRiesz_gradFeat hU hpU φ hfU,hnorm]
      exact real_inner_le_norm _ _
    have hb : ⟪ambientRiesz A φ,ambientRiesz A φ⟫ ≤ ‖zbRiesz U φ‖*‖ambientRiesz A φ‖ := by
      have hv : ambientRiesz A φ ∈ closure (Submodule.span ℝ (gradFeat A '' zeroSpace A) : Set (GradSpace A)) := by
        rw [← Submodule.topologicalClosure_coe]
        exact ambientRiesz_mem A φ
      refine closure_minimal ?_ (isClosed_le (continuous_const.inner continuous_id) (continuous_const.mul continuous_norm)) hv
      intro w hw
      obtain ⟨f,hf,rfl⟩ := mem_image_of_mem_span (isDNSpace_zeroSpace (A : Set ℂ)) hw
      exact hbound f hf
    rw [real_inner_self_eq_norm_sq] at hb
    have hn : ‖ambientRiesz A φ‖ ≤ ‖zbRiesz U φ‖ := by
      rcases (norm_nonneg (ambientRiesz A φ)).lt_or_eq with hn | hn
      · exact le_of_not_gt (fun h => by nlinarith [mul_pos (sub_pos.2 h) hn])
      · rw [← hn]; exact norm_nonneg _
    exact pow_le_pow_left₀ (norm_nonneg _) hn 2
  · rw [eq_zero_of_mem_gradClosure_of_nopos (isDNSpace_zeroSpace (A : Set ℂ)) hp (ambientRiesz_mem A φ),norm_zero,zero_pow two_ne_zero]
    exact sq_nonneg _

end IGBlueprint.Lib.N30_2AmbientCov
