import IGBlueprint.Lib.N21_2EntranceTestCutoff
import QuantumZipper.Proofs.Thm11.AddendumAssemblyLin

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal Real Classical RealInnerProductSpace
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib N21_3 QuantumZipper QuantumZipper.K3 QuantumZipper.Thm11Asm LQGMetric

theorem plane_positive_admissible_of_finite {U : Set ℂ} (hU : IsOpen U) (φ : PlaneTest)
    (hfin : dualNormSq U (zeroSpace U) (testMeasPos φ)<⊤) :
    IsAdmissibleDual U (zeroSpace U) ((testMeasPos φ).restrict U) := by
  haveI : IsFiniteMeasure (testMeasPos φ) := (isGoodMeas_withDensity φ.continuous φ.hasCompactSupport).1
  refine ⟨inferInstance,⟨tsupport φ∩closure U,φ.hasCompactSupport.isCompact.inter_right isClosed_closure,inter_subset_right,?_⟩,?_⟩
  · rw [Measure.restrict_apply' hU.measurableSet]
    refine measure_mono_null (t:=(tsupport φ)ᶜ) (fun z hz hzK=>hz.1 ⟨hzK,subset_closure hz.2⟩) ?_
    rw [testMeasPos,withDensity_apply _ (isClosed_tsupport φ).measurableSet.compl]
    rw [lintegral_congr_ae (ae_restrict_of_forall_mem (isClosed_tsupport φ).measurableSet.compl (fun z hz=>by rw [image_eq_zero_of_notMem_tsupport hz,ENNReal.ofReal_zero])),lintegral_zero]
  · rwa [← dualNormSq_zeroSpace_restrict hU]

theorem plane_positive_admissible {e : PlaneRay} (he : e.generated) (t : ℝ) (φ : PlaneTest) :
    IsAdmissibleDual (e.outside t) (zeroSpace (e.outside t)) ((testMeasPos φ).restrict (e.outside t)) := by
  have hU : IsOpen (e.outside t) := (isClosed_trace e t (he t).1 (he t).2.2.1).isOpen_compl
  obtain ⟨R,hR,hN⟩ := near_zero_dualNorm_bound he t
  let r := R/3
  have hr : 0<r := by positivity
  obtain ⟨B,hB⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.continuous
  have hB' : ∀ z,|φ z|≤B := fun z=>by simpa [Real.norm_eq_abs] using hB z
  have hS : tsupport (φ-planeCutTest φ r hr : PlaneTest)⊆ball 0 (2*r) :=
    (planeNearTest_support φ r hr).trans (closedBall_subset_ball (by linarith))
  have hA := plane_positive_admissible_of_finite hU _ (away_zero_dualNorm_finite he t _ (planeCutTest_away φ r hr))
  have hC := plane_positive_admissible_of_finite hU _ ((hN (2*r) (by positivity) (by dsimp [r];linarith) _ hS B ((abs_nonneg _).trans (hB' 0)) (planeNearTest_bound φ r hr hB')).trans_lt ENNReal.ofReal_lt_top)
  rw [planeTest_positive_split φ r hr,Measure.restrict_add]
  exact IsAdmissibleDual.add (isDNSpace_zeroSpace _) hA hC

theorem plane_negative_admissible {e : PlaneRay} (he : e.generated) (t : ℝ) (φ : PlaneTest) :
    IsAdmissibleDual (e.outside t) (zeroSpace (e.outside t)) ((testMeasNeg φ).restrict (e.outside t)) := by
  exact plane_positive_admissible he t (-φ)

theorem plane_greenCov_inner {e : PlaneRay} (he : e.generated) (t : ℝ) (φ ψ : PlaneTest) :
    greenCov (e.outside t) φ ψ=⟪covVec (e.outside t) φ,covVec (e.outside t) ψ⟫ := by
  have hU : IsOpen (e.outside t) := (isClosed_trace e t (he t).1 (he t).2.2.1).isOpen_compl
  have hp (ρ : PlaneTest) := plane_positive_admissible he t ρ
  have hn (ρ : PlaneTest) := plane_negative_admissible he t ρ
  have hfin (ρ : PlaneTest) : IsFiniteMeasure (testMeasPos ρ) ∧ IsFiniteMeasure (testMeasNeg ρ) :=
    ⟨(isGoodMeas_withDensity ρ.continuous ρ.hasCompactSupport).1,
      (isGoodMeas_withDensity ρ.continuous.neg ρ.hasCompactSupport.neg).1⟩
  have := (hfin φ).1
  have := (hfin φ).2
  have := (hfin ψ).1
  have := (hfin ψ).2
  unfold greenCov zeroGFFTestCov covVec
  rw [dualCov_zeroSpace_restrict hU,dualCov_zeroSpace_restrict hU (μ:=testMeasPos φ) (ν:=testMeasNeg ψ),
    dualCov_zeroSpace_restrict hU (μ:=testMeasNeg φ) (ν:=testMeasPos ψ),dualCov_zeroSpace_restrict hU (μ:=testMeasNeg φ) (ν:=testMeasNeg ψ),
    dualCov_eq_inner_rieszVec (isDNSpace_zeroSpace _) (hp φ) (hp ψ),
    dualCov_eq_inner_rieszVec (isDNSpace_zeroSpace _) (hp φ) (hn ψ),
    dualCov_eq_inner_rieszVec (isDNSpace_zeroSpace _) (hn φ) (hp ψ),
    dualCov_eq_inner_rieszVec (isDNSpace_zeroSpace _) (hn φ) (hn ψ)]
  simp only [inner_sub_left,inner_sub_right]
  ring

theorem plane_covVec_linear {e : PlaneRay} (he : e.generated) (t : ℝ)
    (φ ψ χ : PlaneTest) (a : ℝ) (h : ∀ z,χ z=a*φ z+ψ z) :
    covVec (e.outside t) χ=a • covVec (e.outside t) φ+covVec (e.outside t) ψ := by
  let U := e.outside t
  have hU : IsOpen U := (isClosed_trace e t (he t).1 (he t).2.2.1).isOpen_compl
  have hmem : a • covVec U φ + covVec U ψ - covVec U χ ∈ gradClosure U (zeroSpace U) :=
    sub_mem (add_mem (Submodule.smul_mem _ _ (covVec_mem _ _)) (covVec_mem _ _)) (covVec_mem _ _)
  refine (sub_eq_zero.1 ?_).symm
  by_cases hpos : ∃ g ∈ zeroSpace U, 0 < dirichletEnergyOn U g
  · refine eq_zero_of_inner_gradFeat hmem fun f hf => ?_
    have hpair (ρ : PlaneTest) : ⟪covVec U ρ,gradFeat U f⟫=∫ z in U,ρ z*f z := by
      rw [covVec,inner_sub_left,
        pair_rieszVec (isDNSpace_zeroSpace U) (plane_positive_admissible he t ρ) hpos f hf,
        pair_rieszVec (isDNSpace_zeroSpace U) (plane_negative_admissible he t ρ) hpos f hf]
      exact integral_testMeas_restrict ρ.continuous hf.1.continuous hf.2.1 hU.measurableSet
    have hi (ρ : PlaneTest) : Integrable (fun z => ρ z * f z) (volume.restrict U) :=
      ((ρ.continuous.mul hf.1.continuous).integrable_of_hasCompactSupport (hf.2.1.mul_left)).integrableOn
    rw [inner_sub_left,inner_add_left,real_inner_smul_left,hpair φ,hpair ψ,hpair χ,
      show (∫ z in U,χ z*f z)=(∫ z in U,a*(φ z*f z)+ψ z*f z) from
        integral_congr_ae (ae_of_all _ fun z=>by simp only;rw [h z];ring),
      integral_add ((hi φ).const_mul a) (hi ψ),integral_const_mul]
    ring
  · exact eq_zero_of_mem_gradClosure_of_nopos (isDNSpace_zeroSpace U) hpos hmem

end IGBlueprint.Lib.N21_2
