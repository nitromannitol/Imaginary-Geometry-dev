import IGBlueprint.Lib.N21_2PointCov
import IGBlueprint.Lib.N21_2PlaneResidual

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib N21_3 QuantumZipper QuantumZipper.K3 InteractingSLE InteractingSLE.LocalSets LQGMetric

/-- Restricting to a relatively clopen part is valid whenever the
measure on the domain is carried by that part. -/
theorem dualNormSq_eq_clopen_restrict {V C : Set ℂ} (hV : IsOpen V)
    (hC : IsOpen C) (hCV : C⊆V) (hVC : IsOpen (V\C))
    (μ : Measure ℂ) [IsFiniteMeasure μ] (hμ : μ (V\C)=0) :
    dualNormSq V (zeroSpace V) μ=dualNormSq C (zeroSpace C) μ := by
  rw [dualNormSq_zeroSpace_restrict hV]
  have hR : μ.restrict V Cᶜ=0 := by
    rw [Measure.restrict_apply hC.measurableSet.compl,inter_comm]
    exact hμ
  rw [dualNormSq_eq_of_isClopen hC hCV hVC hR,dualNormSq_zeroSpace_restrict hC,
    Measure.restrict_restrict hC.measurableSet,inter_eq_left.mpr hCV,← dualNormSq_zeroSpace_restrict hC]

theorem dualCov_eq_clopen_restrict {V C : Set ℂ} (hV : IsOpen V)
    (hC : IsOpen C) (hCV : C⊆V) (hVC : IsOpen (V\C))
    (μ ν : Measure ℂ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : μ (V\C)=0) (hν : ν (V\C)=0) :
    dualCov V (zeroSpace V) μ ν=dualCov C (zeroSpace C) μ ν := by
  have hsum : (μ+ν) (V\C)=0 := by rw [Measure.add_apply,hμ,hν,add_zero]
  unfold dualCov
  rw [dualNormSq_eq_clopen_restrict hV hC hCV hVC μ hμ,
    dualNormSq_eq_clopen_restrict hV hC hCV hVC ν hν,
    dualNormSq_eq_clopen_restrict hV hC hCV hVC (μ+ν) hsum]

theorem greenCov_clopen_inter {V U : Set ℂ} (hV : IsOpen V) (hU : IsOpen U)
    (hVC : IsOpen (V\U)) (φ ψ : PlaneTest)
    (hφ : tsupport φ⊆U) (hψ : tsupport ψ⊆U) :
    greenCov V φ ψ=greenCov (V∩U) φ ψ := by
  have hC := hV.inter hU
  have hCV : V∩U⊆V := inter_subset_left
  have hdiff : V\(V∩U)=V\U := by ext z; simp only [Set.mem_sdiff,mem_inter_iff]; tauto
  have hVC' : IsOpen (V\(V∩U)) := hdiff.symm ▸ hVC
  have hfin (ρ : PlaneTest) : IsFiniteMeasure (testMeasPos ρ) ∧ IsFiniteMeasure (testMeasNeg ρ) :=
    ⟨(isGoodMeas_withDensity ρ.continuous ρ.hasCompactSupport).1,
      (isGoodMeas_withDensity ρ.continuous.neg ρ.hasCompactSupport.neg).1⟩
  have := (hfin φ).1
  have := (hfin φ).2
  have := (hfin ψ).1
  have := (hfin ψ).2
  have hz (ρ : PlaneTest) (hρ : tsupport ρ⊆U) :
      testMeasPos ρ (V\(V∩U))=0 ∧ testMeasNeg ρ (V\(V∩U))=0 := by
    have h0 (z : ℂ) (hz : z∉U) : ρ z=0 := image_eq_zero_of_notMem_tsupport (fun h=>hz (hρ h))
    have hp := withDensity_ofReal_compl_eq_zero hU h0
    have hn := withDensity_ofReal_compl_eq_zero hU (g:=fun z=>-ρ z) (fun z hz=>by simp [h0 z hz])
    rw [hdiff]
    exact ⟨measure_mono_null (fun _ hz=>hz.2) hp,measure_mono_null (fun _ hz=>hz.2) hn⟩
  unfold greenCov zeroGFFTestCov
  rw [dualCov_eq_clopen_restrict hV hC hCV hVC' _ _ (hz φ hφ).1 (hz ψ hψ).1,
    dualCov_eq_clopen_restrict hV hC hCV hVC' _ _ (hz φ hφ).1 (hz ψ hψ).2,
    dualCov_eq_clopen_restrict hV hC hCV hVC' _ _ (hz φ hφ).2 (hz ψ hψ).1,
    dualCov_eq_clopen_restrict hV hC hCV hVC' _ _ (hz φ hφ).2 (hz ψ hψ).2]

end IGBlueprint.Lib.N21_2
