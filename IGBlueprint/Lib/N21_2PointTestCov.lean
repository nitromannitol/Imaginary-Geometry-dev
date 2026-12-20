import IGBlueprint.Lib.N21_2PointCov
import IGBlueprint.Lib.N21_3Ext

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib N21_3 QuantumZipper QuantumZipper.K3 InteractingSLE InteractingSLE.LocalSets LQGMetric

theorem testMeas_away_point {U : Window} (φ : Test U) {a : ℂ}
    (ha : a∉tsupport φ) :
    ∃ R : ℝ,0<R ∧ (∀ᵐ z∂testMeasPos φ,R≤‖z-a‖) ∧
      (∀ᵐ z∂testMeasNeg φ,R≤‖z-a‖) := by
  obtain ⟨R,hR,hB⟩ := Metric.isOpen_iff.1 (isClosed_tsupport φ).isOpen_compl a ha
  refine ⟨R,hR,?_,?_⟩
  · rw [testMeasPos,ae_withDensity_iff φ.continuous.measurable.ennreal_ofReal]
    refine ae_of_all _ fun z hz=>le_of_not_gt fun h=>hz ?_
    have hz' : z∉tsupport φ := hB (by rw [mem_ball,dist_eq_norm];exact h)
    simp [image_eq_zero_of_notMem_tsupport hz']
  · rw [testMeasNeg,ae_withDensity_iff (show Measurable (fun z=>ENNReal.ofReal (-φ z)) from φ.continuous.neg.measurable.ennreal_ofReal)]
    refine ae_of_all _ fun z hz=>le_of_not_gt fun h=>hz ?_
    have hz' : z∉tsupport φ := hB (by rw [mem_ball,dist_eq_norm];exact h)
    simp [image_eq_zero_of_notMem_tsupport hz']

theorem dualCov_remove_point {V : Set ℂ} (hV : IsOpen V) (a : ℂ)
    {μ ν : Measure ℂ} {R : ℝ} (hR : 0<R)
    (hμ : ∀ᵐ z∂μ,R≤‖z-a‖) (hν : ∀ᵐ z∂ν,R≤‖z-a‖) :
    dualCov V (zeroSpace V) μ ν=dualCov (V\{a}) (zeroSpace (V\{a})) μ ν := by
  have hsum : ∀ᵐ z∂μ+ν,R≤‖z-a‖ := ae_add_measure_iff.mpr ⟨hμ,hν⟩
  unfold dualCov
  rw [dualNormSq_remove_point hV a hR hμ,dualNormSq_remove_point hV a hR hν,
    dualNormSq_remove_point hV a hR hsum]

theorem greenCov_remove_point {V : Set ℂ} (hV : IsOpen V) (a : ℂ)
    {U : Window} (φ ψ : Test U) (hφ : a∉tsupport φ) (hψ : a∉tsupport ψ) :
    greenCov V φ ψ=greenCov (V\{a}) φ ψ := by
  obtain ⟨R,hR,hp,hn⟩ := testMeas_away_point φ hφ
  obtain ⟨S,hS,hp',hn'⟩ := testMeas_away_point ψ hψ
  have hr : 0<min R S := lt_min hR hS
  have hp₁ := hp.mono fun z hz=>(min_le_left R S).trans hz
  have hn₁ := hn.mono fun z hz=>(min_le_left R S).trans hz
  have hp₂ := hp'.mono fun z hz=>(min_le_right R S).trans hz
  have hn₂ := hn'.mono fun z hz=>(min_le_right R S).trans hz
  unfold greenCov zeroGFFTestCov
  rw [dualCov_remove_point hV a hr hp₁ hp₂,dualCov_remove_point hV a hr hp₁ hn₂,
    dualCov_remove_point hV a hr hn₁ hp₂,dualCov_remove_point hV a hr hn₁ hn₂]

end IGBlueprint.Lib.N21_2
