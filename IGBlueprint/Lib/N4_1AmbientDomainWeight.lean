import IGBlueprint.Lib.N4_1AmbientTestProbability

/-! A test supported inside the common chart can be integrated against
a spatial probability with a bounded weight vanishing outside the chart. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Complex
open scoped NNReal
namespace IGBlueprint.Lib.N4_1

theorem exists_ambient_domain_weight (φ : HTest) {J : Set ℂ}
    (hs : tsupport φ⊆J) :
    ∃ (Q : Measure ℂ) (w : ℂ → ℝ), IsProbabilityMeasure Q ∧ Measurable w ∧
      (∃ K : ℝ, 0≤K ∧ ∀ z, |w z|≤K) ∧ (∀ᵐ z ∂Q, z∈H) ∧ Integrable Complex.im Q ∧
      (∀ z∉J, w z=0) ∧ (∀ z∉tsupport φ, w z=0) ∧ (∀ f : ℂ → ℝ, against f φ=∫ z,w z*f z ∂Q) := by
  obtain ⟨Q,b,hQ,hb,⟨K,hK⟩,hH,hI,hread⟩ := exists_ambient_test_probability φ
  let S := tsupport φ
  have hS : MeasurableSet S := (isClosed_tsupport φ).measurableSet
  let w := S.indicator b
  have hK0 : 0≤K := (abs_nonneg _).trans (hK 0)
  refine ⟨Q,w,hQ,hb.indicator hS,⟨K,hK0,fun z => ?_⟩,hH,hI,fun z hz => indicator_of_notMem (fun h => hz (hs h)) b,fun z hz => indicator_of_notMem hz b,fun f => ?_⟩
  · by_cases hz : z∈S
    · rw [show w z=b z from indicator_of_mem hz b]
      exact hK z
    · rw [show w z=0 from indicator_of_notMem hz b,abs_zero]
      exact hK0
  · have h := hread (S.indicator f)
    have h1 : against (S.indicator f) φ=against f φ := by
      unfold against
      apply integral_congr_ae
      exact ae_of_all _ fun z => by
        change S.indicator f z * φ z = f z * φ z
        by_cases hz : z∈S
        · rw [indicator_of_mem hz]
        · rw [indicator_of_notMem hz,image_eq_zero_of_notMem_tsupport hz,mul_zero,mul_zero]
    rw [h1] at h
    rw [h]
    apply integral_congr_ae
    exact ae_of_all _ fun z => by
      change b z * S.indicator f z = w z * f z
      by_cases hz : z∈S
      · rw [indicator_of_mem hz,show w z=b z from indicator_of_mem hz b]
      · rw [indicator_of_notMem hz,show w z=0 from indicator_of_notMem hz b,mul_zero,zero_mul]

end IGBlueprint.Lib.N4_1
