import IGBlueprint.Lib.N28_2HelperCoupling

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory

namespace IGBlueprint.Lib.N28_2

/-- Complete two retained actual observations to their full
reference samples on one extension. The original joint experiment
is preserved exactly, both completion marginals are dominated by
their corresponding references, and both observations agree. -/
theorem complete_two_reference_reads {X Y₁ Y₂ Z₁ Z₂ : Type*}
    [MeasurableSpace X] [MeasurableSpace Y₁] [MeasurableSpace Y₂]
    [MeasurableEq Y₁] [MeasurableEq Y₂] [MeasurableSpace Z₁] [MeasurableSpace Z₂]
    [StandardBorelSpace Z₁] [StandardBorelSpace Z₂] [Nonempty Z₁] [Nonempty Z₂]
    {P : Measure X} [IsProbabilityMeasure P] {μ₁ : Measure Z₁} {μ₂ : Measure Z₂}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {A₁ : X→Y₁} {A₂ : X→Y₂} {F₁ : Z₁→Y₁} {F₂ : Z₂→Y₂}
    (hA₁ : Measurable A₁) (hA₂ : Measurable A₂) (hF₁ : Measurable F₁) (hF₂ : Measurable F₂)
    (hAC₁ : P.map A₁≪μ₁.map F₁) (hAC₂ : P.map A₂≪μ₂.map F₂) :
    ∃ Q : Measure ((X×Z₁)×Z₂),IsProbabilityMeasure Q ∧ Q.map (Prod.fst∘Prod.fst)=P ∧
      Q.map (Prod.snd∘Prod.fst)≪μ₁ ∧ Q.map Prod.snd≪μ₂ ∧
      ∀ᵐ x∂Q,F₁ x.1.2=A₁ x.1.1 ∧ F₂ x.2=A₂ x.1.1 := by
  obtain ⟨Q₁,hQ₁,hQ₁P,hQ₁μ,hMatch₁⟩ := lift_reference_ac hA₁ hF₁ hAC₁
  letI := hQ₁
  have hAC₂' : Q₁.map (A₂∘Prod.fst)≪μ₂.map F₂ := by
    rw [←Measure.map_map hA₂ measurable_fst,hQ₁P]
    exact hAC₂
  obtain ⟨Q,hQ,hQfst,hQsnd,hMatch₂⟩ := lift_reference_ac (hA₂.comp measurable_fst) hF₂ hAC₂'
  refine ⟨Q,hQ,?_,?_,hQsnd,?_⟩
  · rw [←Measure.map_map measurable_fst measurable_fst,hQfst,hQ₁P]
  · rw [←Measure.map_map measurable_snd measurable_fst,hQfst]
    exact hQ₁μ
  · have h₁ := ae_of_ae_map measurable_fst.aemeasurable (hQfst.symm ▸ hMatch₁)
    exact h₁.and hMatch₂

end IGBlueprint.Lib.N28_2
