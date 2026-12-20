import Mathlib.MeasureTheory.Measure.Restrict

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
namespace IGBlueprint.Lib.N62_4

/-- After two samples and their deterministic analytic coordinates have
been fixed, restricted absolute continuity allows one common choice of
parametrization in any positive-probability support event. -/
theorem exists_common_coordinate {X : Type*} [MeasurableSpace X] {γ : Measure X}
    {K : Set X} (hK : MeasurableSet K) (hK0 : γ K≠0) {T₁ T₂ : X → X}
    (hm₁ : Measurable T₁) (hm₂ : Measurable T₂)
    (hAC₁ : (γ.restrict K).map T₁ ≪ γ) (hAC₂ : (γ.restrict K).map T₂ ≪ γ)
    {P₁ P₂ : X → Prop} (hP₁ : ∀ᵐ x ∂γ,P₁ x) (hP₂ : ∀ᵐ x ∂γ,P₂ x) :
    ∃ x∈K,P₁ (T₁ x) ∧ P₂ (T₂ x) := by
  have hμ : γ.restrict K≠0 := by
    intro h
    apply hK0
    rw [←Measure.restrict_apply_univ,h]
    simp
  haveI : NeBot (ae (γ.restrict K)) := ae_neBot.2 hμ
  have h₁ := ae_of_ae_map hm₁.aemeasurable (hAC₁.ae_le hP₁)
  have h₂ := ae_of_ae_map hm₂.aemeasurable (hAC₂.ae_le hP₂)
  exact ((ae_restrict_mem hK).and (h₁.and h₂)).exists

end IGBlueprint.Lib.N62_4
