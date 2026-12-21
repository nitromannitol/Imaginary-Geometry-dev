import IGBlueprint.Lib.N3_2ActualCornerAdapted
import IGBlueprint.Lib.N3_2PositiveRateRead

set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
namespace IGBlueprint.Lib.N3_2

/-- The actual normalized chart value and its first two driver
jets are Borel reads of the adapted original corner and moving
normalization. The generator is the same live masked read of the
corrected source drift and D2. -/
theorem combined_jet_mask {Ω : Type*} [MeasurableSpace Ω] {G : Set Ω} (hG : MeasurableSet G)
    {A J A₂ O α β b : Ω→ℝ} (k : ℝ)
    (hA : Measurable (G.indicator A)) (hJ : Measurable (G.indicator J))
    (hA₂ : Measurable (G.indicator A₂)) (hO : Measurable (G.indicator O))
    (hα : Measurable (G.indicator α)) (hβ : Measurable (G.indicator β))
    (hb : Measurable (G.indicator b)) :
    let H₀ ω := β ω+α ω/(O ω-A ω)
    let H₁ ω := α ω*J ω/(O ω-A ω)^2
    let H₂ ω := α ω*A₂ ω/(O ω-A ω)^2+2*α ω*(J ω)^2/(O ω-A ω)^3
    Measurable (G.indicator H₀) ∧ Measurable (G.indicator H₁) ∧ Measurable (G.indicator H₂) ∧
      Measurable (G.indicator fun ω=>b ω*H₁ ω+(k/2-3)*H₂ ω) := by
  intro H₀ H₁ H₂
  have hgap := hO.sub hA
  have h₀ : Measurable (G.indicator H₀) := by
    apply ((hβ.add (hα.div hgap)).indicator hG).congr
    intro ω;by_cases hω : ω∈G <;> simp [H₀,hω]
  have h₁ : Measurable (G.indicator H₁) := by
    apply (((hα.mul hJ).div (hgap.pow_const 2)).indicator hG).congr
    intro ω;by_cases hω : ω∈G <;> simp [H₁,hω]
  have h₂ : Measurable (G.indicator H₂) := by
    apply ((((hα.mul hA₂).div (hgap.pow_const 2)).add
      (((hα.const_mul 2).mul (hJ.pow_const 2)).div (hgap.pow_const 3))).indicator hG).congr
    intro ω;by_cases hω : ω∈G <;> simp [H₂,hω]
  refine ⟨h₀,h₁,h₂,?_⟩
  apply ((hb.mul h₁).add (h₂.const_mul (k/2-3))).congr
  intro ω;by_cases hω : ω∈G <;> simp [hω]

end IGBlueprint.Lib.N3_2
