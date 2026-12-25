import Mathlib.Probability.Kernel.CondDistrib

/-!
# Lifting a property along an absolutely continuous image

If the image of `μ₁` under `π₁` is absolutely continuous to the image of `μ₂` under `π₂`, and `(π₂, h)` lies in a
measurable set `T` almost surely, then for almost every point of the first space there is a value `g` with
`(π₁, g)` in `T`. The value is taken from the law of `h` given `π₂`.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory

namespace IGBlueprint.PrintedIV.R4A

theorem ae_exists_of_map_ac {β G Ω₁ Ω₂ : Type*} [MeasurableSpace β] [MeasurableSpace G]
    [StandardBorelSpace G] [Nonempty G] {m₁ : MeasurableSpace Ω₁} {m₂ : MeasurableSpace Ω₂}
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsFiniteMeasure μ₂] {π₁ : Ω₁ → β} {π₂ : Ω₂ → β}
    {h : Ω₂ → G} (mπ₁ : Measurable π₁) (mπ₂ : Measurable π₂) (mh : Measurable h)
    (hac : μ₁.map π₁ ≪ μ₂.map π₂) {T : Set (β × G)} (hT : MeasurableSet T)
    (hmem : ∀ᵐ o ∂μ₂, (π₂ o, h o) ∈ T) : ∀ᵐ p ∂μ₁, ∃ g, (π₁ p, g) ∈ T := by
  have h1 : ∀ᵐ x ∂((μ₂.map π₂) ⊗ₘ condDistrib h π₂ μ₂), x ∈ T := by
    rw [compProd_map_condDistrib mπ₂.aemeasurable mh.aemeasurable]
    exact (ae_map_iff (mπ₂.prodMk mh).aemeasurable hT).2 hmem
  have h2 : ∀ᵐ b ∂(μ₂.map π₂), ∃ g, (b, g) ∈ T := by
    filter_upwards [Measure.ae_ae_of_ae_compProd h1] with b hb
    exact hb.exists
  exact ae_of_ae_map (p := fun b => ∃ g, (b, g) ∈ T) mπ₁.aemeasurable (hac.ae_le h2)

end IGBlueprint.PrintedIV.R4A
