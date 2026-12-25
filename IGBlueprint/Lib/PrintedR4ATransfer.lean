import IGBlueprint.Lib.RingStrandsDef

/-! # Two tools for carrying facts about lines over to another field law -/

open MeasureTheory ProbabilityTheory Set Metric

set_option autoImplicit false

namespace IGBlueprint.PrintedIV.R4A

/-- **Carry an almost sure fact of a coupling to another law of the field.** `ν` couples a field with lines. If the law of
`φ g` is absolutely continuous to the law of the field in `ν`, then for almost every `g` there are lines which satisfy the
fact together with `φ g`. No measurability of the fact is used. -/
theorem ae_exists_of_coupling {A F Z : Type*} [MeasurableSpace A] [MeasurableSpace F] [MeasurableSpace Z]
    [StandardBorelSpace Z] [Nonempty Z] (μ : Measure A) (ν : Measure (F × Z)) [IsFiniteMeasure ν]
    (φ : A → F) (hφ : AEMeasurable φ μ) [SFinite (μ.map φ)] (hac : μ.map φ ≪ ν.fst)
    (P : F → Z → Prop) (hP : ∀ᵐ p ∂ν, P p.1 p.2) : ∀ᵐ g ∂μ, ∃ z, P (φ g) z := by
  have h1 : ∀ᵐ p ∂(ν.fst ⊗ₘ ν.condKernel), P p.1 p.2 := by
    rw [ν.disintegrate ν.condKernel]; exact hP
  have h2 : ∀ᵐ f ∂ν.fst, ∀ᵐ z ∂ν.condKernel f, P f z := Measure.ae_ae_of_ae_compProd h1
  have h3 : ∀ᵐ f ∂μ.map φ, ∀ᵐ z ∂ν.condKernel f, P f z := hac.ae_le h2
  have h4 : ∀ᵐ f ∂μ.map φ, ∃ z, P f z := h3.mono fun f hf => hf.exists
  exact ae_of_ae_map hφ h4

/-- A bound for the strands of a larger window bounds those of a smaller one. -/
theorem ringBound_mono {U V : Window} (hUV : points U ⊆ points V) {z : ℕ → ℂ} {X : ℕ → ℝ → ℂ} {c : ℂ} {r₁ r₂ : ℝ}
    (h : IGBlueprint.Lib.RingStrands.RingBound V z X c r₁ r₂) :
    IGBlueprint.Lib.RingStrands.RingBound U z X c r₁ r₂ := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N, fun n σ hσ hs => hN n σ (fun i => ?_) hs⟩
  obtain ⟨h1, h2, h3, h4⟩ := hσ i
  refine ⟨h1, h2, h3, fun t ht => ?_⟩
  obtain ⟨a, b, ha, hb, o, s, ⟨g1, g2, g3, g4⟩, rest⟩ := h4 t ht
  exact ⟨a, b, ha, hb, o, s, ⟨g1, g2, g3, g4.1, g4.2.trans hUV⟩, rest⟩

end IGBlueprint.PrintedIV.R4A
