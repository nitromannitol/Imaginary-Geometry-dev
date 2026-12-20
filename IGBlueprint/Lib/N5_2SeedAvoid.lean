import IGBlueprint.Lib.N5_2F
import InteractingSLE.Spec.Supplement.G12Low

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N5_2
open IGBlueprint InteractingSLE
open InteractingSLE.PiecewiseConstantBoundaryData

/-- A distinct seed with positive available lifetime is polar for
the other equal-angle flow line, including that line's endpoint. -/
theorem ae_avoid_other_seed {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k u v θ : ℝ} (hk : flowing k) (huv : u≠v)
    {b : Steps} (hb : b.valid) {h : Ω → HField}
    (hh : IsGFFWithBoundaryData P h b.value b.changes)
    {η₁ η₂ : Ω → ℝ≥0 → ℂ} {ζ₁ ζ₂ : Ω → ℝ≥0∞}
    (h₁ : IsFlowLine k b.value b.changes u θ P h η₁ ζ₁)
    (h₂ : IsFlowLine k b.value b.changes v θ P h η₂ ζ₂) :
    ∀ᵐ ω ∂P, 0<ζ₂ ω → ∀ t : ℝ≥0,(t:ℝ≥0∞)≤ζ₁ ω → η₁ ω t≠(v:ℂ) := by
  have hseed := Supp9.ae_seedWeights_of_isFlowLine h₂
  have hG := Supp7.g12FlowStatement k hk.1 hk.2 b.value b.changes hb u θ v P h hh η₁ ζ₁ h₁
  rcases lt_or_gt_of_ne huv with huv|hvu
  · by_cases hR : -2<Sec4.cumWeightRight k (rightLim b.value v+θ*QuantumZipper.chiC k)
    · filter_upwards [hG.1 huv (by linarith [hk.2])] with ω hω _ t ht
      exact hω t ht
    · filter_upwards [hseed] with ω hω hz
      exact False.elim (hR (hω hz).2)
  · by_cases hL : -2<Sec4.cumWeightLeft k (leftLim b.value v+θ*QuantumZipper.chiC k)
    · filter_upwards [hG.2 hvu (by linarith [hk.2])] with ω hω _ t ht
      exact hω t ht
    · filter_upwards [hseed] with ω hω hz
      exact False.elim (hL (hω hz).1)

/-- For two legal flow-line words, their different initial real points
are avoided by the other flow line throughout its lifetime. -/
theorem ae_mutual_seed_avoidance {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k u v θ : ℝ} (hk : flowing k) (huv : u≠v)
    {b : Steps} (hb : b.valid) {h : Ω → HField}
    (hh : IsGFFWithBoundaryData P h b.value b.changes)
    (hu : (b.word k u θ).legal) (hv : (b.word k v θ).legal)
    {η₁ η₂ : Ω → ℝ≥0 → ℂ} {ζ₁ ζ₂ : Ω → ℝ≥0∞}
    (h₁ : IsFlowLine k b.value b.changes u θ P h η₁ ζ₁)
    (h₂ : IsFlowLine k b.value b.changes v θ P h η₂ ζ₂) :
    ∀ᵐ ω ∂P, (∀ t,η₁ ω t≠(v:ℂ)) ∧ ∀ t,η₂ ω t≠(u:ℂ) := by
  filter_upwards [ae_avoid_other_seed hk huv hb hh h₁ h₂,
    ae_avoid_other_seed hk huv.symm hb hh h₂ h₁,ae_life_top hk.1 hu h₁,ae_life_top hk.1 hv h₂]
    with ω h1 h2 hL hR
  exact ⟨fun t=>h1 (by simp [hR]) t (by simp [hL]),
    fun t=>h2 (by simp [hL]) t (by simp [hR])⟩

end IGBlueprint.Lib.N5_2
