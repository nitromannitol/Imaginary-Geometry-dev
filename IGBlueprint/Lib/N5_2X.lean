import IGBlueprint.Lib.N5_2W
import IGBlueprint.Lib.N5_2V

/-!
# Node 5.2, clause 2 for any lifetimes, from the meeting inside the pocket

IG.tex 2037-2054. This version drops legality. Transience comes from `Transient` (as in
`ae_noMeeting_or_merge`), and the agreement after the meeting comes from `ae_agree`. What is
left as input is the meeting point (before both lifetimes, in `H`, on the bank of the pocket
opposite to its base) and the injectivity of the first path. The deterministic step is
`joinsInside_of_fin`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N5_2

open IGBlueprint

/-- Translating a regular path keeps it regular, for any lifetime. -/
theorem regular_sub_any {η : ℝ≥0 → ℂ} {ζ : ℝ≥0∞} (hr : Regular η ζ) (x : ℝ) :
    Regular (fun t => η t - x) ζ := by
  refine ⟨hr.1.sub continuousOn_const, fun hζ => ?_⟩
  have h1 := ((continuous_translate (-(x : ℂ))).tendsto pole).comp (hr.2 hζ)
  have e1 : translate (-(x : ℂ)) pole = pole := by
    simp [translate, atInfinity, pole]
  have e2 : translate (-(x : ℂ)) ∘ (pt ∘ η) = pt ∘ fun t => η t - x := by
    funext t
    simp only [Function.comp_apply, translate, atInfinity, pt, OnePoint.map_some]
    rw [← sub_eq_add_neg]
  rw [e1, e2] at h1
  exact h1

/-- Translating a completed trace translates its parametrization, for any lifetime. -/
theorem map_translate_ct {η : ℝ≥0 → ℂ} {ζ : ℝ≥0∞} (hr : Regular η ζ) (x : ℝ) :
    (completedTrace η ζ).map (translate (-x)) = completedTrace (fun t => η t - x) ζ := by
  rw [completedTrace_eq, map_ofFun (continuousOn_ctFun hr) (continuous_translate _)]
  show Curve.ofFun _ = Curve.ofFun (ctFun (fun t => η t - x) ζ)
  congr 1
  funext u
  by_cases hu : u < 1
  · simp only [Function.comp_apply, ctFun, if_pos hu, translate, atInfinity, pt,
      OnePoint.map_some]
    rw [← sub_eq_add_neg]
  · by_cases hζ : ζ = ⊤
    · simp [ctFun, hu, hζ, translate, atInfinity, pole]
    · simp only [Function.comp_apply, ctFun, if_neg hu, if_neg hζ, translate, atInfinity, pt,
        OnePoint.map_some]
      rw [← sub_eq_add_neg]

/-- Agreement after a contact survives a common translation. -/
theorem agree_sub {η₁ η₂ : ℝ≥0 → ℂ} {ζ₁ ζ₂ : ℝ≥0∞} {s t : ℝ≥0} (x : ℂ)
    (h : InteractingSLE.AgreeAsCurvesAfter η₁ ζ₁ s η₂ ζ₂ t) :
    InteractingSLE.AgreeAsCurvesAfter (fun r => η₁ r - x) ζ₁ s (fun r => η₂ r - x) ζ₂ t := by
  obtain ⟨a, c, h1, h2, h3, h4, h5, e, he⟩ := h
  refine ⟨a, c, h1, h2, h3, h4, h5, e, fun s' => ?_⟩
  show η₂ (e s') - x = η₁ s' - x
  rw [he s']

/-- **Clause 2 of `n5_2` for any lifetimes**, from the meeting inside the pocket. No legality:
transience is `hT`, agreement after the meeting is `ae_agree`. -/
theorem clause2_of_input {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k u v θ : ℝ} (hk : flowing k) {b : Steps} (hb : b.valid) {h : Ω → HField}
    (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes) (hT : Transient k b θ P h)
    {A B : Ω → Curve} {η₁ η₂ : Ω → ℝ≥0 → ℂ} {ζ₁ ζ₂ : Ω → ℝ≥0∞}
    (h₁ : InteractingSLE.IsFlowLine k b.value b.changes u θ P h η₁ ζ₁)
    (h₂ : InteractingSLE.IsFlowLine k b.value b.changes v θ P h η₂ ζ₂)
    (hA : ∀ᵐ ω ∂P, A ω = completedTrace (η₁ ω) (ζ₁ ω))
    (hB : ∀ᵐ ω ∂P, B ω = completedTrace (η₂ ω) (ζ₂ ω))
    (hinj : ∀ᵐ ω ∂P, InjOn (η₁ ω) {t | (t : ℝ≥0∞) ≤ ζ₁ ω})
    (hin : ∀ᵐ ω ∂P, ∀ p : Pocket, StrictBase (A ω) p u v (b.word k v θ) →
      ∃ s₀ t₀ : ℝ≥0, (s₀ : ℝ≥0∞) < ζ₁ ω ∧ (t₀ : ℝ≥0∞) < ζ₂ ω ∧ η₁ ω s₀ = η₂ ω t₀ ∧
        η₁ ω s₀ ∈ H ∧ pt (η₁ ω s₀ - u) ∈ bank p.chart p.side.opp) :
    ∀ᵐ ω ∂P, ∀ p : Pocket, StrictBase (A ω) p u v (b.word k v θ) →
      JoinsInside ((A ω).map (translate (-u))) ((B ω).map (translate (-u))) p := by
  filter_upwards [hA, hB, ae_continuousOn h₁, ae_continuousOn h₂, hT u η₁ ζ₁ h₁,
    hT v η₂ ζ₂ h₂, ae_start h₁, ae_start h₂, hinj, ae_agree hk hb hh h₁ h₂, hin]
    with ω hAω hBω hc₁ hc₂ ht₁ ht₂ h0₁ h0₂ hinjω hagω hω
  intro p hp
  have hr₁ : Regular (η₁ ω) (ζ₁ ω) := ⟨hc₁, ht₁⟩
  have hr₂ : Regular (η₂ ω) (ζ₂ ω) := ⟨hc₂, ht₂⟩
  have eA : (A ω).map (translate (-u)) = completedTrace (fun t => η₁ ω t - u) (ζ₁ ω) := by
    rw [hAω, map_translate_ct hr₁ u]
  have eB : (B ω).map (translate (-u)) = completedTrace (fun t => η₂ ω t - u) (ζ₂ ω) := by
    rw [hBω, map_translate_ct hr₂ u]
  obtain ⟨s₀, t₀, hs₀, ht₀, hst, hH, hbank⟩ := hω p hp
  have hag := agree_sub (u : ℂ) (hagω s₀ t₀ hs₀.le ht₀.le hst)
  have hp' : p.ofChord (completedTrace (fun t => η₁ ω t - u) (ζ₁ ω)) := by
    rw [← eA]
    exact hp.1
  have h0₁' : (fun t => η₁ ω t - (u : ℂ)) 0 ∉ H := by
    show η₁ ω 0 - (u : ℂ) ∉ H
    intro hm
    apply h0₁
    have hm' : (0 : ℝ) < (η₁ ω 0 - (u : ℂ)).im := hm
    show (0 : ℝ) < (η₁ ω 0).im
    simpa using hm'
  have h0₂' : (fun t => η₂ ω t - (u : ℂ)) 0 ∉ H := by
    show η₂ ω 0 - (u : ℂ) ∉ H
    intro hm
    apply h0₂
    have hm' : (0 : ℝ) < (η₂ ω 0 - (u : ℂ)).im := hm
    show (0 : ℝ) < (η₂ ω 0).im
    simpa using hm'
  have hinj' : InjOn (fun t => η₁ ω t - (u : ℂ)) {t | (t : ℝ≥0∞) ≤ ζ₁ ω} :=
    fun a ha c hc hac => hinjω ha hc (sub_left_injective hac)
  have hst' : (fun t => η₁ ω t - (u : ℂ)) s₀ = (fun t => η₂ ω t - (u : ℂ)) t₀ := by
    show η₁ ω s₀ - (u : ℂ) = η₂ ω t₀ - (u : ℂ)
    rw [hst]
  have hH' : (fun t => η₁ ω t - (u : ℂ)) s₀ ∈ H := by
    have hm : (0 : ℝ) < (η₁ ω s₀).im := hH
    show (0 : ℝ) < (η₁ ω s₀ - (u : ℂ)).im
    simpa using hm
  rw [eA, eB]
  exact joinsInside_of_fin (regular_sub_any hr₁ u) (regular_sub_any hr₂ u) h0₁' h0₂' hinj' hs₀
    ht₀ hst' hH' hag hp' hbank

end IGBlueprint.Lib.N5_2

