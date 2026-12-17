import IGBlueprint.Lib.N5_2J
import IGBlueprint.Lib.N5_2P

/-!
# Node 5.2, clause 2 for legal words, from the meeting inside the pocket

IG.tex 2037-2054. With both words legal (infinite lifetimes, simple first curve), clause 2 of
`n5_2` follows from the probabilistic input "the second curve first meets the first one inside
`H`, on the bank of the pocket opposite to its base, and agrees with it afterwards"
(`clause2_of_top`). The curves are read after the translation by `−u`
(`map_translate_completedTrace`), and the deterministic step is `joinsInside_of`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N5_2

open IGBlueprint

/-- Translating a regular path of infinite lifetime keeps it regular. -/
theorem regular_sub {η : ℝ≥0 → ℂ} (hr : Regular η ⊤) (x : ℝ) :
    Regular (fun t => η t - x) ⊤ := by
  refine ⟨hr.1.sub continuousOn_const, fun _ => ?_⟩
  have h1 := ((continuous_translate (-(x : ℂ))).tendsto pole).comp (hr.2 rfl)
  have e1 : translate (-(x : ℂ)) pole = pole := by
    simp [translate, atInfinity, pole]
  have e2 : translate (-(x : ℂ)) ∘ (pt ∘ η) = pt ∘ fun t => η t - x := by
    funext t
    simp only [Function.comp_apply, translate, atInfinity, pt, OnePoint.map_some]
    rw [← sub_eq_add_neg]
  rw [e1, e2] at h1
  exact h1

/-- **Clause 2 of `n5_2` for legal words**, from the meeting inside the pocket. -/
theorem clause2_of_top {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k u v θ : ℝ} (hk : flowing k) {b : Steps} {h : Ω → HField} {A B : Ω → Curve}
    (hu : (b.word k u θ).legal) (hv : (b.word k v θ).legal)
    {η₁ η₂ : Ω → ℝ≥0 → ℂ} {ζ₁ ζ₂ : Ω → ℝ≥0∞}
    (h₁ : InteractingSLE.IsFlowLine k b.value b.changes u θ P h η₁ ζ₁)
    (h₂ : InteractingSLE.IsFlowLine k b.value b.changes v θ P h η₂ ζ₂)
    (hA : ∀ᵐ ω ∂P, A ω = completedTrace (η₁ ω) (ζ₁ ω))
    (hB : ∀ᵐ ω ∂P, B ω = completedTrace (η₂ ω) (ζ₂ ω))
    (hin : ∀ᵐ ω ∂P, ∀ p : Pocket, StrictBase (A ω) p u v (b.word k v θ) →
      ∃ s₀ t₀ : ℝ≥0, η₁ ω s₀ = η₂ ω t₀ ∧ η₁ ω s₀ ∈ H ∧
        InteractingSLE.AgreeAsCurvesAfter (fun t => η₁ ω t - u) ⊤ s₀
          (fun t => η₂ ω t - u) ⊤ t₀ ∧
        pt (η₁ ω s₀ - u) ∈ bank p.chart p.side.opp) :
    ∀ᵐ ω ∂P, ∀ p : Pocket, StrictBase (A ω) p u v (b.word k v θ) →
      JoinsInside ((A ω).map (translate (-u))) ((B ω).map (translate (-u))) p := by
  filter_upwards [hA, hB, ae_life_top hk.1 hu h₁, ae_life_top hk.1 hv h₂, ae_continuousOn h₁,
    ae_continuousOn h₂, ae_transient hk.1 hu.1 h₁, ae_transient hk.1 hv.1 h₂, ae_start h₁,
    ae_start h₂, ae_injective hk hu h₁, hin] with ω hAω hBω hζ₁ hζ₂ hc₁ hc₂ ht₁ ht₂ h0₁ h0₂ hinj hω
  intro p hp
  have hr₁ : Regular (η₁ ω) ⊤ := by
    rw [hζ₁] at hc₁ ht₁
    exact ⟨hc₁, ht₁⟩
  have hr₂ : Regular (η₂ ω) ⊤ := by
    rw [hζ₂] at hc₂ ht₂
    exact ⟨hc₂, ht₂⟩
  have eA : (A ω).map (translate (-u)) = completedTrace (fun t => η₁ ω t - u) ⊤ := by
    rw [hAω, hζ₁, map_translate_completedTrace hr₁ u]
  have eB : (B ω).map (translate (-u)) = completedTrace (fun t => η₂ ω t - u) ⊤ := by
    rw [hBω, hζ₂, map_translate_completedTrace hr₂ u]
  obtain ⟨s₀, t₀, hst, hH, hag, hbank⟩ := hω p hp
  have hp' : p.ofChord (completedTrace (fun t => η₁ ω t - u) ⊤) := by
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
  have hinj' : Function.Injective fun t => η₁ ω t - (u : ℂ) :=
    fun a c hac => hinj (sub_left_injective hac)
  have hst' : (fun t => η₁ ω t - (u : ℂ)) s₀ = (fun t => η₂ ω t - (u : ℂ)) t₀ := by
    show η₁ ω s₀ - (u : ℂ) = η₂ ω t₀ - (u : ℂ)
    rw [hst]
  have hH' : (fun t => η₁ ω t - (u : ℂ)) s₀ ∈ H := by
    have hm : (0 : ℝ) < (η₁ ω s₀).im := hH
    show (0 : ℝ) < (η₁ ω s₀ - (u : ℂ)).im
    simpa using hm
  rw [eA, eB]
  exact joinsInside_of (regular_sub hr₁ u) (regular_sub hr₂ u) h0₁' h0₂' hinj' hst' hH' hag hp'
    hbank

end IGBlueprint.Lib.N5_2

