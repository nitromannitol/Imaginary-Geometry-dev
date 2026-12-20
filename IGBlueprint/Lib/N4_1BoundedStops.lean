import IGBlueprint.Lib.N4_1ControlSuccess

/-! A continuous adapted control process, constant after a finite
protected stop, admits increasing bounded threshold stops exhausting
the whole protected interval. Bounds hold at the stops themselves. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal
namespace IGBlueprint.Lib.N4_1

theorem exists_exhausting_positive_threshold_stops {Ω : Type} {mΩ : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} {σ : Ω → ℝ≥0}
    (hσ : IsStoppingTime 𝓕 fun ω => (σ ω : WithTop ℝ≥0))
    {X : ℝ≥0 → Ω → ℝ} (hX : Adapted 𝓕 X) (hc : ∀ ω, Continuous (X · ω))
    (hconst : ∀ t ω, X t ω = X (min t (σ ω)) ω)
    {B : ℝ} (hB : ∀ ω, X 0 ω ≤ B) :
    ∃ τ : ℕ → Ω → ℝ≥0,
      (∀ n, IsStoppingTime 𝓕 fun ω => (τ n ω : WithTop ℝ≥0)) ∧
      Monotone τ ∧
      (∀ n ω, τ n ω ≤ σ ω ∧ τ n ω ≤ (n : ℝ≥0)+1) ∧
      (∀ n ω, 0 < σ ω → 0 < τ n ω) ∧
      (∀ n ω t, t ≤ τ n ω → X t ω ≤ B+(n : ℝ)+1) ∧
      ∀ ω, ∀ᶠ n in atTop, τ n ω = σ ω := by
  refine ⟨fun n ω => recordControlStop (σ ω) ((n:ℝ≥0)+1) (B+(n:ℝ)+1) (X · ω),?_⟩
  exact exact_recordControlStops hσ hX hc hconst hB


/-- Earlier exhaustion statement, obtained from the positive-stop version. -/
theorem exists_exhausting_threshold_stops {Ω : Type} {mΩ : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} {σ : Ω → ℝ≥0}
    (hσ : IsStoppingTime 𝓕 fun ω => (σ ω : WithTop ℝ≥0))
    {X : ℝ≥0 → Ω → ℝ} (hX : Adapted 𝓕 X) (hc : ∀ ω, Continuous (X · ω))
    (hconst : ∀ t ω, X t ω = X (min t (σ ω)) ω)
    {B : ℝ} (hB : ∀ ω, X 0 ω ≤ B) :
    ∃ τ : ℕ → Ω → ℝ≥0,
      (∀ n, IsStoppingTime 𝓕 fun ω => (τ n ω : WithTop ℝ≥0)) ∧
      Monotone τ ∧
      (∀ n ω, τ n ω ≤ σ ω ∧ τ n ω ≤ (n : ℝ≥0)+1) ∧
      (∀ n ω t, t ≤ τ n ω → X t ω ≤ B+(n : ℝ)+1) ∧
      ∀ ω, ∀ᶠ n in atTop, τ n ω = σ ω := by
  obtain ⟨τ,hτ,hmono,hle,_,hbound,hend⟩ := exists_exhausting_positive_threshold_stops hσ hX hc hconst hB
  exact ⟨τ,hτ,hmono,hle,hbound,hend⟩

end IGBlueprint.Lib.N4_1
