import IGBlueprint.Lib.N27_1_SelectLabels
import IGBlueprint.Lib.N27_1_TrialTail
import IGBlueprint.Lib.N27_1CollarRef

/-! 27.1: the selected labels give trials once the cap contacts are supplied. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric
open RefScale

theorem TrialLink {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {z : ℕ → ℂ}
    {γ : Ω → ℕ → Ray} {a : Ω → ℕ → Passage} {s T : Ω → ℝ}
    {i : Ω → ℕ → ℕ} {jf : Ray → ℕ → ℕ} {A : ℕ → Set (Ray × Ray)}
    {E : Set Ω} {k : ℝ} {e : Side} (j : ℕ)
    (hj : ∀ᵐ x ∂P, Function.Injective (z ∘ i x) → (∀ n, i x n ≠ 0) → jf (γ x 0) = i x)
    (hc : ∀ᵐ x ∂P, s x < T x → (a x 0).isolatedIn ((a x 0).I ∩ Iic (T x)) (s x) →
      (a x 0).pos (s x) ≠ z 0 →
      Function.Injective (z ∘ i x) → (∀ n, i x n ≠ 0) →
      (a x 0).approaching (s x) e (z ∘ i x) →
      x ∈ E ∧ T x ∈ (a x 0).I ∧ ∃ (F : ℂ → ℂ) (xs ys : ℕ → ℝ),
        Tendsto F (𝓝[IGBlueprint.H] (0 : ℂ)) (𝓝 ((a x 0).pos (s x))) ∧
        Tendsto xs atTop (𝓝 0) ∧ Tendsto ys atTop (𝓝 0) ∧ (∀ n, 0 < ys n) ∧
        ∀ᶠ n in atTop, (γ x 0, γ x (i x n)) ∈ A n →
          capContact (a x 0) (a x (i x n)) k e (T x) (capImage F (xs n) (ys n))) :
    ∀ᵐ x ∂P, s x < T x → (a x 0).isolatedIn ((a x 0).I ∩ Iic (T x)) (s x) →
      (a x 0).pos (s x) ≠ z 0 →
      Function.Injective (z ∘ i x) → (∀ n, i x n ≠ 0) →
      (a x 0).approaching (s x) e (z ∘ i x) →
      x ∈ E ∧ ∀ᶠ n in atTop, (γ x 0, γ x (jf (γ x 0) n)) ∈ A n →
        (a x 0).trial (a x (i x n)) k e (T x)
          (Metric.ball ((a x 0).pos (s x)) (1 / ((j : ℝ) + 1))) := by

  filter_upwards [hj, hc] with x h1 h2 hs hiso hne hinj h0 happ
  obtain ⟨hE, hT, F, xs, ys, hF, hx, hy, hp, hcap⟩ := h2 hs hiso hne hinj h0 happ
  refine ⟨hE, ?_⟩
  rw [h1 hinj h0]
  exact TrialTail hx hy hp hF (b := fun n => a x (i x n))
    (S := fun n => (γ x 0, γ x (i x n)) ∈ A n) hT hcap j

end IGBlueprint.Lib.N27_1
