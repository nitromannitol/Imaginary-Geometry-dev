import IGBlueprint.QScratch.BlockQ2

/-! The lowest bad point of a set function on the plane, measurably in a parameter (for `bad_measurable`). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

/-- The lowest, then leftmost, point of a set in the period `0 ≤ Im < 2π`. -/
def lowest (K : Set ℂ) : ℂ :=
  Classical.epsilon fun w => w ∈ K ∧ w.im ∈ Ico 0 fullTurn ∧
    ∀ w' ∈ K, w'.im ∈ Ico 0 fullTurn → w.im < w'.im ∨ (w.im = w'.im ∧ w.re ≤ w'.re)

/-- Deterministic measurable selection. `Λ a` is a monotone, finitely subadditive set function; the bad points of
`a` are those all of whose balls have infinite value (a closed set). If they lie in `0 ≤ re`, and those left of `M a`
stay `η` away from `M a`, then the lowest of those left of `M a` is a measurable function of `a`, a.e. where `G`
holds. -/
theorem exists_lowest_bad {α : Type*} [MeasurableSpace α] (τ : Measure α) (G : α → Prop)
    (Λ : α → Set ℂ → ℝ≥0∞) (h0 : ∀ a, Λ a ∅ = 0) (hmono : ∀ a, Monotone (Λ a))
    (hadd : ∀ a U V, Λ a (U ∪ V) ≤ Λ a U + Λ a V)
    (hm : ∀ V, IsOpen V → ∃ l : α → ℝ≥0∞, Measurable l ∧ ∀ᵐ a ∂τ, G a → Λ a V = l a)
    (M : α → ℝ) (hM : Measurable M) :
    ∃ s : α → ℂ, Measurable s ∧ ∀ᵐ a ∂τ, G a → ∀ η > 0,
      (∀ z : ℂ, (∀ ε > 0, Λ a (Metric.ball z ε) = ∞) → 0 ≤ z.re ∧ (z.re < M a → z.re ≤ M a - η)) →
        s a = lowest {z | (∀ ε > 0, Λ a (Metric.ball z ε) = ∞) ∧ z.re < M a} := by
  sorry

end IGBlueprint.E3
