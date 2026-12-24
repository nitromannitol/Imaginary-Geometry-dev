import IGBlueprint.Lib.LocRem

/-! Removability of the seam: the covering premise `SeamShadow`, and the local removability
which it gives. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N76_5Tail

/-- The plane set `E` is covered, away from `0`, by countably many compact sets each of which has
finitely many charts with finite shadow sums: the hypotheses of
`QuantumZipper.JS.removable_of_shadow`, piece by piece. -/
def SeamShadow (E : Set ℂ) : Prop :=
  ∃ K : ℕ → Set ℂ,
    (∀ n, IsCompact (K n) ∧ ∃ (N : ℕ) (R : ℝ) (F : Fin N → ℂ → ℂ),
      (∀ i, QuantumZipper.JS.IsChart (K n) R (F i)) ∧
      (∀ i, QuantumZipper.JS.shadowSum R (F i) < ⊤) ∧
      K n ⊆ ⋃ i, F i '' (((↑) : ℝ → ℂ) '' Icc (-R) R)) ∧
    E \ {0} ⊆ ⋃ n, K n

theorem SeamShadow.locRem {E : Set ℂ} (h : SeamShadow E) : IGBlueprint.LocRem E := by
  obtain ⟨K, hK, hE⟩ := h
  exact IGBlueprint.LocRem.of_countable_charts 0 hK hE

end IGBlueprint.Lib.N76_5Tail
