import IGBlueprint.Lib.N21_1PairChartThreshold
import IGBlueprint.Lib.RadialChordalSplit

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Real NNReal ENNReal Classical

namespace IGBlueprint.Lib.RadialChordalSplit

/-- The recovered split reads every original label exactly once. -/
def wordSplitEquiv {N : ℕ} (g0 : Fin N → ℝ) (y : ℝ) (hav : ∀ i,g0 i≠y) :
    Fin (highS g0 y).card ⊕ Fin (lowS g0 y).card ≃ Fin N :=
  Equiv.ofBijective (Sum.elim (eL g0 y) (eR g0 y)) (by
    constructor
    · intro x z h
      rcases x with i|i <;> rcases z with j|j
      · exact congrArg Sum.inl (injective_eL (g0 := g0) (y := y) h)
      · change eL g0 y i=eR g0 y j at h
        have hl := eL_mem (g0 := g0) (y := y) i
        have hr := eR_mem (g0 := g0) (y := y) j
        rw [h] at hl
        exact (lt_asymm hl hr).elim
      · change eR g0 y i=eL g0 y j at h
        have hl := eL_mem (g0 := g0) (y := y) j
        have hr := eR_mem (g0 := g0) (y := y) i
        rw [h] at hr
        exact (lt_asymm hl hr).elim
      · exact congrArg Sum.inr ((eR g0 y).injective h)
    · intro i
      rcases lt_or_gt_of_ne (hav i) with h|h
      · obtain ⟨j,hj⟩ := mem_range_eR (g0 := g0) (y := y) h
        exact ⟨Sum.inr j,hj⟩
      · obtain ⟨j,hj⟩ := mem_range_eL (g0 := g0) (y := y) h
        exact ⟨Sum.inl j,hj⟩)

@[simp] theorem wordSplitEquiv_inl {N : ℕ} (g0 : Fin N → ℝ) (y : ℝ) (hav : ∀ i,g0 i≠y)
    (i : Fin (highS g0 y).card) : wordSplitEquiv g0 y hav (.inl i)=eL g0 y i := rfl

@[simp] theorem wordSplitEquiv_inr {N : ℕ} (g0 : Fin N → ℝ) (y : ℝ) (hav : ∀ i,g0 i≠y)
    (i : Fin (lowS g0 y).card) : wordSplitEquiv g0 y hav (.inr i)=eR g0 y i := rfl

end IGBlueprint.Lib.RadialChordalSplit
