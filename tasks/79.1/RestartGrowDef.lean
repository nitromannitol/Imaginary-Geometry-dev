import IGBlueprint.S79GaussianData

/-!
# 79.1: restarting the growth along line 1

The second clause of `AnnularCut.restarts`, with the law of the field in the cut for the same kernel. It speaks of line 1 only.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Root79Line2

open IGBlueprint AnnularCut MeasureTheory Set

/-- Given the cut of level `s`, its own cut of level `u < s` is the cut of level `u` of the first cut. -/
def RestartGrow (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, I.marked → I.separated → I.outer.matched p → ∀ s ∈ Ioo 0 I.modulus, ∀ u ∈ Ioo 0 s,
    Conditional (I.gaussian p) (I.unselectedGrowth p s) id fun J R =>
      HasLawOn R (restrictField J.window) (J.gaussian p) ∧
        (J.separated → ∀ᵐ h ∂R, I.unselectedGrowth p u h = J.unselectedGrowth p u (restrictField J.window h))

end IGBlueprint.Root79Line2
