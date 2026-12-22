import IGBlueprint.Lib.N27_3K1One

/-!
# Node 27.3: realized cuts of two ordinary rays in bounded regions

`BddCuts k T`: two rays of an ordinary family in a proper window which are cut in one bounded region of the
list are almost surely read as the two lines of one gate, with a field in the typical set `T`. The chart of the
gate takes its values in the region. The region must be bounded: if the window is the outside of a disc, a
region of the list can be the outside of a larger disc, and then the two arcs may surround this disc, so that
no conformal image of the half-plane in the window contains both.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_3Fin

open IGBlueprint
open IGBlueprint.Lib.N27_3K1 (Dom)
open IGBlueprint.Lib.N27_5Fin (Cut regions)

/-- **Realized cuts of two ordinary rays in bounded regions.** -/
def BddCuts (k : ℝ) (T : GatePair → Set HField) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (U : Window) (m : ℂ → ℝ) (P : Measure Ω) (z : Fin 2 → ℂ) (θ : Fin 2 → ℝ)
    (h : Ω → Fld U) (γ : Ω → Fin 2 → Ray), Dom U m → OrdinaryFamily (.proper U m) k P z θ h γ →
    ∀ D ∈ regions, Bornology.IsBounded D → closure D ⊆ points U → ∀ s₀ s₁ t₀ t₁ : ℚ, ∀ᵐ x ∂P,
      let a := fun i => Passage.ray U (z i) (γ x i) k (θ i)
      Frm D (a 0) (a 1) s₀ s₁ t₀ t₁ → ∀ O : Window, O ≤ U → D ⊆ points O → ∀ e,
        Cut k T (restrictField O (h x)) (a 0) (a 1) e s₀ s₁ t₀ t₁

end IGBlueprint.Lib.N27_3Fin
