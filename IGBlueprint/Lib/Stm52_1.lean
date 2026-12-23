import IGBlueprint.S52DimensionData

/-! The statement of node 52.1 as a proposition, for the files which the file of that node imports. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.Stm

/-- The statement of node 52.1. -/
abbrev n52_1 : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (p : Seed) (P : Measure Ω)
    (θ : Fin 2 → ℝ) (h : Ω → PlaneField) (γ : Ω → Fin 2 → Ray)
    (hp : p.good) (hk : p.q < 4) (hg : conicPair p P θ h γ),
    ∀ᵐ x ∂P, ∀ i j : ℤ, θ 0*p.σ+i*p.r < θ 1*p.σ+j*p.r →
      dimensionLaw p.q (sheets p (θ 0) (γ x 0) i) (sheets p (θ 1) (γ x 1) j)

end IGBlueprint.Lib.Stm
