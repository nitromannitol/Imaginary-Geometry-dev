import IGBlueprint.S37TwoData

/-! The statement of node 37.1 as a proposition, for the files which the file of that node imports. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.Stm

/-- The statement of node 37.1. -/
abbrev n37_1 : Prop :=
  ∀ (p : Seed) (U : Window) (m : ℂ → ℝ) (hk : flowing p.q)
    (hp : p.good) (hu : properData U m),
    ∀ᵐ x ∂maximal p U m, Ray.escapes U 0 x.1

end IGBlueprint.Lib.Stm
