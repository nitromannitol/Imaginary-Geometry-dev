import IGBlueprint.S29OffData
import IGBlueprint.RegularStarts

/-! The statement of node 29.13 as a proposition, for the files which the file of that node imports. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.Stm

/-- The statement of node 29.13. -/
abbrev n29_13 : Prop :=
  ∀ (k α : ℝ) (hk : flowing k) (ha : -chi k < α),
    ∀ (β : ℝ) (b : Background) (u : ℂ) (v : ℝ),
      let p := Seed.flow k α β
      b.fits p → 0 ∈ points b.U → Complex.exp u ∈ points b.U →
        ∀ᵐ h ∂b.law,
          (offGraph b p u v h).passage.selfCrossings.encard ≤ (crossingBound k α : ℕ∞)

end IGBlueprint.Lib.Stm
