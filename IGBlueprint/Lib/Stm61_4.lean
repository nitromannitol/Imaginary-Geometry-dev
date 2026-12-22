import IGBlueprint.S61JumpData

/-! The statement of node 61.4 as a proposition, for the files which the file of that node imports. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.Stm

/-- The statement of node 61.4. -/
abbrev n61_4 : Prop :=
  ∀ (K : ℝ) (w : Word) (L : Set Candidate) (hK : narrow K)
    (hw : w.branching K) (hc : L.Countable) (hl : ∀ c ∈ L, c.valid K w),
    ∀ᵐ g ∂w.field K, ∀ c ∈ L, c.available K w g →
      nullPinches (c.originalArm K w g)

end IGBlueprint.Lib.Stm
