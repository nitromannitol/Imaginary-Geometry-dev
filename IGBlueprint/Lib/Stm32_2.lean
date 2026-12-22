import IGBlueprint.S32ContourData

/-! The statement of node 32.2 as a proposition, for the files which the file of that node imports. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.Stm

/-- The statement of node 32.2. -/
abbrev n32_2 : Prop :=
  ∀ (k : ℝ) (hk : flowing k),
    ContourVersion k (planeContour k) ∧
    ∀ᵐ c ∂contourLaw k, c.atArea ∧ c.centered

end IGBlueprint.Lib.Stm
