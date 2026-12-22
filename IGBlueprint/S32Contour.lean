import IGBlueprint.S32ContourData

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

/-- 32.2. Universality with respect to dense family is an order
of quantifiers in ContourVersion. -/
theorem n32_2 (k : ℝ) (hk : flowing k) :
    ContourVersion k (planeContour k) ∧
    ∀ᵐ c ∂contourLaw k, c.atArea ∧ c.centered := by
  sorry

end IGBlueprint
