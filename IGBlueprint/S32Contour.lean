import IGBlueprint.S32ContourData
import IGBlueprint.Lib.N32_2Closed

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
  exact Lib.N32_2Fin.n32_2 k hk

end IGBlueprint
