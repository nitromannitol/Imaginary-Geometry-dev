import IGBlueprint.S27OrderData
import IGBlueprint.GateLines

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

/-- 27.4. All data of the comparison are fixed in an opening fiber.
Any countable set of closed tests can be specified in that fiber. -/
theorem n27_4 (k : ℝ) (e : Side) (g : GatePair) (hk : flowing k) (hg : g.ordered k e) :
    g.sideGraph k e ∧
    ∀ K : ℕ → Set ℂ, (∀ i, IsClosed (K i)) →
      ∀ᵐ h ∂g.steps.law, (g.first k h).gateOrder (g.second k h) k e (g.height k) K := by
  sorry

end IGBlueprint
