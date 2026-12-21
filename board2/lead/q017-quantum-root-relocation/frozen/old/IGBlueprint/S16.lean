import IGBlueprint.Derivatives

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- 16.1. Rule out every deterministic finite placement and list,
including lists with possible threshold. The chart exchange is -1/z. -/
theorem n16_1 (K a b : ℝ) (hK : narrow K) (ha : -2 < a) (hb : -2 < b)
    (h : min a b < crit K) :
    ∀ w : Word, w.ordered → reverseLaw (adjLaw K a b) ≠ chordal K w := by
  sorry

/-- 16.2. The obstruction holds also in the anticonformal convention. -/
theorem n16_2 :
    -2 < (-3/2 : ℝ) ∧ (-3/2 : ℝ) < crit 6 ∧ crit 6 = -1 ∧
    ∀ w : Word, w.ordered →
      reverseLaw (adjLaw 6 (-3/2) 0) ≠ chordal 6 w ∧
      inChart antiExchange ((adjLaw 6 (-3/2) 0).map Curve.rev) ≠ chordal 6 w := by
  sorry

end IGBlueprint
