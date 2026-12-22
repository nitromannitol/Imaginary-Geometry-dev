import IGBlueprint.S55LevelsData

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- 55.1. The period inequality is strict here. A threshold
which happens to be integral is counted by the same ceiling. -/
theorem n55_1 (K ρ μ : ℝ) (hK : 4 < K) (hr : crit K < ρ) :
    counterSpectrum K ρ μ := by
  sorry

end IGBlueprint
