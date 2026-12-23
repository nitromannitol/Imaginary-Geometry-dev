import IGBlueprint.S56CircleData

/-! The statement of node 56.4 as a proposition, for the files which the file of that node imports. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.Stm

/-- The statement of node 56.4. -/
abbrev n56_4 : Prop :=
  ∀ (K r μ : ℝ) (hK : narrow K)
    (hr : r ∈ Ioo (period (dual K)/2) (2*lam K)),
    lowCircle K (r/lam K-2) μ

end IGBlueprint.Lib.Stm
