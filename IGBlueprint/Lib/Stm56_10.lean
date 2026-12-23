import IGBlueprint.S56OrdinaryData

/-! The statement of node 56.10 as a proposition, for the files which the file of that node imports. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.Stm

/-- The statement of node 56.10. -/
abbrev n56_10 : Prop :=
  ∀ (w v : ℝ) (hv : sidedStart v),
    sourceMax 3 (lam 3/2) = 3 ∧ twoPeaks 3 (-3/2) w v 2 ∧
    bankJ 5 (-4/3) = 4 ∧ intrinsicMax 5 = 2 ∧ twoPeaks 5 (-4/3) w v 3

end IGBlueprint.Lib.Stm
