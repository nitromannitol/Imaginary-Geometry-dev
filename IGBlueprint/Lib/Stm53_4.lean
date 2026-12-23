import IGBlueprint.S53DualData
import IGBlueprint.S46Strip

/-! The statement of node 53.4 as a proposition, for the files which the file of that node imports. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.Stm

/-- The statement of node 53.4. -/
abbrev n53_4 : Prop :=
  ∀ (K : ℝ) (p : Seed) (hK : narrow K) (hp : p.sector K),
    occupiedLow K p ∧ inwardGraph K p (lowStrip K p) ∧
    conicalTraceLaw K p (lowStrip K p)

end IGBlueprint.Lib.Stm
