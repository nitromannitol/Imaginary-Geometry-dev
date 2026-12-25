import IGBlueprint.Lib.N25_6WindowReadMeas

/-! # Definitions and lemmas for `Item11` -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT

/-- The upper half of the unit disk, and the disk slit along `[0, 1)`. -/
def halfDisk : Window := win {z : ℂ | ‖z‖ < 1 ∧ 0 < z.im}
def slitDisk : Window := win {z : ℂ | ‖z‖ < 1 ∧ ¬ (0 ≤ z.re ∧ z.im = 0)}

end MoT
