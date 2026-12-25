import Mathlib

/-! The set used in the statement of the sewing lemma of node 76.4. -/

set_option autoImplicit false
noncomputable section

open Set Metric Complex
open scoped Real

namespace IGBlueprint.PrintedIV.Sew

/-- The points about which the image of the unit circle winds once. -/
def inside (phi : ℂ → ℂ) : Set ℂ :=
  {u | u ∉ phi '' sphere 0 1 ∧
    circleIntegral (fun z => deriv phi z / (phi z - u)) 0 1 = 2 * π * I}

end IGBlueprint.PrintedIV.Sew
