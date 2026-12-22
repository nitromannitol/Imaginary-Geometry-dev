import IGBlueprint.Lib.N28_2P3Goal

/-! The first return of a stopped ray to its past: the stop of the assembly of the conical landing. -/

set_option autoImplicit false
noncomputable section

open Set
open IGBlueprint IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N28_2FinPer IGBlueprint.Lib.N28_2P2

namespace IGBlueprint.Lib.N28_2P3

/-- The times after `q'` at which the ray is in its past at `q` or outside the window. -/
def retS (V : Window) (q q' : ℚ) (e : PlaneRay) : Set ℝ :=
  {t | (q' : ℝ) ≤ t ∧ (e.η t ∈ e.trace q ∨ e.η t ∉ points V)}

/-- The first return after `q'` to the past at `q`, or the exit from the window. -/
def ret (V : Window) (q q' : ℚ) (e : PlaneRay) : ℝ := min (sInf (retS V q q' e)) (e.exitTime V)

end IGBlueprint.Lib.N28_2P3
