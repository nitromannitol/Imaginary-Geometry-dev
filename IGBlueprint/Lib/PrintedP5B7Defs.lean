import IGBlueprint.Lib.PrintedP5HeightDefs

/-!
# IG IV, Theorem 1.7, part B: the size at which a height is read

A line can end before a fixed size, and no integer is attached to a size which is not reached. So a height is read at
the first size `1 / (j + 1)`, at most `q`, which the line reaches.
-/

set_option autoImplicit false
noncomputable section

open scoped Classical

namespace IGBlueprint.PrintedP5

open IGBlueprint

/-- The first size `1 / (j + 1)`, at most `q`, which the line reaches; `1` if there is none. -/
def refSize (a : OffRay) (q : ℝ) : ℝ :=
  1 / ((sInf {j : ℕ | 1 / ((j : ℝ) + 1) ≤ q ∧ ∃ t : ℝ, 0 ≤ t ∧ a.size t = 1 / ((j : ℝ) + 1)} : ℕ) + 1)

end IGBlueprint.PrintedP5
