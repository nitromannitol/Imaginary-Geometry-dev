import Mathlib

/-!
# Words for piece P4 (text: proof of 6.3, `paper/parts/09-marks.tex`, "A packing estimate")

The cylinder `ℝ × ℝ/2πℤ` is read in the plane: a function on it is a function on `ℂ` with period `2πi`, and a measure on it is
the image of any measure on `ℂ` (for example one carried by `-π < y ≤ π`).
-/

set_option autoImplicit false
noncomputable section

open Set Metric
open scoped Real

namespace MoT.S06P4

/-- The part in the plane of the ball with center `z` and radius `s` of the cylinder: all points `w` of which some translate by a
multiple of `2πi` is at distance less than `s` from `z`. -/
def cylBall (z : ℂ) (s : ℝ) : Set ℂ := {w | ∃ n : ℤ, w + (n * (2 * π) : ℝ) * Complex.I ∈ ball z s}

/-- The closed band `1 ≤ x ≤ 2` (all `y`). -/
def cBand : Set ℂ := {z | z.re ∈ Icc (1 : ℝ) 2}

/-- The open band `1 < x < 2` (all `y`). -/
def oBand : Set ℂ := {z | z.re ∈ Ioo (1 : ℝ) 2}

end MoT.S06P4
