import IGBlueprint.Lib.N8_3Slices
import IGBlueprint.Lib.N6_1Word

/-!
# Node 8.3, S58: definitions

The centred inverse chart at time `t`, the image of a passive site measured from the driver, the
two bands around the passive images and the analytic test function of the maximum principle.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_3

open IGBlueprint InteractingSLE InteractingSLE.MartChar.RealFlow
open QuantumZipper (Hbar fwdMapInv)
open QuantumZipper.RS (shiftDrive)

/-- The inverse chart at time `t`, extended to the closed half plane. -/
def extQ (V : ℝ → ℝ) (t : ℝ) : ℂ → ℂ := extendFrom QuantumZipper.H (fwdMapInv V t)

/-- The image of the site `x` at time `t`, measured from the driver. -/
def edge (V : ℝ → ℝ) (x t : ℝ) : ℝ := rightImg V x t - V t

/-- The reflected driver. -/
def negV (V : ℝ → ℝ) : ℝ → ℝ := fun r => -V r

/-- The image of the tip of time `s` at time `t`, measured from the driver. -/
def incEdge (V : ℝ → ℝ) (s t : ℝ) : ℝ := edge (shiftDrive V s) 0 (t - s)

/-- `z` lies in one of the two bands of radius `a` around `p` and `m`. -/
def bands (a p m : ℝ) (z : ℂ) : Prop := ‖z - (p : ℂ)‖ ≤ a ∨ ‖z - (m : ℂ)‖ ≤ a

/-- Real points which the chart sends within `4 B` lie in the bands. -/
def exitBands (F : ℂ → ℂ) (B a p m : ℝ) : Prop := ∀ x : ℝ, ‖F x‖ ≤ 4 * B → bands a p m x

/-- The polynomial of the maximum principle. -/
def hPoly (B : ℝ) (z : ℂ) : ℂ := 9 * (B : ℂ) ^ 2 - z ^ 2 + 6 * (B : ℂ) * Complex.I * z

/-- The analytic majorant of a band. -/
def bump (a p : ℝ) (w : ℂ) : ℂ := ((a : ℂ) * Complex.I) / (w - (p : ℂ) + (a : ℂ) * Complex.I)

/-- The test function whose real part is nonpositive on the boundary. -/
def diff58 (F : ℂ → ℂ) (B a p m : ℝ) (w : ℂ) : ℂ :=
  hPoly B (F w) - 18 * (B : ℂ) ^ 2 * (bump a p w + bump a m w)

/-- The part of the half plane which the chart sends within `3 B`. -/
def inner58 (F : ℂ → ℂ) (B : ℝ) : Set ℂ := {w ∈ QuantumZipper.H | ‖F w‖ < 3 * B}

end IGBlueprint.Lib.N8_3
