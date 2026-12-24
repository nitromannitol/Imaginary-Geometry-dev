import IGBlueprint.Lib.N78_MomTxt

/-!
# Node 78.1, `BeginStep`: the open parts

`L` is the seed line, `X` the boundary line, `C = contLine`, `A = afterEnd X L`, `x` the real end point of `L`. Both `A` and `C` begin at `x`. They begin together
because lines of the field from rational points `y` next to `x`, on the side away from the origin, run into both of them as near to `x` as one likes, and lines
with a common arc go on together.

* `CatchLineStep`: there are such lines which run into `A` near `x`;
* `CatchContStep`: all lines from points near `x` run into `C` near `x`;
* `LeaveStep`: `C` leaves the seed line at once.

`N78_Mld.beginStep_of` proves `BeginStep` from them and from `ShapeStep`, `InnerStep`, `RealStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N78_Mld

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N78_Moc IGBlueprint.Lib.N78_Mom

/-- The boundary line from the rational point `y` has a common arc with `Y`, and up to the end of this arc it is in the ball of radius `ε` around `x`. -/
def Catches (q : ℝ) (w : Word) (h : HField) (Y : Curve) (x ε : ℝ) (y : ℚ) : Prop :=
  ((N7_1H.stepsOf q w).word q y 0).ready ∧ ∃ a b c d : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ 0 ≤ c ∧ c < d ∧ d ≤ 1 ∧
    ((N7_1H.stepsOf q w).line q y 0 h).run a = Y.run c ∧ ((N7_1H.stepsOf q w).line q y 0 h).run '' Icc a b = Y.run '' Icc c d ∧
    ((N7_1H.stepsOf q w).line q y 0 h).run '' Icc 0 b ⊆ pt '' ball (x : ℂ) ε

/-- **Open.** As near as one likes to the end of the merged seed line, on the side away from the origin, there are rational points whose lines run into the rest of the
boundary line near by. -/
def CatchLineStep : Prop := Always fun q w h L X _ a => Merged X L → Goes a →
  ∀ ε : ℝ, 0 < ε → ∃ y : ℚ, 0 < a.x * (y - a.x) ∧ |y - a.x| < ε ∧ Catches q w h (afterEnd X L) a.x ε y

/-- **Open.** The lines from all rational points near the end of the seed line, on the side away from the origin, run into the continuation near by. -/
def CatchContStep : Prop := Always fun q w h _ _ C a => Goes a →
  ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ y : ℚ, 0 < a.x * (y - a.x) → |y - a.x| < η → Catches q w h C a.x ε y

/-- **Open.** The continuation is off the seed line for a short time after its start. -/
def LeaveStep : Prop := Always fun _ _ _ L _ C a => Goes a → ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ s ∈ Ioc 0 δ, C.run s ∉ L.trace

end IGBlueprint.Lib.N78_Mld
