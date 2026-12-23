import IGBlueprint.Lib.N7_4FinT
import IGBlueprint.Lib.ExtWangWuLevelCut
import IGBlueprint.Lib.N8_2FinOlw
import IGBlueprint.Lib.N10_7FinRst

/-!
# Node 7.4: two lines from one point, cut at the exit of a small ball

`exT R a`: the time at which the stage `a` leaves the ball of radius `R`. `flk d a T`: the image of the
side `d` of the origin at the time `T`. `sw k d c v a T`: the word of the line launched from this image in
the field of the stage `a` of the word `v` at the time `T`, with the constant `c` added.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N7_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N17_2Chart (aff)

/-- The time at which the stage leaves the ball of radius `R`. -/
def exT (R : ℝ) (a : Stage) : ℝ≥0 := N10_6Fin.Tm (N10_7Fin.exitS R) a

/-- The image of the side `d` of the origin at the time `T`. -/
def flk (d : Side) (a : Stage) (T : ℝ≥0) : ℝ :=
  match d with
  | .right => InteractingSLE.WangWu.chartAR a.toDrive.realDriver T
  | .left => InteractingSLE.WangWu.chartAL a.toDrive.realDriver T

/-- The word of the line launched from the image of the side `d` of the origin. -/
def sw (k : ℝ) (d : Side) (c : ℝ) (v : Word) (a : Stage) (T : ℝ≥0) : Word :=
  wdOf k (fun y => (a.reword v T).heights k y + c) (flk d a T)

end IGBlueprint.Lib.N7_4Fin
