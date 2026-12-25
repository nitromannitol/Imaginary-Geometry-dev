import IGBlueprint.Arrivals
import IGBlueprint.Boundary
import IGBlueprint.GateLines
import IGBlueprint.HalfRays
import IGBlueprint.S05
import IGBlueprint.S29Off
import IGBlueprint.S29Three
import IGBlueprint.Lib.ExtMillerWuGi
import IGBlueprint.Lib.ExtMillerWuLoc
import IGBlueprint.Lib.ExtMillerWuBd
import IGBlueprint.Lib.N15_6
import IGBlueprint.Lib.N22_1FiberUniqueRead
import IGBlueprint.Lib.N27_3FinSamp
import IGBlueprint.Lib.N27_4FinOrder
import IGBlueprint.Lib.PrintedP4CoverHolds
import IGBlueprint.Lib.PrintedP4K5Mixed
import IGBlueprint.Lib.PrintedP8b
import IGBlueprint.Lib.PrintedR4AHalfHits
import IGBlueprint.Lib.PrintedR4AHalfLocal

/-!
# Half discs at real points: the definitions

The field with a singularity, seen from the singular point, and what it means that a path is trapped at a point.
`mirrorPart` and `mirrorMean` repeat the definitions of `PrintedR4A`. Then the lines of the field with constant
boundary data, and the room which a boundary line cuts off at a real point.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Classical NNReal ENNReal Real ComplexConjugate

namespace IGBlueprint.PrintedIV.HalfDisc

/-- As `PrintedIV.mirrorPart`. -/
def mirrorPart (α β : ℝ) (z w : ℂ) : ℝ :=
  -α * (w - conj z).arg + β * Real.log ‖w - conj z‖

/-- As `PrintedIV.mirrorMean`. -/
def mirrorMean (b : Steps) (α β : ℝ) (z : ℂ) : ℂ → ℝ := fun w => b.mean w + mirrorPart α β z w

/-- The regular field, seen from the singular point `z`. -/
def moved (b : Steps) (α β : ℝ) (z : ℂ) : Background :=
  .proper (around hWin z) (fun w => mirrorMean b α β z (w + z))

/-- A path which has been very near `p` stays near `p` from then on. So it converges to `p` or keeps a
positive distance from `p`. -/
def Trapped (a : ℝ → ℂ) (p : ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t : ℝ, 0 ≤ s → s ≤ t → a s ∈ ball p δ → a t ∈ ball p ε

/-! ## The lines -/

/-- The angle, on the principal branch, of a line of angle `θ` which starts with the logarithm `u`. -/
def branchAngle (k α θ : ℝ) (u : ℂ) : ℝ := θ - α * (u.im - (Complex.exp u).arg) / chi k

/-- The line of angle `φ` from the inner point `q` of the field `g` with boundary data `c`. -/
def innerLine (k c φ : ℝ) (q : ℂ) (g : HField) : Passage :=
  Passage.ray hWin q (halfRay k φ (flat c) q g) k φ

/-- The part up to the time `t` of the line of angle `θ'` from the real point `x`, as a set of complex numbers. -/
def wall (k c θ' x t : ℝ) (g : HField) : Set ℂ :=
  {w | pt w ∈ ((flat c).line k x θ' g).run '' Icc 0 t}

/-- The points of the half-plane off `E` whose component in the half-plane off `E` comes up to `p`. -/
def room (E : Set ℂ) (p : ℝ) : Set ℂ :=
  {w ∈ points hWin \ E | (p : ℂ) ∈ closure (connectedComponentIn (points hWin \ E) w)}

end IGBlueprint.PrintedIV.HalfDisc
