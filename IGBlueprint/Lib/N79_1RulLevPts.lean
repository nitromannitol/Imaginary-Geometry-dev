import IGBlueprint.Lib.N79_1RulPts
import IGBlueprint.S26Reflection

/-!
# Node 79.1, `LevelStep`: the parts

In a disk `D` of the held line the mean of the field is harmonic, with known limits on the walls. The wall of `D` on each side of the moving
line consists of a piece of the inner edge, a piece of the held line (or of its next copy) and a piece of the outer edge.

* `WallStep` (plane geometry): the walls in this order, and one choice of the turn of the chart which fits both walls.
* `RailStep` (probability, for each held line): the limit on the held line, for the turn which fits.
* `EdgeStep` (probability): the limits on the two edges.
* `GrowStep` (probability): the mean grows at most like a logarithm.
The assembly is in `N79_1RulLevAna`, `N79_1RulLevWrd`, `N79_1RulLevTop`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Rul

open IGBlueprint

/-- What is added to the field: the second line is a line of the field raised by `d`. -/
def lift (p : PairParameters) (second : Bool) : ℝ := if second then p.d else 0

/-- The lift of the held line which bounds the gap on the side `e` of the moving line. -/
def rail (I : AnnularCut) (A : Curve) (second : Bool) (e : Side) : ℝ → ℂ :=
  let a := I.extendedLine A
  if second then e.select (a.translate 1).pos a.pos else e.select a.pos (a.translate (-1)).pos

/-- The height of the field of the moving line on the held line, in a chart whose turn fits. -/
def railHeight (p : PairParameters) (second : Bool) (e : Side) : ℝ :=
  if second then e.select (lam p.q - p.r + p.d) (-lam p.q + p.d) else e.select (lam p.q - p.d) (p.r - p.d - lam p.q)

/-- The heights of the inner edge between the start of the moving line and the held line. -/
def baseRange (I : AnnularCut) (second : Bool) (e : Side) : Set ℝ :=
  if second then e.select (Ioo I.force (I.driver + fullTurn)) (Ioo I.driver I.force)
  else e.select (Ioo I.driver I.force) (Ioo (I.force - fullTurn) I.driver)

/-- Near `x` the wall runs along the held line, without its two ends and off the outer edge. -/
def RailAt (I : AnnularCut) (A : Curve) (second : Bool) (D : Chamber) (e : Side) (x : ℝ) : Prop :=
  ∀ᶠ y in 𝓝 x, D.chart (realPt y) ∉ I.oneEdge ∧ ∃ s ∈ Ioo (0 : ℝ) 1, D.chart (realPt y) = pt (rail I A second e s)

/-- Near `x` the wall runs along the inner edge, and `x` is at the height `y`. -/
def BaseAt (I : AnnularCut) (D : Chamber) (x y : ℝ) : Prop :=
  D.chart (realPt x) = pt (y * Complex.I) ∧ ∀ᶠ t in 𝓝 x, D.chart (realPt t) ∈ I.base

/-- Near `x` the wall runs along the outer edge, and `x` is at the height `y`. -/
def EdgeAt (I : AnnularCut) (D : Chamber) (x y : ℝ) : Prop :=
  D.chart (realPt x) = pt ((I.modulus : ℂ) + y * Complex.I) ∧ ∀ᶠ t in 𝓝 x, D.chart (realPt t) ∈ I.oneEdge

/-- The argument `a` of the derivative of the chart fits the two walls. `T` is the argument of the divided differences, and `a` is its value
on the diagonal. On each wall the secants of the line have the argument of the secants in the chart, turned by `π` on the left. -/
def Fits (I : AnnularCut) (A : Curve) (second : Bool) (D : Chamber) (T : ℂ → ℂ → ℝ) (a : ℂ → ℝ) : Prop :=
  PairLift (closure H) (localCoord D.chart) T ∧
  (∀ z ∈ H, Tendsto (Function.uncurry T) (𝓝[{w | w.1 ≠ w.2}] (z,z)) (𝓝 (a z))) ∧
  ∀ e : Side, ∀ x ∈ e.ray, ∀ y ∈ e.ray, |x| < |y| → ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1,
    D.chart (realPt x) = pt (rail I A second e s) → D.chart (realPt y) = pt (rail I A second e t) →
      s < t ∧ logSecants univ (rail I A second e) s t = T x y + e.select π 0

/-- The place of the contact nearest to the start of the first line, as a distance from 0 in the chart. -/
def nearest (I : AnnularCut) (A : Curve) (D : Chamber) (e : Side) : ℝ :=
  e.sign * (value (InverseOn D.chart (closure half) (pt (I.nearestBase A e * Complex.I)))).re

/-- The disk is the first one of the first line. -/
def IsFirst (I : AnnularCut) (second : Bool) (D : Chamber) : Prop := second = false ∧ D.enter = I.start false

/-- The walls of `D`: inner edge, held line, outer edge, in this order from 0 on, with finitely many places `E` left out. On the edges the
chart runs down along the inner one, and up along the outer one, with the turn as if the pole were on the far side. The disk is embedded in
the annulus. -/
def Walls (I : AnnularCut) (A : Curve) (second : Bool) (D : Chamber) (a : ℂ → ℝ) : Prop :=
  InjOn (fun z => localCoord (I.logPoint ∘ value) (localCoord D.chart z)) H ∧
  pole ∉ closure D.U ∧ D.enter ∉ I.oneEdge ∧ (IsFirst I second D → ∀ e, 0 ≤ nearest I A D e) ∧
  (∀ e : Side, ∀ x ∈ e.ray, D.chart (realPt x) ∈ I.oneEdge → x ∈ closure {t ∈ e.ray | ∃ y, EdgeAt I D t y}) ∧
  ∃ E : Finset ℝ, ∀ e : Side, ∀ x ∈ e.ray, x ∉ E →
    (RailAt I A second D e x ∧ (IsFirst I second D → nearest I A D e < |x|)) ∨
    (∃ y ∈ baseRange I second e, BaseAt I D x y ∧ Tendsto a (𝓝[H] (x : ℂ)) (𝓝 (-(π/2))) ∧
      (second = false → IsFirst I second D ∧ |x| < nearest I A D e)) ∨
    ∃ y, EdgeAt I D x y ∧ Tendsto a (𝓝[H] (x : ℂ)) (𝓝 (e.select (-(3*π/2)) (π/2))) ∧
      (IsFirst I second D → nearest I A D e < |x|)

/-- `m` is the mean of the field read in `D` with the argument `a`. -/
def IsMean (p : PairParameters) (I : AnnularCut) (second : Bool) (P : Measure (Fld I.window)) (D : Chamber) (a m : ℂ → ℝ) : Prop :=
  Lift H (localCoord D.chart) a ∧ Harmonic H m ∧ HasLawOn P (readDisk p I second D a) (gffLaw hWin m)

/-! ### The open parts -/

/-- Plane geometry of the held line and its next copy: the walls of each disk, and one number of turns which fits both walls. -/
def WallStep : Prop := InAll fun p I second => ∀ᵐ h ∂onHeld p I second, let A := held second (I.experiment p h)
  ∀ D ∈ I.disks A second, ∀ a : ℂ → ℝ, Lift H (localCoord D.chart) a →
    ∃ (k : ℤ) (T : ℂ → ℂ → ℝ), Fits I A second D T (fun z => a z + fullTurn*k) ∧ Walls I A second D (fun z => a z + fullTurn*k)

/-- On the held line the mean has the height of the side of a flow line, for a turn which fits. `second` tells which line is held. -/
def RailStepOf (second : Bool) : Prop := ∀ p : PairParameters, p.good → (∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p) →
  ∀ I : AnnularCut, I.marked → I.separated → I.outer.matched p → ∀ K, Version p I second K →
    ∀ᵐ A ∂(onHeld p I second).map (fun h => held second (I.experiment p h)),
      ∀ D ∈ I.disks A second, ∀ (a m : ℂ → ℝ) (T : ℂ → ℂ → ℝ), IsMean p I second (K A) D a m → Fits I A second D T a →
        ∀ e : Side, ∀ x ∈ e.ray, RailAt I A second D e x → Tendsto m (𝓝[H] (x : ℂ)) (𝓝 (railHeight p second e))

/-- On the two edges the held line does not change the mean: the limit is the old datum, corrected by the turn of the chart. -/
def EdgeStep : Prop := InAll fun p I second => ∀ K, Version p I second K →
  ∀ᵐ A ∂(onHeld p I second).map (fun h => held second (I.experiment p h)),
    ∀ D ∈ I.disks A second, ∀ a m : ℂ → ℝ, IsMean p I second (K A) D a m → ∀ x y : ℝ, x ≠ 0 →
      (BaseAt I D x y → (∀ j : ℤ, y ≠ I.driver + fullTurn*j ∧ y ≠ I.force + fullTurn*j) →
        Tendsto (fun z => m z + chi p.q * a z) (𝓝[H] (x : ℂ)) (𝓝 (I.leftHeight p y + lift p second))) ∧
      (EdgeAt I D x y → y - fullTurn*(⌊y/fullTurn⌋ : ℤ) ∉ I.rightBank.changes →
        Tendsto (fun z => m z + chi p.q * a z) (𝓝[H] (x : ℂ)) (𝓝 (I.rightHeight p y + lift p second)))

/-- The mean grows at most like the logarithm of the distance to the boundary, also at infinity. -/
def GrowStep : Prop := InAll fun p I second => ∀ K, Version p I second K →
  ∀ᵐ A ∂(onHeld p I second).map (fun h => held second (I.experiment p h)),
    ∀ D ∈ I.disks A second, ∀ a m : ℂ → ℝ, IsMean p I second (K A) D a m →
      ∀ r : ℝ, chartBound m r ∧ chartBound (fun z => m (-z⁻¹)) r

end IGBlueprint.Lib.N79_1Rul
