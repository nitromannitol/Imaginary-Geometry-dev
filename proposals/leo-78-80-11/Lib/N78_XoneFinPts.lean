import IGBlueprint.Lib.N77_2FinCor
import IGBlueprint.Lib.N77_2FinDefs

/-!
# Later visits of the tip of the first curve (78.1, single tips): the parts

The second curve `B` is fixed; `a` is its lift, `b` the lift of the first curve `A` between `a` and `a + 2πi`. For almost every capacity `s` of `A`,
a later point of `b` a nonzero number of turns above or below the tip is on both walls. The parts:

* `CutStep` (one chordal curve, no lens and no capacity): given the curve up to a ball, a real point which is a function of this first part, and is not on
  it, is almost surely missed.
* `DetStep` (no probability): the traversals of the other lenses, and the traversal of the lens `l` up to a ball, determine the tip at capacity `s` if this
  tip comes before the ball is reached.
* `MeasStep`: the tip is jointly measurable in the curve and the capacity.
* `GeomStep` (no probability): a later pass which is not on both walls is on the boundary of one lens, and a rational ball separates it from the tip.

So nothing is asked about the clock itself: that it is adapted follows from `DetStep` by factorization of measurable maps.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N78_XoneFin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N77_2Fin

/-- The lift of the first curve between the lifts of the second. -/
def bl (B A : Curve) : Passage := relativeLift (heldLift' B) A

/-- The lenses between the lifts of the second curve. -/
def Lns (B : Curve) : Set Lens := {l | l.incident (heldLift' B) ((heldLift' B).translate 1) ∧ l.scaled}

/-- One lens for each component. -/
def Cover (B : Curve) (C : Set Lens) : Prop :=
  C ⊆ Lns B ∧ InjOn (fun l : Lens => l.dom) C ∧ ∀ U, IsComp ((heldLift' B).gapRegion ((heldLift' B).translate 1)) U → ∃ l ∈ C, points l.dom = U

/-- The change of clock from the capacity to the lift. -/
def Clk (B A : Curve) (c : ℝ ≃o ℝ) : Prop := ∀ t, (coordinateRay' A).η t = Complex.exp ((bl B A).pos (c t))

def clk (B A : Curve) : ℝ ≃o ℝ := Classical.epsilon (Clk B A)

/-- The almost sure clause of `pairComponents'`, with a change of clock. -/
def Good (B A : Curve) : Prop :=
  orderedLifts (heldLift' B) (bl B A) (B, A) ∧ (∀ l ∈ Lns B, l.crosses (bl B A).packedLine) ∧
    (∀ l j, l ∈ Lns B → j ∈ Lns B → (heldLift' B).packedLine.precedes l.exit j.entry → (bl B A).packedLine.precedes l.exit j.entry) ∧
      ∃ c, Clk B A c

/-- The traversal of a lens. -/
def trv (B : Curve) (l : Lens) (A : Curve) : Curve := l.traversal (bl B A).packedLine

/-- A closed ball with rational data. -/
def bal (d : ℚ × ℚ × ℚ) : Set Sph := pt '' closedBall ((d.1 : ℂ) + (d.2.1 : ℂ) * Complex.I) (d.2.2 : ℝ)

/-- The lifted tip at the capacity `s`. -/
def tip (B A : Curve) (s : ℝ) : ℂ := (bl B A).pos (clk B A s)

/-- The tip at the capacity `s` comes before the end of the traversal of `l` up to the ball. -/
def Bef (B : Curve) (l : Lens) (d : ℚ × ℚ × ℚ) (A : Curve) (s : ℝ) : Prop :=
  ∃ u, clk B A s ≤ u ∧ packed ((bl B A).pos u) = l.chart ((trv B l A).through (bal d)).finish

/-- The tip, if it comes before the ball. -/
def rd (B : Curve) (l : Lens) (d : ℚ × ℚ × ℚ) (A : Curve) (s : ℝ) : ℝ × ℂ := if Bef B l d A s then (1, tip B A s) else (0, 0)

/-- The coordinate in the lens of the point `k` turns above `w`. -/
def co (l : Lens) (k : ℤ) (w : ℂ) : ℝ := (value (InverseOn l.chart (closure half) (packed (w + k * (2 * π * Complex.I))))).re

/-- **Part: one chordal curve after it reached a ball.** -/
def CutStep : Prop := ∀ p : PairParameters, p.good → ∀ (d : ℚ × ℚ × ℚ) (Z : Curve → ℝ), Measurable Z →
  ∀ᵐ y ∂chordal p.q p.word, realPt (Z (y.through (bal d))) ∈ y.trace → realPt (Z (y.through (bal d))) ∈ (y.through (bal d)).trace

/-- **Part: what determines the tip.** -/
def DetStep : Prop := ∀ (B : Curve) (C : Set Lens), Cover B C → ∀ l ∈ C, ∀ (d : ℚ × ℚ × ℚ) (A A' : Curve), Good B A → Good B A' →
  (∀ j ∈ C, j ≠ l → trv B j A = trv B j A') → (trv B l A).through (bal d) = (trv B l A').through (bal d) →
    ∀ s, Bef B l d A s → Bef B l d A' s ∧ tip B A' s = tip B A s

/-- **Part: the tip is measurable.** -/
def MeasStep : Prop := ∀ p : PairParameters, p.good → ∀ (B : Curve) (M : Measure Curve), IsProbabilityMeasure M → pairComponents' p B M →
  ∀ l ∈ Lns B, ∀ d : ℚ × ℚ × ℚ, AEMeasurable (fun z : Curve × ℝ => rd B l d z.1 z.2) (M.prod volume)

/-- **Part: a later pass a number of turns away.** -/
def GeomStep : Prop := ∀ (B : Curve) (C : Set Lens), Cover B C → ∀ A, Good B A → ∀ s u : ℝ, s < u → ∀ k : ℤ, k ≠ 0 →
  tip B A u = tip B A s + k * (2 * π * Complex.I) →
    ¬(tip B A u ∈ range (heldLift' B).pos ∧ tip B A u - 2 * π * Complex.I ∈ range (heldLift' B).pos) →
      ∃ l ∈ C, ∃ (d : ℚ × ℚ × ℚ) (z : ℝ), Bef B l d A s ∧ l.chart (realPt z) = packed (tip B A u) ∧
        realPt z ∈ (trv B l A).trace ∧ realPt z ∉ ((trv B l A).through (bal d)).trace

end IGBlueprint.Lib.N78_XoneFin
