import IGBlueprint.Lib.N78_MocDef
import IGBlueprint.Lib.N79_1CovPts
import IGBlueprint.Lib.N79_1PosInsCov

/-!
# Node 78.1, `ContMergeStep`: the open parts

`L` is the seed line, `X` the boundary line, `C = contLine` the continuation of `L` in the slit chart, `A = afterEnd X L` the rest of `X`. Both `A` and `C` are
curves from the end of `L` to the pole. Near each of its points, `A` is a piece of a disc ray of the field (at a point of the half-plane, `OnRay`) or of a boundary
line which starts at a rational point near by (at a real point, `OnLine`). Pieces of these two kinds do not branch, so `A = C` when `C` runs along such pieces too.

* `LandStep`: when `L` has merged with `X` and does not end at the pole, then the corner of `contLine` is the right one (`Goes`).
* `ShapeStep`: `C` is simple, from the end of `L` to the pole, in the closed half-plane.
* `BeginStep`: `A` and `C` begin together.
* `InnerStep`: `C` runs along disc rays at the points of the half-plane which are not on `L`.
* `RealStep`: `C` runs along boundary lines at the real points.
* `BankStep`: `A` and `C` do not separate at a contact with `L`.

`N78_Mom.contMergeStep_of` proves `ContMergeStep` from them.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Mom

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N78_Moc
open IGBlueprint.Lib.N79_1Pos (discRay)
open IGBlueprint.Lib.N79_1Cov (discOut)

/-- Rational data `(c, z, δ, η, ε)` of a disc ray in the half-plane. -/
def OkDisc (d : ℂ × ℂ × ℚ × ℚ × ℚ) : Prop :=
  ratPoint d.1 ∧ ratPoint d.2.1 ∧ d.2.1 ∈ ball d.1 (d.2.2.1 : ℝ) ∧ (d.2.2.1 : ℝ) < d.2.2.2.1 ∧ (d.2.2.2.1 : ℝ) < d.2.2.2.2 ∧
    closedBall d.1 (d.2.2.2.2 : ℝ) ⊆ H

/-- Near the time `s` the curve `C` is a piece of a disc ray of the field `h`, of angle 0. -/
def OnRay (q : ℝ) (h : HField) (C : Curve) (s : ℝ) : Prop :=
  ∃ d : ℂ × ℂ × ℚ × ℚ × ℚ, OkDisc d ∧ ∃ x y : ℝ, 0 ≤ x ∧ x < s ∧ s < y ∧ y ≤ 1 ∧
    (C.part x y).subarc (discRay q d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2 h)

/-- Near the time `s` the curve `C` is a piece of a boundary line of the field `h` from a rational point, stopped at its exit from a half disc. -/
def OnLine (q : ℝ) (w : Word) (h : HField) (C : Curve) (s : ℝ) : Prop :=
  ∃ (x' : ℚ) (r : ℝ), 0 < r ∧ ((N7_1H.stepsOf q w).word q x' 0).ready ∧ ∃ x y : ℝ, 0 ≤ x ∧ x < s ∧ s < y ∧ y ≤ 1 ∧
    (C.part x y).subarc (((N7_1H.stepsOf q w).line q x' 0 h).through (discOut x' r))

/-- A property of the field, for the word of the moving path and a seed: `P q w h L X C a`. -/
def Always (P : ℝ → Word → HField → Curve → Curve → Curve → Arrival → Prop) : Prop :=
  ∀ p : PairParameters, p.good → ∀ (j : Bool) (z : ℂ), z ∈ H → ∀ᵐ h ∂(movingWord p j).field p.q,
    P p.q (movingWord p j) h (seedCurve p.q (movingWord p j) z 0 h) (graphPath p.q (movingWord p j) h) (contLine p.q (movingWord p j) z h)
      (arr p.q (movingWord p j) z h)

/-- **Open.** A merged seed line which does not end at the pole lands with the index of a line which goes on, away from the origin. -/
def LandStep : Prop := Always fun _ _ _ L X _ a => Merged X L → L.finish ≠ pole → Goes a

/-- **Open.** The continuation is a simple curve from the end of the seed line to the pole. -/
def ShapeStep : Prop := Always fun _ _ _ L _ C a => Goes a → C.Simple ∧ C.run 0 = L.finish ∧ C.run 1 = pole ∧ C.trace ⊆ closure half

/-- **Open.** The rest of the boundary line and the continuation begin together. -/
def BeginStep : Prop := Always fun _ _ _ L X C a => Merged X L → Goes a →
  ∃ u ∈ Ioc (0 : ℝ) 1, ∃ v ∈ Ioc (0 : ℝ) 1, (afterEnd X L).run '' Icc 0 u = C.run '' Icc 0 v

/-- **Open.** The continuation runs along disc rays off the seed line. -/
def InnerStep : Prop := Always fun q _ h L _ C a => Goes a → ∀ s ∈ Ioo (0 : ℝ) 1, C.run s ∈ half → C.run s ∉ L.trace → OnRay q h C s

/-- **Open.** The continuation runs along boundary lines at its contacts with the real line. -/
def RealStep : Prop := Always fun q w h _ _ C a => Goes a → ∀ s ∈ Ioo (0 : ℝ) 1, ∀ y : ℝ, C.run s = realPt y → OnLine q w h C s

/-- **Open.** The rest of the boundary line and the continuation, equal up to a contact with the seed line in the half-plane, go on together. -/
def BankStep : Prop := Always fun _ _ _ L X C a => Merged X L → Goes a → ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1,
  (afterEnd X L).run s = C.run t → (afterEnd X L).run '' Icc 0 s = C.run '' Icc 0 t → C.run t ∈ half → C.run t ∈ L.trace →
    ∃ u ∈ Ioc s 1, ∃ v ∈ Ioc t 1, (afterEnd X L).run '' Icc s u = C.run '' Icc t v

end IGBlueprint.Lib.N78_Mom
