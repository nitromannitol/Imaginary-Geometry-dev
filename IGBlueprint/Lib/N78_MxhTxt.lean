import IGBlueprint.Lib.N78_MxhPsi
import IGBlueprint.Lib.N78_MxhTai
import IGBlueprint.Lib.N78_MufGte
import IGBlueprint.Lib.N78_MufTal
import IGBlueprint.Lib.N78_MufMid
import IGBlueprint.Lib.N78_MhgScl

/-!
# Node 78.1, `ChamberStep`: the good pairs and the three plane steps

`Gd p s j x`: what is used of a pair; it holds almost surely (`N78_MxhAes`). `Cut`: a cut of the pair with its crossing and its last chamber, as in `ChamberStep`.
`sig`, `wrd`: the chart and the word of `famLaw` (the identity and the word of the moving path; in the lens of the tip the chart and the word of the slit).
`Fit`: the chamber `D` of the strip is, after a dilation `c` of its chart, the lens `n` (or the rest of the lens after the tip) of the held path in the plane.

* `FitStep`: every complete chamber fits to a lens, different chambers to different lenses, and these lenses are between the tip and the last chamber.
* `MarkStep`: in the lens of the tip, the marks of the slit are the nearest base points.
* `PieceStep`: the piece of the crossing is the chord of the lens, read in the chamber, for every good pair with the same held path and the same stub.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mxh
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.E3
open IGBlueprint.Lib.N78_Mok (full)
open IGBlueprint.Lib.N78_Muf
open IGBlueprint.Lib.StrongMarkov (GoodSt wordM segChart segWord)

attribute [-instance] IGBlueprint.curveTopology

/-- What is used of a chord of the word `w`. -/
structure Crd (w : Word) (c : Curve) : Prop where
  sees : Sees c
  stage : ∃ a ∈ GoodSt, a ∈ wordM w ∧ (∀ t : ℝ≥0, (a.reword w t).ready) ∧ a.path = c

/-- What is used of a pair with the held path `j`, for the stub at the level `s`. -/
structure Gd (p : PairParameters) (s : ℝ) (j : Bool) (x : DirectedPair) : Prop where
  first : x.1 ∈ properCurves
  second : x.2 ∈ properCurves
  lifts : orderedLifts (liftA x) (liftB x) x
  tip : singleTip x.1 s
  off : (orderedPrefix x.1 s).finish ∉ x.2.trace
  safe : Safe x.1 ∧ Safe x.2
  whole : Whole (pr x j)
  moves : Moves (pr x j) (pr x (!j))
  doub : ∀ m ∈ lensIdx (pr x j), N78_SexFin.Double (pr x j) (lensGate (pr x j) m)
  chord : ∀ n ∈ lensIdx (pr x j), Crd (movingWord p j) (lensPart (pr x j) (lensAt (pr x j) n) (pr x (!j)))

/-- A cut of the pair with its crossing `B` and its last chamber `D₀`, entered at the gate of the lens `m`. -/
structure Cut (p : PairParameters) (s : ℝ) (j : Bool) (m : ℕ) (x : DirectedPair) (I : AnnularCut) (B : DirectedPair) (D₀ : Chamber) : Prop where
  stub : I.stub = orderedPrefix x.1 s
  time : I.time = s
  marked : I.marked
  sep : I.separated
  mark : I.stubMark
  cross : crossProp I x B
  held : CutHeld p j (I, pr B j)
  lens : m ∈ lensIdx (pr x j)
  last : D₀ ∈ I.disks (pr B j) (!j)
  edge : (closure D₀.U ∩ I.oneEdge).Nonempty
  gate : I.logPoint (value D₀.enter) = lensGate (pr x j) m

/-- The chart of `famLaw`. -/
def sig (A : Curve) (j : Bool) (S : Curve) (n : ℕ) (B : Curve) : SphereMap := if j = true ∧ TipIn A n S then segChart (headT A n S B) else id

/-- The word of `famLaw`. -/
def wrd (p : PairParameters) (A : Curve) (j : Bool) (S : Curve) (n : ℕ) (B : Curve) : Word :=
  if j = true ∧ TipIn A n S then segWord p.swap.word (headT A n S B) else movingWord p j

/-- **The chamber `D` is the lens `n`.** -/
structure Fit (s : ℝ) (j : Bool) (m : ℕ) (x : DirectedPair) (I : AnnularCut) (D : Chamber) (n : ℕ) (c : ℝ) : Prop where
  mid : n ∈ Mid (pr x j) m j (orderedPrefix x.1 s)
  pos : 0 < c
  tip : j = true → (TipIn (pr x j) n (orderedPrefix x.1 s) ↔ D.enter = I.start false)
  read : ∀ z ∈ closure half, I.logPoint (value (D.chart (dilation c z))) =
    expPacked ((lensAt (pr x j) n).chart (sig (pr x j) j (orderedPrefix x.1 s) n (pr x (!j)) z))

/-- **Open** (plane). Every complete chamber is one of the lenses. -/
def FitStep : Prop := ∀ (p : PairParameters) (s : ℝ) (j : Bool) (m : ℕ) (x : DirectedPair) (I : AnnularCut) (B : DirectedPair) (D₀ : Chamber),
  p.good → Gd p s j x → Cut p s j m x I B D₀ →
    ∃ n : full I (pr B j) (!j) → ℕ, Function.Injective n ∧ ∀ D, ∃ c, Fit s j m x I D.1 (n D) c

/-- The place of the first mark of a word. -/
def mks (w : Word) (σ : Side) : ℝ := ((w.atSide σ).headD (0, 0)).1

/-- **Open** (plane). The marks of the slit are at the nearest base points. -/
def MarkStep : Prop := ∀ (p : PairParameters) (s : ℝ) (m : ℕ) (x : DirectedPair) (I : AnnularCut) (B : DirectedPair) (D₀ D : Chamber) (n : ℕ) (c : ℝ),
  p.good → Gd p s true x → Cut p s true m x I B D₀ → D ∈ full I B.2 false → Fit s true m x I D n c → D.enter = I.start false →
    ∀ σ : Side, D.chart (dilation c (realPt (mks (segWord p.swap.word (headT x.2 n (orderedPrefix x.1 s) x.1)) σ))) =
      pt ((I.nearestBase B.2 σ : ℂ) * Complex.I)

/-- **Open** (plane). The piece of the crossing is the chord of the lens. -/
def PieceStep : Prop := ∀ (p : PairParameters) (s : ℝ) (j : Bool) (m : ℕ) (x y : DirectedPair) (I : AnnularCut) (B B' : DirectedPair) (D₀ D : Chamber) (n : ℕ) (c : ℝ),
  p.good → Gd p s j x → Cut p s j m x I B D₀ → D ∈ full I (pr B j) (!j) → Fit s j m x I D n c →
    Gd p s j y → pr y j = pr x j → orderedPrefix y.1 s = orderedPrefix x.1 s → crossProp I y B' → pr B' j = pr B j →
      ∃ e : Curve, Sees e ∧ fam (pr x j) j (orderedPrefix x.1 s) n (pr y (!j)) = e.map (sig (pr x j) j (orderedPrefix x.1 s) n (pr x (!j))) ∧
        D.piece (pr B' (!j)) = e.map (D.chart ∘ dilation c)

end IGBlueprint.Lib.N78_Mxh
