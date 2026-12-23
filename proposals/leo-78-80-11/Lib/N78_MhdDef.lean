import IGBlueprint.Lib.N78_1FinWrdB
import IGBlueprint.Lib.N78_KmvWrd

/-! Node 78.1, `means_exist`: the words of the held mean (w3), copied word for word with names and name space unchanged from
`IGBlueprint/QScratch/PiecesGlue.lean`, `HeldMean.lean`, `FlowMean.lean`, `MeansFlowRoot.lean` (commit 4cd8a48a). Definitions only. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

/-- A crossing path (strip coordinates) as a set in the region: its image under the covering `logPoint`. -/
def inRegion (I : AnnularCut) (A : Curve) : Set Sph := (fun s => I.logPoint (value s)) '' A.trace

/-- The region cut by both crossings. -/
def pairDomain (w : AnnularCut × DirectedPair) : Set ℂ :=
  pt ⁻¹' (w.1.region \ (inRegion w.1 w.2.1 ∪ inRegion w.1 w.2.2))

/-! ### The chambers as cells

One held path and one moving path drawn from `ν`. The cells are chambers, in the plane. `U i` has the conformal
chart `g i` onto the half plane; `X i B` is the piece of the moving path `B` in that chart, a chordal curve of the word
`w i`, stopped on reaching `S i` (empty for an interior chamber). `V` is the held domain, `W B` the domain off both
paths. -/
structure Cells (q : ℝ) (V : Set ℂ) (W : Curve → Set ℂ) (ν : Measure Curve) where
  ι : Type
  countable : Countable ι
  w : ι → Word
  ready : ∀ i, (w i).ready
  S : ι → Set Sph
  closed : ∀ i, IsClosed (S i)
  U : ι → Set ℂ
  isOpen : ∀ i, IsOpen (U i)
  disj : Pairwise (Function.onFun Disjoint U)
  sub : ∀ i, U i ⊆ V
  rest : IsOpen (V \ ⋃ i, U i)
  f : ι → ℂ → ℂ
  g : ι → ℂ → ℂ
  hf : ∀ i, QuantumZipper.K3.IsConformalOnto (f i) QuantumZipper.H (U i)
  hg : ∀ i, QuantumZipper.K3.IsConformalOnto (g i) (U i) QuantumZipper.H
  gf : ∀ i, ∀ z ∈ QuantumZipper.H, g i (f i z) = z
  fg : ∀ i, ∀ z ∈ U i, f i (g i z) = z
  X : ι → Curve → Curve
  meas : ∀ i, Measurable (X i)
  indep : iIndepFun X ν
  law : ∀ i, ν.map (X i) = (paired q (w i)).map (fun x => x.1.through (S i))
  moved : ∀ᵐ B ∂ν, W B = (V \ ⋃ i, U i) ∪ ⋃ i, U i \ g i ⁻¹' (pt ⁻¹' (X i B).trace)

/-- A chamber lies in the strip; its cell is its image in the plane under `logPoint`. -/
def cellDomain (I : AnnularCut) (D : Chamber) : Set ℂ := {z | ∃ w : ℂ, pt w ∈ D.U ∧ I.logPoint w = pt z}

/-- The coordinate of the plane in the chart of a chamber, through the preimage in the chamber. -/
def cellCoord (I : AnnularCut) (D : Chamber) (z : ℂ) : ℂ :=
  value (InverseOn D.chart (closure half) (pt (Classical.epsilon fun w => pt w ∈ D.U ∧ I.logPoint w = pt z)))

/-- Where the moving path is stopped, in the chart: the part of the other edge on the chamber; empty for an interior
chamber. -/
def cellStop (I : AnnularCut) (D : Chamber) : Set Sph := InverseOn D.chart (closure half) '' (closure D.U ∩ I.oneEdge)

/-- The moving path in a chamber, in its chart: the crossing of an interior chamber, or the part after the entry of
the terminal chamber. -/
def cellPiece (I : AnnularCut) (D : Chamber) (B : Curve) : Curve :=
  (if Disjoint (closure D.U) I.oneEdge then D.piece B else B.after (B.through {D.enter})).map
    (InverseOn D.chart (closure half))

/-- The cells are chambers of the held crossing `A` of the cut `I`, with their charts, words and pieces. -/
def Canon (I : AnnularCut) (p : PairParameters) (A : Curve) (second : Bool) {V : Set ℂ} {W : Curve → Set ℂ}
    {ν : Measure Curve} (C : Cells p.q V W ν) (D : C.ι → Chamber) : Prop :=
  ∀ i, D i ∈ I.disks A second ∧ C.U i = cellDomain I (D i) ∧ C.g i = cellCoord I (D i) ∧ C.S i = cellStop I (D i) ∧
    ((Disjoint (closure (D i).U) I.oneEdge ∧ C.w i = I.word p second A (D i)) ∨
      ((closure (D i).U ∩ I.oneEdge).Nonempty ∧ I.terminalWord p second A (D i) (C.w i))) ∧
    ∀ᵐ B ∂ν, C.X i B = cellPiece I (D i) B

/-- `Φ` maps `H` onto the component at `w₀` of the strip cut along `E`, keeping infinity; `α` is the argument of
`Φ'` which is `π/2` on the outer edge off `E`. -/
def SideChart (I : AnnularCut) (E : Curve) (w₀ : ℂ) (Φ : ℂ → ℂ) (α : ℂ → ℝ) : Prop :=
  QuantumZipper.K3.IsConformalOnto Φ QuantumZipper.H
      (connectedComponentIn (I.openStrip \ pt ⁻¹' E.trace) w₀) ∧
    Tendsto Φ (cocompact ℂ ⊓ 𝓟 QuantumZipper.H) (cocompact ℂ) ∧
    Lift QuantumZipper.H Φ α ∧
    (∃ ξ y : ℝ, pt ((I.modulus : ℂ) + y * Complex.I) ∉ E.trace ∧
      Tendsto Φ (𝓝[QuantumZipper.H] (ξ : ℂ)) (𝓝 ((I.modulus : ℂ) + y * Complex.I))) ∧
    ∀ ξ y : ℝ, pt ((I.modulus : ℂ) + y * Complex.I) ∉ E.trace →
      Tendsto Φ (𝓝[QuantumZipper.H] (ξ : ℂ)) (𝓝 ((I.modulus : ℂ) + y * Complex.I)) →
        Tendsto α (𝓝[QuantumZipper.H] (ξ : ℂ)) (𝓝 (π / 2))

/-- `τ` is the argument of the derivative of the chart of the chamber `D`, on the branch given by the winding of the
lift (`B` or `C`) which carries a piece of the positive boundary. -/
def ChartTurn (I : AnnularCut) (B C : Curve) (D : Chamber) (τ : ℂ → ℝ) : Prop :=
  Lift QuantumZipper.H (localCoord D.chart) τ ∧
    ∃ x : ℝ, 0 < x ∧ ∃ E : Curve, (E = B ∨ E = C) ∧ (∀ᶠ ξ in 𝓝 x, D.chart (realPt ξ) ∈ E.trace) ∧
      ∃ (Φ : ℂ → ℂ) (α : ℂ → ℝ), SideChart I E (localCoord D.chart Complex.I) Φ α ∧
        Tendsto (fun ζ => τ ζ - α (invFunOn Φ QuantumZipper.H (localCoord D.chart ζ)))
          (𝓝[QuantumZipper.H] (x : ℂ)) (𝓝 0)

/-- `A` is the held member of an ordered crossing pair. Ordering of the lifts of `A` alone, or `A` being a simple
crossing, is not enough: a bubble of a lift against the base can then be a chamber with no outer edge (s1). -/
def HeldPath (I : AnnularCut) (A : Curve) (second : Bool) : Prop :=
  ∃ A' : Curve, I.ordered (if second then (A, A') else (A', A))

variable (p : PairParameters)

def ChamberWord (I : AnnularCut) (A : Curve) (second : Bool) (D : Chamber) (v : Word) : Prop :=
  (Disjoint (closure D.U) I.oneEdge ∧ v = I.word p second A D) ∨
    ((closure D.U ∩ I.oneEdge).Nonempty ∧ I.terminalWord p second A D v)

/-- `y` is the value of the held mean at `x`, read in a chamber. -/
def HeldValueAt (I : AnnularCut) (A : Curve) (second : Bool) (x : ℂ) (y : ℝ) : Prop :=
  ∃ D ∈ I.disks A second, ∃ v : Word, ChamberWord p I A second D v ∧
    ∃ τ : ℂ → ℝ, ChartTurn I (I.pieces A second).1 (I.pieces A second).2 D τ ∧
      ∃ ζ ∈ QuantumZipper.H, ∃ w : ℂ, pt w = D.chart (pt ζ) ∧ value (I.logPoint w) = x ∧
        y = v.mean p.q ζ + chi p.q * τ ζ - (if second then p.d else 0) +
          AnnularCut.γ p * (I.diskLift w).im + chi p.q * I.diskTurn w

def heldValue (I : AnnularCut) (A : Curve) (second : Bool) (x : ℂ) : ℝ :=
  Classical.epsilon (HeldValueAt p I A second x)

/-- The strip crossing `A` of the full path `F`, the `j`-th of the pair. -/
def HeldCross (I : AnnularCut) (j : Bool) (F A : Curve) : Prop := HeldPath I A (!j) ∧ logCrossing I j F A

def heldCross (I : AnnularCut) (j : Bool) (F : Curve) : Curve := Classical.epsilon (HeldCross I j F)

/-- The heights of the outer edge on the closure of a chamber. -/
def edgeHeights (I : AnnularCut) (D : Chamber) : Set ℝ :=
  {y | pt ((I.modulus : ℂ) + y * Complex.I) ∈ closure D.U}

/-- The chamber with a canonical leave: in the terminal chamber the middle of the outer edge on its closure
(records with another leave are chambers too, and the chart depends on the leave). -/
def canonLeave (I : AnnularCut) (D : Chamber) : Chamber :=
  if Disjoint (closure D.U) I.oneEdge then D
  else ⟨D.U, D.enter,
    pt ((I.modulus : ℂ) + ((sInf (edgeHeights I D) + sSup (edgeHeights I D)) / 2 : ℝ) * Complex.I)⟩

/-- `flowMean - mean` of the piece of the moving path `B` in the chamber of `A` which covers `x` and which `B`
enters; 0 where there is none (the piece of a path which stays away from a chamber says nothing). -/
def cellCorr (I : AnnularCut) (A : Curve) (second : Bool) (B : Curve) (x : ℂ) : ℝ :=
  if h : ∃ D ∈ I.disks A second, x ∈ cellDomain I D ∧ (B.openTrace ∩ D.U).Nonempty then
    let D := canonLeave I h.choose
    let v := Classical.epsilon (ChamberWord p I A second D)
    flowMean p.q v (cellPiece I D B) (cellCoord I D x) - v.mean p.q (cellCoord I D x)
  else 0

/-- The mean off both paths, described from the path `j`. -/
def pairValue (I : AnnularCut) (j : Bool) (X : DirectedPair) (x : ℂ) : ℝ :=
  heldValue p I (pr X j) (!j) x + cellCorr p I (pr X j) (!j) (pr X (!j)) x

end IGBlueprint.E3
