import IGBlueprint.Lib.N78_1FinWrdB
import IGBlueprint.Lib.N78_KmvWrd
import IGBlueprint.Lib.N78_1EdgeExt

/-! Node 78.1, `means_exist`: the words of the held mean (w3): chambers as cells, chart turns, pockets, the held mean
and the mean off both paths, in name space `IGBlueprint.E3`. Definitions only, and one implication
(`ChartTurn.sideReached`). -/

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

/-- A word without idle marks: no weight is 0 and no two marks of a side share a position. A terminal word is unique
under this (`terminalWord` alone reads only the sums of the weights, and `flowMean` reads the marks). -/
def TightWord (v : Word) : Prop :=
  (∀ m ∈ v.left ++ v.right, m.2 ≠ 0) ∧ (v.left.map Prod.fst).Nodup ∧ (v.right.map Prod.fst).Nodup

/-- The cells are chambers of the held crossing `A` of the cut `I`, with their charts, words and pieces. -/
def Canon (I : AnnularCut) (p : PairParameters) (A : Curve) (second : Bool) {V : Set ℂ} {W : Curve → Set ℂ}
    {ν : Measure Curve} (C : Cells p.q V W ν) (D : C.ι → Chamber) : Prop :=
  ∀ i, D i ∈ I.disks A second ∧ C.U i = cellDomain I (D i) ∧ C.g i = cellCoord I (D i) ∧ C.S i = cellStop I (D i) ∧
    ((Disjoint (closure (D i).U) I.oneEdge ∧ C.w i = I.word p second A (D i)) ∨
      ((closure (D i).U ∩ I.oneEdge).Nonempty ∧ I.terminalWord p second A (D i) (C.w i) ∧ TightWord (C.w i))) ∧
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
lift (`B` or `C`) which carries the positive boundary: read on EVERY arc of the positive half line which lies on it.
That all these readings agree is a planar fact about the order of the two charts along the lift (Penn on P61); it is
part of the existence of `τ`, so that uniqueness needs no order. -/
def ChartTurn (I : AnnularCut) (B C : Curve) (D : Chamber) (τ : ℂ → ℝ) : Prop :=
  Lift QuantumZipper.H (localCoord D.chart) τ ∧
    ∃ E : Curve, (E = B ∨ E = C) ∧ (∃ x : ℝ, 0 < x ∧ ∀ᶠ ξ in 𝓝 x, D.chart (realPt ξ) ∈ E.trace) ∧
      ∃ (Φ : ℂ → ℂ) (α : ℂ → ℝ), SideChart I E (localCoord D.chart Complex.I) Φ α ∧
        ∀ x : ℝ, 0 < x → (∀ᶠ ξ in 𝓝 x, D.chart (realPt ξ) ∈ E.trace) →
          Tendsto (fun ζ => τ ζ - α (invFunOn Φ QuantumZipper.H (localCoord D.chart ζ)))
            (𝓝[QuantumZipper.H] (x : ℂ)) (𝓝 0)

/-! ### The pockets under the second crossing

When the first path moves, the second path `A` touches the bank between the driver and the force point for
`d < lam * q / 2` (the other bank for `r - d`), and the parts of the strip which it cuts off there are no chambers of
`disks`: they are listed here. -/

/-- A pocket between a lift of the held path and the left bank: a component of the strip off that lift which lies in
the gap and does not reach the outer edge, entered and left at two points of the bank. `right` says that the pocket is
on the right of the held path `A`; otherwise it is on the left of `A` moved down by one turn. One side of the chart
goes to the bank only and the other to the path only (s1: a contact of the pocket arc with the other bank cannot end
a pocket, the word would change sign there). The bank side is off both lifts, on its whole length: a held path may run
along the bank, and the region between it and such a stretch is a chamber of `disks`, where the mean is that of the
chamber word; without the clause it would be a pocket too, with another value (group L). -/
def Pocket (I : AnnularCut) (A : Curve) (right : Bool) (D : Chamber) : Prop :=
  let E := if right then A else AnnularCut.liftShift A (-1)
  IsComp (I.strip \ E.trace) D.U ∧ D.marked ∧ D.U ⊆ pt '' I.gap A false ∧
    Disjoint (closure D.U) I.oneEdge ∧ D.enter ∈ E.trace ∩ I.base ∧ D.leave ∈ E.trace ∩ I.base ∧
    E.firstTime {D.enter} < E.firstTime {D.leave} ∧
    ∀ ξ : ℝ, 0 < ξ →
      D.chart (realPt (if right then ξ else -ξ)) ∈ I.base \ (A.trace ∪ (AnnularCut.liftShift A (-1)).trace) ∧
        D.chart (realPt (if right then -ξ else ξ)) ∈ E.trace

/-- One side of a pocket is the held path, the other the bank. -/
def pocketWord (p : PairParameters) (right : Bool) : Word :=
  if right then Word.adjacent (-2) p.right else Word.adjacent p.left (-2)

/-- The constant taken off the mean of the word: `d`, and one turn less for the pocket moved down. -/
def pocketShift (p : PairParameters) (right : Bool) : ℝ := if right then p.d else p.d - p.r

/-- The argument of the derivative of the chart of a pocket: it is `-π/2` on the straight segment of the bank. -/
def PocketTurn (I : AnnularCut) (D : Chamber) (τ : ℂ → ℝ) : Prop :=
  Lift QuantumZipper.H (localCoord D.chart) τ ∧
    (∃ x : ℝ, x ≠ 0 ∧ ∀ᶠ ξ in 𝓝 x, D.chart (realPt ξ) ∈ I.base) ∧
      ∀ x : ℝ, x ≠ 0 → (∀ᶠ ξ in 𝓝 x, D.chart (realPt ξ) ∈ I.base) →
        Tendsto τ (𝓝[QuantumZipper.H] (x : ℂ)) (𝓝 (-(π / 2)))

/-- The component of the strip off `B` or `C` at the chamber reaches the outer edge off it, where the positive half
line of the chart has an arc on that path. Every side chart does; a bubble cut off against the bank does not. Unlike
the existence of a chart turn this is a Borel condition (no chart is quantified). -/
def SideReached (I : AnnularCut) (B C : Curve) (D : Chamber) : Prop :=
  ∃ E : Curve, (E = B ∨ E = C) ∧ (∃ x : ℝ, 0 < x ∧ ∀ᶠ ξ in 𝓝 x, D.chart (realPt ξ) ∈ E.trace) ∧
    ∃ y : ℝ, pt ((I.modulus : ℂ) + y * Complex.I) ∉ E.trace ∧
      (I.modulus : ℂ) + y * Complex.I ∈
        closure (connectedComponentIn (I.openStrip \ pt ⁻¹' E.trace) (localCoord D.chart Complex.I))

theorem ChartTurn.sideReached {I : AnnularCut} {B C : Curve} {D : Chamber} {τ : ℂ → ℝ} (h : ChartTurn I B C D τ) :
    SideReached I B C D := by
  obtain ⟨-, E, hE, harc, Φ, α, ⟨hconf, -, -, ⟨ξ, y, hy, hlim⟩, -⟩, -⟩ := h
  refine ⟨E, hE, harc, y, hy, ?_⟩
  have : (𝓝[QuantumZipper.H] (ξ : ℂ)).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 ?_
    have : closure QuantumZipper.H = {z : ℂ | 0 ≤ z.im} := Complex.closure_setOf_lt_im 0
    rw [this]
    simp
  refine mem_closure_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ζ hζ => ?_)
  exact hconf.image_eq ▸ mem_image_of_mem Φ hζ

/-- The turn of a chamber of `disks`. The first path, held, may touch the bank above the force point (a self-touching
path, `r < lam * κ / 2`), and the second path then passes through that point (Penn on P62). The part of the strip cut
off there is a chamber which does not reach the outer edge and has no side chart: there the turn is read on the bank,
as in a pocket. -/
def HeldTurn (I : AnnularCut) (B C : Curve) (D : Chamber) (τ : ℂ → ℝ) : Prop :=
  ChartTurn I B C D τ ∨ (¬ SideReached I B C D ∧ PocketTurn I D τ)

/-- `m` is the held mean of the path `A` in the cut `I`; `second` says that the moving path is the second one. -/
def IsHeldMean (p : PairParameters) (I : AnnularCut) (A : Curve) (second : Bool) (m : ℂ → ℝ) : Prop :=
  (∀ D ∈ I.disks A second, ∀ v : Word,
    ((Disjoint (closure D.U) I.oneEdge ∧ v = I.word p second A D) ∨
      ((closure D.U ∩ I.oneEdge).Nonempty ∧ I.terminalWord p second A D v ∧ TightWord v)) →
    ∀ τ : ℂ → ℝ, HeldTurn I (I.pieces A second).1 (I.pieces A second).2 D τ →
      ∀ ζ ∈ QuantumZipper.H, ∀ w : ℂ, pt w = D.chart (pt ζ) →
        m (value (I.logPoint w)) = v.mean p.q ζ + chi p.q * τ ζ - (if second then p.d else 0) +
          AnnularCut.γ p * I.edgeExt w) ∧
  (second = false → ∀ right : Bool, ∀ D : Chamber, Pocket I A right D → ∀ τ : ℂ → ℝ, PocketTurn I D τ →
    ∀ ζ ∈ QuantumZipper.H, ∀ w : ℂ, pt w = D.chart (pt ζ) →
      m (value (I.logPoint w)) = (pocketWord p right).mean p.q ζ + chi p.q * τ ζ - pocketShift p right +
        AnnularCut.γ p * I.edgeExt w)

/-- `A` is the held member of an ordered crossing pair. Ordering of the lifts of `A` alone, or `A` being a simple
crossing, is not enough: a bubble of a lift against the base can then be a chamber with no outer edge (s1). -/
def HeldPath (I : AnnularCut) (A : Curve) (second : Bool) : Prop :=
  ∃ A' : Curve, I.ordered (if second then (A, A') else (A', A))

variable (p : PairParameters)

def ChamberWord (I : AnnularCut) (A : Curve) (second : Bool) (D : Chamber) (v : Word) : Prop :=
  (Disjoint (closure D.U) I.oneEdge ∧ v = I.word p second A D) ∨
    ((closure D.U ∩ I.oneEdge).Nonempty ∧ I.terminalWord p second A D v ∧ TightWord v)

/-- `y` is the value of the held mean at `x`, read in a chamber, or, under the second path, in a pocket. -/
def HeldValueAt (I : AnnularCut) (A : Curve) (second : Bool) (x : ℂ) (y : ℝ) : Prop :=
  (∃ D ∈ I.disks A second, ∃ v : Word, ChamberWord p I A second D v ∧
    ∃ τ : ℂ → ℝ, HeldTurn I (I.pieces A second).1 (I.pieces A second).2 D τ ∧
      ∃ ζ ∈ QuantumZipper.H, ∃ w : ℂ, pt w = D.chart (pt ζ) ∧ value (I.logPoint w) = x ∧
        y = v.mean p.q ζ + chi p.q * τ ζ - (if second then p.d else 0) + AnnularCut.γ p * I.edgeExt w) ∨
  (second = false ∧ ∃ right : Bool, ∃ D : Chamber, Pocket I A right D ∧
    ∃ τ : ℂ → ℝ, PocketTurn I D τ ∧
      ∃ ζ ∈ QuantumZipper.H, ∃ w : ℂ, pt w = D.chart (pt ζ) ∧ value (I.logPoint w) = x ∧
        y = (pocketWord p right).mean p.q ζ + chi p.q * τ ζ - pocketShift p right +
          AnnularCut.γ p * I.edgeExt w)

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
