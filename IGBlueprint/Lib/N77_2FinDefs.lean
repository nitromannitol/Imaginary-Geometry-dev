import IGBlueprint.S77OrderedData

/-!
# Node 77.2: the corrected statement

Five definitions of the data of node 77 are changed. Everything else (`OrderedResampling`, `singleTip`,
`stubGeometry`, the theorem) keeps its text and only reads the new definitions. A prime marks a changed name.

1. `pairComponents`, `prefixProduct`. A `Lens` contains free data: `turn` may be changed by `2π`, and `chart` is free off the closed
half-plane. New: at least one lens for each component, and independence over lenses with different components (`AcrossLenses`, as in 29.7
and 29.8). 2. `heldLift`. The height was read at a time of the clock of `A` on the clock of the lift. New: it is read at the first point of
the lift itself over the unit circle. Exactly one sheet has it in `[0, 2π)`. 3. `PlaneRay.capTime`. At a double point this is the time of an
earlier visit, so `capTime` is not strictly increasing, and 77.2 would say that the paths are simple. New: the time at which the initial
piece of `A` is the prefix of capacity `s`. At a tip visited once the two agree. 4. `coordinateRay`. The predicate left the marks `X` of the
ray free, but `banksAt` reads them. New: the marks are fixed at the capacities at which the tip is visited once.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N77_2Fin

/-- The lift whose first point over the unit circle has its height in `[0, 2π)`. -/
def heldLift' (A : Curve) : Passage :=
  Classical.epsilon fun a : Passage =>
    a.lifts A ∧ (a.pos (sInf {s | 0 ≤ (a.pos s).re})).im ∈ Ico 0 fullTurn

/-- One lens for each component, independence over different components. -/
def pairComponents' (p : PairParameters) (A : Curve) (M : Measure Curve) :=
  let a := heldLift' A
  let c := a.translate 1
  let L := {l : Lens | l.incident a c ∧ l.scaled}
  let part := fun (l : Lens) B => l.traversal (relativeLift a B).packedLine
  (∀ U, IsComp (a.gapRegion c) U → ∃ l ∈ L, points l.dom = U) ∧
    (∀ l ∈ L, HasLawOn M (part l) (chordal p.q p.word)) ∧
    AcrossLenses M (fun l => l ∈ L) part ∧
    (∀ᵐ B ∂M, let b := relativeLift a B
      orderedLifts a b (A,B) ∧
      (∀ l ∈ L, l.crosses b.packedLine) ∧
      ∀ l j, l ∈ L → j ∈ L → a.packedLine.precedes l.exit j.entry →
        b.packedLine.precedes l.exit j.entry)

/-- Same text as `OrderedResampling`. -/
def OrderedResampling' (p : PairParameters) (P : Measure DirectedPair) :=
  IsProbabilityMeasure P ∧ (∀ᵐ x ∂P, x.1 ∈ properCurves ∧ x.2 ∈ properCurves) ∧
    Conditional P Prod.fst Prod.snd (pairComponents' p) ∧
    Conditional P Prod.snd Prod.fst (pairComponents' p.swap)

/-- The time at which the initial piece of `A` is the prefix of capacity `s`. -/
def capTime' (e : PlaneRay) (A : Curve) (s : ℝ) : ℝ :=
  sInf {t ∈ unitInterval | A.part 0 t = e.prefixTo s}

/-- The marks are fixed at the capacities at which the tip is visited once. -/
def coordinateRay' (A : Curve) : PlaneRay :=
  Classical.epsilon fun e : PlaneRay => e.generated ∧
    Tendsto e.η atTop (Bornology.cobounded ℂ) ∧ e.path = A ∧
      ∀ s, A.times (pt (e.η s)) = {capTime' e A s} → e.banksAt s

/-- Same text as `singleTip`. -/
def singleTip' (A : Curve) (s : ℝ) :=
  let η := coordinateRay' A
  A.times (pt (η.η s)) = {capTime' η A s}

/-- Same text as `stubGeometry`. -/
def stubGeometry' (A : Curve) :=
  let e := coordinateRay' A
  e.path = A ∧ e.generated ∧
  (∀ s, A.run '' Icc (capTime' e A s) 1 ⊆ closedExterior (e.prefixTo s)) ∧
  StrictMono (capTime' e A) ∧ Continuous (capTime' e A) ∧
    Tendsto (capTime' e A) atBot (𝓝 0) ∧ Tendsto (capTime' e A) atTop (𝓝 1) ∧
    ∀ s, singleTip' A s → e.banksAt s

/-- Independence over lenses with different components. The rest is the text of `prefixProduct`. -/
def prefixProduct' (p : PairParameters) (A : Curve) (s : ℝ) (M : Measure Curve) :=
  let e := coordinateRay' A
  let K := (e.domain s)ᶜ
  let a := heldLift' A
  let b := fun B => relativeLift a B
  let i := fun l : Lens => l.incident a (a.translate 1) ∧ expPacked '' l.room ⊆ K
  (∀ l, i l → HasLawOn M (fun B => l.traversal (b B).packedLine) (chordal p.q p.word)) ∧
  AcrossLenses M i (fun l B => l.traversal (b B).packedLine) ∧
  ∀ᵐ B ∂M, ∃ t ∈ unitInterval,
    (B.part t 1).trace ⊆ closure (e.domain s) ∧
    (B.part t 1).start = (e.outerArc s .left).start

/-- **The corrected statement of 77.2.** Same text as the frozen one, read with the definitions above. -/
def Corrected : Prop :=
  ∀ (p : PairParameters) (P : Measure DirectedPair), p.good → OrderedResampling' p P →
    ∀ j : Bool, let J := if j then P.map directedReverse else P
      let v := if j then p.swap else p
      (∀ᵐ x ∂J, stubGeometry' x.1 ∧ stubGeometry' x.2) ∧
      ∀ τ : Curve → ℝ, Measurable τ →
        let N := J.restrict {x | singleTip' x.1 (τ x.1)}
        Conditional N Prod.fst Prod.snd (fun A M => prefixProduct' v A (τ A) M)

end IGBlueprint.Lib.N77_2Fin
