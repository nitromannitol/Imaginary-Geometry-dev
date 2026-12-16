import IGBlueprint.S76Limit
import IGBlueprint.S29Cones
import IGBlueprint.S29Banks

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
structure PairParameters where
  q : ℝ
  r : ℝ
  d : ℝ

namespace PairParameters

def good (p : PairParameters) := p.q ∈ Ioo 0 4 ∧ p.d ∈ Ioo 0 p.r
def left (p : PairParameters) := (p.r-p.d)/lam p.q-2
def right (p : PairParameters) := p.d/lam p.q-2
def ρ (p : PairParameters) := p.left+p.right+2
def seed (p : PairParameters) (β : ℝ) : Seed := ⟨p.q,p.ρ,β⟩
def swap (p : PairParameters) : PairParameters := ⟨p.q,p.r,p.r-p.d⟩
def word (p : PairParameters) := Word.adjacent p.left p.right

end PairParameters

abbrev DirectedPair := Curve × Curve

def Passage.translate (a : Passage) (i : ℤ) : Passage := {a with pos := deck i ∘ a.pos}

def Passage.lifts (a : Passage) (A : Curve) :=
  a.line ∧ a.packedLine.map expPacked = A

def Passage.lower (a b : Passage) :=
  a.below ⊆ b.below ∧ b.above ⊆ a.above ∧
    range a.pos ⊆ closure b.below ∧ range b.pos ⊆ closure a.above

def orderedLifts (p q : Passage) (A : DirectedPair) :=
  p.lifts A.1 ∧ q.lifts A.2 ∧
    ∀ i : ℤ, let a := p.translate i
             let b := q.translate i
             let c := p.translate (i+1)
             a.lower b ∧ b.lower c ∧ ¬a.sharedAny b ∧ ¬b.sharedAny c ∧ logPartition a b c

instance : Nonempty Passage := ⟨⟨∅, 0, 0, 0⟩⟩

def heldLift (A : Curve) : Passage :=
  Classical.epsilon fun a : Passage =>
    a.lifts A ∧ (unpack (a.packedLine.run (A.firstRadius 1))).im ∈ Ico 0 fullTurn

def relativeLift (a : Passage) (B : Curve) : Passage :=
  Classical.epsilon fun b : Passage =>
    b.lifts B ∧ orderedLifts a b (a.packedLine.map expPacked,B)

def pairComponents (p : PairParameters) (A : Curve) (M : Measure Curve) :=
  let a := heldLift A
  let c := a.translate 1
  let L := {l : Lens | l.incident a c ∧ l.scaled}
  let part := fun (l : Lens) B => l.traversal (relativeLift a B).packedLine
  (∀ U, IsComp (a.gapRegion c) U → ∃! l ∈ L, points l.dom = U) ∧
    (∀ l ∈ L, HasLawOn M (part l) (chordal p.q p.word)) ∧
    iIndepFun (fun l : L => part l.val) M ∧
    (∀ᵐ B ∂M, let b := relativeLift a B
      orderedLifts a b (A,B) ∧
      (∀ l ∈ L, l.crosses b.packedLine) ∧
      ∀ l j, l ∈ L → j ∈ L → a.packedLine.precedes l.exit j.entry →
        b.packedLine.precedes l.exit j.entry)

def OrderedResampling (p : PairParameters) (P : Measure DirectedPair) :=
  IsProbabilityMeasure P ∧ (∀ᵐ x ∂P, x.1 ∈ properCurves ∧ x.2 ∈ properCurves) ∧
    Conditional P Prod.fst Prod.snd (pairComponents p) ∧
    Conditional P Prod.snd Prod.fst (pairComponents p.swap)

def canonicalPair (p : PairParameters) (β : ℝ) : Measure DirectedPair :=
  let s := p.seed β
  (wpField s.r).map fun h =>
    ((sheets s 0 (originRay s 0 h.rep).sequence 0).packedLine.map expPacked,
     (sheets s (p.d/s.σ) (originRay s (p.d/s.σ) h.rep).sequence 0).packedLine.map expPacked)

def swapReversed (x : DirectedPair) :=
  (invertedReverse x.2,invertedReverse x.1)

theorem n74_0 (p : PairParameters) (hp : p.good) (β : ℝ) :
    let M := canonicalPair p β
    let P := wpTrace p.q p.ρ (-β/Real.sqrt p.q)
    Coupling M P P ∧ M.map swapReversed = M ∧
      P.map conjugateCurve = wpTrace p.q p.ρ (β/Real.sqrt p.q) := by
  sorry

theorem n77_1 (p : PairParameters) (hp : p.good) :
    ProbKernelOn univ (canonicalPair p) ∧
    ∀ P : Measure DirectedPair, OrderedResampling p P ↔
      ∃! η : Measure ℝ, IsProbabilityMeasure η ∧ P = Measure.bind η (canonicalPair p) := by
  sorry

def directedReverse (x : DirectedPair) : DirectedPair :=
  (invertedReverse x.1,invertedReverse x.2)

def PlaneRay.capTime (e : PlaneRay) (A : Curve) (s : ℝ) :=
  A.firstTime {pt (e.η s)}

def coordinateRay (A : Curve) : PlaneRay :=
  Classical.epsilon fun e : PlaneRay => e.generated ∧ Tendsto e.η atTop (Bornology.cobounded ℂ) ∧ e.path = A

def singleTip (A : Curve) (s : ℝ) :=
  let η := coordinateRay A
  A.times (pt (η.η s)) = {η.capTime A s}

def orderedPrefix (A : Curve) (s : ℝ) := (coordinateRay A).prefixTo s

def closedExterior (A : Curve) := closure (connectedComponentIn A.traceᶜ pole)

def stubGeometry (A : Curve) :=
  let e := coordinateRay A
  e.path = A ∧ e.generated ∧
  (∀ s, A.run '' Icc (e.capTime A s) 1 ⊆ closedExterior (e.prefixTo s)) ∧
  StrictMono (e.capTime A) ∧ Continuous (e.capTime A) ∧
    Tendsto (e.capTime A) atBot (𝓝 0) ∧ Tendsto (e.capTime A) atTop (𝓝 1) ∧
    ∀ s, singleTip A s → e.banksAt s

def prefixProduct (p : PairParameters) (A : Curve) (s : ℝ) (M : Measure Curve) :=
  let e := coordinateRay A
  let K := (e.domain s)ᶜ
  let a := heldLift A
  let b := fun B => relativeLift a B
  let i := fun l : Lens => l.incident a (a.translate 1) ∧ expPacked '' l.room ⊆ K
  (∀ l, i l → HasLawOn M (fun B => l.traversal (b B).packedLine) (chordal p.q p.word)) ∧
  iIndepFun (fun l : {l // i l} => fun B => l.val.traversal (b B).packedLine) M ∧
  ∀ᵐ B ∂M, ∃ t ∈ unitInterval,
    (B.part t 1).trace ⊆ closure (e.domain s) ∧
    (B.part t 1).start = (e.outerArc s .left).start

theorem n77_2 (p : PairParameters) (P : Measure DirectedPair) (hp : p.good)
    (hP : OrderedResampling p P) :
    ∀ j : Bool, let J := if j then P.map directedReverse else P
      let v := if j then p.swap else p
      (∀ᵐ x ∂J, stubGeometry x.1 ∧ stubGeometry x.2) ∧
      ∀ τ : Curve → ℝ, Measurable τ →
        let N := J.restrict {x | singleTip x.1 (τ x.1)}
        Conditional N Prod.fst Prod.snd (fun A M => prefixProduct v A (τ A) M) := by
  sorry

def commonVariable (P : Measure DirectedPair) (F : DirectedPair → ℝ) :=
  Recovers P Prod.fst F ∧ Recovers P Prod.snd F ∧ ∃ M, ∀ᵐ x ∂P, |F x| ≤ M

def middleTurns (A : Curve) (t u : ℝ) : ℤ :=
  let θ := Classical.epsilon A.argLift
  ⌊(θ u-θ t-(value (A.run u)).arg+(value (A.run t)).arg)/fullTurn⌋

def retainedPair (A : Curve) (s t : ℝ) :=
  let B := invertedReverse A
  (orderedPrefix A s,orderedPrefix B t,
    middleTurns A ((coordinateRay A).capTime A s) (1-(coordinateRay B).capTime B t))

def singleEnds (A : Curve) (s t : ℝ) :=
  singleTip A s ∧ singleTip (invertedReverse A) t ∧
    (coordinateRay A).capTime A s + (coordinateRay (invertedReverse A)).capTime (invertedReverse A) t < 1

theorem n77_5 (p : PairParameters) (hp : p.good) (P : Measure DirectedPair)
    (hP : OrderedResampling p P) (F : DirectedPair → ℝ) (hf : commonVariable P F) :
    ∃ N : ℕ, ∀ s t : ℚ, s ≤ -(N : ℚ) → t ≤ -(N : ℚ) →
      let R := P.restrict {x | singleEnds x.1 s t}
      Recovers R (fun x => retainedPair x.1 s t) F := by
  sorry

end IGBlueprint
