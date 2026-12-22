import IGBlueprint.S68OrderData

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
def programLift (u : ℂ) (A X : Curve) :=
  X.start = pt 0 ∧ X.finish = pole ∧ pt 0 ∉ X.openTrace ∧ X.trace ⊆ closure half ∧
  ContinuousOn (coverDisk u) X.trace ∧ X.map (coverDisk u) = A

/-- Consume the tests in order on a physical prefix, including zero-time
successors. The first unavailable test remains pending. -/
def pendingTests (D : HitBook) : List (ℝ × HitName) → Curve → List (ℝ × HitName)
  | [], _ => []
  | a::l, B =>
    let E := pt '' D.tests a.2
    let t := B.firstTime E
    if B.run t ∈ E then pendingTests D l (B.part t 1) else a::l

def HitProgram.pending (p : HitProgram) (D : HitBook) (u : ℂ) (B : Curve) : HitProgram :=
  ⟨pendingTests D p.tests (B.map (coverDisk u)),p.last⟩

def lowList (D : HitBook) := HitProgram.dictionary D ∪ range HitProgram.extreme

/-- An ordinary source reading in the occupied cover. Each actual
gap uses the same normalized inward graph for all programs. -/
def lowRead (D : HitBook) (K : ℝ) (w : Word) (u : ℂ) (g : HField)
    (W : HitProgram → Curve) :=
  let Z := geometricBanks K w u g
  let X := fullLift K w u g
  let k := dual K
  (∀ s, W (.extreme s) = Z s) ∧
  (∀ p ∈ lowList D, let B := W p
    let A := B.map (coverDisk u)
    B.Simple ∧ programLift u A B ∧ A.initialAgreement (p.origin K w u g) ∧
    B.trace ⊆ Z.closed ∧
    ∀ x ∈ Z.contacts, ∀ y ∈ Z.contacts, (Z .left).precedes x y → B.precedes x y) ∧
  ∀ C ∈ Z.disks, ∃ d : RoundCell, d.coverValid K w u Z C ∧ d.tracesGap K u C X g ∧
    ∀ p ∈ HitProgram.dictionary D,
      let B := W p
      let q := p.pending D u (B.through {C.leave})
      let c := Outward.initial k d.b (centeredOut k (d.coverField K u g))
      let v := q.result D (coverDisk u ∘ d.f) k c
      v.state.done = true ∧ B.between C.leave C.enter = v.state.past.map d.f

def beforeGenuine (A : Curve) (x : Sph) :=
  x ∈ A.trace ∧ Disjoint (A.through {x}).openTrace (frontier half)

def commonInterior (Z : BankPair) :=
  {x ∈ Z.contacts ∩ half | ∀ s, beforeGenuine (Z s) x}

/-- Only the part from the seed up to x. The container W p may
have arbitrary continuation beyond x. X has the reverse orientation. -/
def precedingRead (D : HitBook) (K : ℝ) (w : Word) (u : ℂ) (g : HField)
    (W : HitProgram → Curve) (x : Sph) :=
  let Z := geometricBanks K w u g
  let X := fullLift K w u g
  let k := dual K
  (∀ p ∈ HitProgram.dictionary D,
    let T := W p
    let B := T.through {x}
    x ∈ T.trace ∧ B.start = pt 0 ∧ B.finish = x ∧
    (x ≠ pt 0 → B.Simple ∧ B.openTrace ⊆ half ∧
      ContinuousOn (coverDisk u) B.trace ∧
      (B.map (coverDisk u)).initialAgreement (p.origin K w u g))) ∧
  ∀ C ∈ Z.disks, X.firstTime {x} ≤ C.first X →
    ∃ d : RoundCell, d.coverValid K w u Z C ∧ d.tracesGap K u C X g ∧
      ∀ p ∈ HitProgram.dictionary D,
        let B := (W p).through {x}
        let q := p.pending D u (B.through {C.leave})
        let c := Outward.initial k d.b (centeredOut k (d.coverField K u g))
        let v := q.result D (coverDisk u ∘ d.f) k c
        B.precedes C.leave C.enter ∧ v.state.done = true ∧
          B.between C.leave C.enter = v.state.past.map d.f

def reachCommon (D : HitBook) (K : ℝ) (w : Word) (u : ℂ) (g : HField)
    (W : HitProgram → Curve) :=
  let Z := geometricBanks K w u g
  let X := fullLift K w u g
  let A := HitProgram.dictionary D
  (∀ x ∈ commonInterior Z,
    (∀ p ∈ A, x ∈ (W p).trace) ∧
    closure (⋃ p ∈ A, ((W p).through {x}).trace) = (X.after (X.through {x})).trace) ∧
  ((∀ s, Disjoint (Z s).openTrace (frontier half)) →
    closure (⋃ x ∈ commonInterior Z, (X.after (X.through {x})).trace) = X.trace)

structure SlitCopy where
  region : Region
  chart : SphereMap
  arg : ℂ → ℝ
  word : Word
  source : Sph
  closing : Sph
  west : Sph
  east : Sph

namespace SlitCopy

def field (C : SlitCopy) (K : ℝ) (u : ℂ) (g : HField) :=
  coordField hWin (localCoord (coverIn u ∘ C.chart)) C.arg (chi K) g

def chord (C : SlitCopy) (K : ℝ) (u : ℂ) (g : HField) :=
  (jointGraph ((K,C.word),C.field K u g)).map C.chart

def run (C : SlitCopy) (D : HitBook) (K : ℝ) (u : ℂ) (p : HitProgram)
    (g : HField) :=
  let k := dual K
  p.result D (coverDisk u ∘ C.chart ∘ exchange) k
    (Outward.initial k (C.word.outerSteps K) (centeredOut k (C.field K u g)))

def out (C : SlitCopy) (D : HitBook) (K : ℝ) (u : ℂ) (p : HitProgram)
    (g : HField) :=
  ((C.run D K u p g).state.past).map (C.chart ∘ exchange)

def marked (C : SlitCopy) (K : ℝ) (u : ℂ) (g : HField) (l : ℝ) :=
  StripChart C.chart C.region C.closing C.source ∧
  C.region ⊆ half ∧ InjOn (coverIn u) C.region ∧
  Lift H (localCoord (coverIn u ∘ C.chart)) C.arg ∧
  lapAt '' Ioo l (l+1) ⊆ frontier C.region ∧ C.word.legal ∧
  IsChord C.region C.closing C.source (C.chord K u g)

/-- Read the very same slit sample in outward coordinates. On either
native shore the derivative lift is zero. Each further turn changes
it by a signed full turn. -/
def calibrated (C : SlitCopy) (K : ℝ) (u : ℂ) (g : HField)
    (a : Arrival) (l : ℝ) :=
  let k := dual K
  let F := C.chart ∘ exchange
  let b := C.word.outerSteps K
  ∃ (R : SphereMap) (α : ℂ → ℝ),
    StripChart R half (R (pt 0)) (R pole) ∧
    EqOn (coverOut u ∘ F) (a.stem.hydroChart ∘ R) (closure half) ∧
    Lift H (localCoord R) α ∧
    (∀ z : ℝ, ∀ t ∈ Ioo l (l+1), F (realPt z) = lapAt t →
      t ≠ (⌊t⌋ : ℝ) →
        Tendsto α (𝓝[H] (z : ℂ))
          (𝓝 (fullTurn * (if t < 0 then (⌊t⌋ : ℝ)+1 else (⌊t⌋ : ℝ))))) ∧
    shift (centeredOut k (C.field K u g)) (a.θ*chi k) =
      coordField hWin (localCoord R) α (chi k) a.unzipped ∧
    ∀ z : ℝ, z ∉ b.changes → ∀ y : ℝ, R (realPt z) = realPt y →
      y ∉ a.slitData.changes →
        Tendsto (fun v => a.slitData.value y - chi k * α v) (𝓝[H] (z : ℂ))
          (𝓝 (b.value z + a.θ*chi k))

end SlitCopy

structure SlitJourney where
  letter : ℤ
  perimeter : ℝ
  stem : Curve
  copies : Fin (letter.natAbs+1) → SlitCopy

namespace SlitJourney

def orient (J : SlitJourney) : Side := if J.letter < 0 then .right else .left
def base (J : SlitJourney) := J.perimeter + J.letter - 1

/-- The two consecutive translates end at l and l+1. The last point
common to them opens the first copy, possibly at the seed. -/
def firstSlit (J : SlitJourney) (u : ℂ) (a : Arrival) :=
  let C := J.copies ⟨0,Nat.zero_lt_succ _⟩
  let T := J.stem.map (coverShift 1)
  let y := C.source
  let E := J.stem.between y C.east
  let W := T.between y C.west
  J.stem.Simple ∧ J.stem.start = pt 0 ∧ C.east = J.stem.finish ∧
    C.west = T.finish ∧ a.atSeam a.seam ∧
    y ∈ J.stem.trace ∩ T.trace ∧
    (∀ z ∈ J.stem.trace ∩ T.trace, J.stem.precedes z y ∧ T.precedes z y) ∧
    coverOut u y = a.stem.hydroChart (realPt a.seam) ∧
    E.map (coverOut u) = a.bankArc a.seam .right ∧
    W.map (coverOut u) = a.bankArc a.seam .left ∧
    frontier C.region = E.trace ∪ W.trace ∪ lapAt '' Icc J.base (J.base+1)

/-- Test only the initial marked continuation. At threshold it is
a genuine advance. The full return formula requires returnRange. -/
def resumes (J : SlitJourney) (u : ℂ) (a : Arrival) (X : Curve) :=
  let s := a.chosen
  let f := shift (a.viewed s) (s.sign*a.cornerShift s)
  let c := Outward.initial a.k (a.singleData s) f
  let q := Outward.step a.k [foreverTurn 0 .right] c
  J.stem.StrictPrefix X ∧
    ((X.after J.stem).map (coverOut u)).initialAgreement
      (q.state.past.map (a.place s))

def ofAccess (J : SlitJourney) (K : ℝ) (w : Word) (u : ℂ) (g : HField) :=
  let X := geometricBanks K w u g .right
  let A := outwardArrival K w u (Side.right.θ+π) g
  let x := J.stem.finish
  J.perimeter ∈ Ioo 0 1 ∧ J.letter = A.index ∧
  J.stem = X.through (frontier half \ {pt 0}) ∧ x ≠ pole ∧
  A.marked J.letter ∧ J.stem.map (coverOut u) = A.stem ∧ lapOf x = J.base ∧
  J.firstSlit u A ∧ J.resumes u A X ∧
  (∀ i, let C := J.copies i
    C.marked K u g (J.base + J.orient.sign*i.val) ∧
    C.calibrated K u g A (J.base + J.orient.sign*i.val) ∧
    C.region = coverShift (if J.letter < 0 then (i.val : ℤ) else -(i.val : ℤ)) ''
      (J.copies ⟨0,Nat.zero_lt_succ _⟩).region ∧
    C.west = lapAt (J.base + J.orient.sign*i.val+1) ∧
    C.east = lapAt (J.base + J.orient.sign*i.val) ∧
    (fullLift K w u g).precedes C.closing C.source ∧
    C.chord K u g = (fullLift K w u g).between C.closing C.source ∧
    (i.val = J.letter.natAbs → C.closing = pole) ∧
    (i.val < J.letter.natAbs → C.closing = J.orient.select C.east C.west)) ∧
  ∀ i j, i.val+1 = j.val →
    let C := J.copies i
    let E := J.copies j
    E.source = J.orient.select E.west E.east ∧
      C.closing = E.source

def atCopy (J : SlitJourney) (D : HitBook) (u : ℂ) (W : HitProgram → Curve)
    (p : HitProgram) (i : Fin (J.letter.natAbs+1)) :=
  p.pending D u ((W p).through {(J.copies i).source})

def piece (J : SlitJourney) (D : HitBook) (K : ℝ) (u : ℂ) (g : HField)
    (W : HitProgram → Curve) (p : HitProgram) (i : Fin (J.letter.natAbs+1)) :=
  (J.copies i).out D K u (J.atCopy D u W p i) g

def passages (J : SlitJourney) (D : HitBook) (K : ℝ) (u : ℂ) (g : HField)
    (W : HitProgram → Curve) :=
  ∀ p ∈ lowList D, ∀ i,
    let C := J.copies i
    let q := J.atCopy D u W p i
    let B := J.piece D K u g W p i
    (W p).precedes C.source C.closing ∧
      (C.run D K u q g).state.done = true ∧ B.start = C.source ∧ B.finish = C.closing ∧
      B = (W p).between C.source C.closing

def junctions (J : SlitJourney) (D : HitBook) (K : ℝ)
    (w : Word) (u : ℂ) (g : HField) (W : HitProgram → Curve) :=
  let k := dual K
  let a := outwardArrival K w u (Side.right.θ+π) g
  ∀ p ∈ lowList D, ∀ i j, i.val+1 = j.val →
    let C := J.copies i
    let X := J.piece D K u g W p i
    let Y := J.piece D K u g W p j
    let θ := (J.atCopy D u W p j).first - π
    let h := (θ + π/2)*chi k
    let b := if J.orient = .right then j.val*period k-h else (j.val-1 : ℕ)*period k+h
    let A := X.map (coverOut u)
    let B := Y.map (coverOut u)
    (C.run D K u (J.atCopy D u W p i) g).state.last = θ ∧
    X.finish = Y.start ∧
    if p = HitProgram.extreme .right ∧ X.finish = J.stem.finish then
      a.marked J.letter ∧ a.stem = J.stem.map (coverOut u) ∧
        J.resumes u a (W p) ∧ B.initialAgreement (((W p).after J.stem).map (coverOut u))
    else
      (∃ r ∈ Ioo 0 1, ∃ t ∈ Ioo 0 1, ∃ v z : ℝ, 0 < J.orient.sign*(z-v) ∧
        (A.part r 1).join (B.part 0 t) = linePiece v z) ∨
      (0 < b ∧ a.witness J.orient b A B)

end SlitJourney

def lowerFirstGenuine (K : ℝ) (w : Word) (u : ℂ) (g : HField) :=
  ((geometricBanks K w u g .right).through (frontier half \ {pt 0})).finish ≠ pole

def SlitJourney.seedSeam (J : SlitJourney) (D : HitBook) (K : ℝ)
    (w : Word) (u : ℂ) (g : HField) (W : HitProgram → Curve) :=
  let C := J.copies ⟨0,Nat.zero_lt_succ _⟩
  let Z := geometricBanks K w u g
  let X := fullLift K w u g
  let A := HitProgram.dictionary D
  C.source ∈ Z.contacts ∧ (C.source = pt 0 ∨ C.source ∈ commonInterior Z) ∧
  precedingRead D K w u g W C.source ∧
  (∀ p ∈ A ∪ {HitProgram.extreme .left},
    let Y := W p
    let V := Y.through {C.source}
    let q := p.pending D u V
    C.source ∈ Y.trace ∧
    (Y.after V).initialAgreement (C.out D K u q g) ∧
    (C.source = pt 0 → ((C.out D K u q g).map (coverDisk u)).initialAgreement (p.origin K w u g)) ∧
    ∀ B ∈ Z.disks, X.firstTime {C.source} ≤ B.first X →
      V.precedes B.leave B.enter ∧ (V.between B.leave B.enter).trace ⊆ closure B.U) ∧
  closure (⋃ p ∈ A, ((W p).through {C.source}).trace) =
    (X.after (X.through {C.source})).trace

def SlitJourney.gates (J : SlitJourney) (D : HitBook) (K : ℝ)
    (w : Word) (u : ℂ) (g : HField) (W : HitProgram → Curve) :=
  let C := J.copies ⟨0,Nat.zero_lt_succ _⟩
  J.ofAccess K w u g ∧ J.stem.StrictPrefix (W (.extreme .right)) ∧
  (∀ p ∈ lowList D,
    let B := W p
    let A := B.map (coverDisk u)
    B.Simple ∧ programLift u A B ∧ C.source ∈ B.trace ∧
      A.initialAgreement (p.origin K w u g)) ∧
  J.passages D K u g W ∧
    J.junctions D K w u g W

def SlitJourney.realized (J : SlitJourney) (D : HitBook) (K : ℝ)
    (w : Word) (u : ℂ) (g : HField) (W : HitProgram → Curve) :=
  J.gates D K w u g W ∧ J.seedSeam D K w u g W

end IGBlueprint
