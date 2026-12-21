import IGBlueprint.S68Order

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
def programLift (u : ℂ) (A X : Curve) :=
  X.start = pt 0 ∧ X.trace ⊆ closure half ∧
  ContinuousOn (coverDisk u) X.trace ∧ X.map (coverDisk u) = A

def strictLift (D : HitBook) (K : ℝ) (w : Word) (u : ℂ)
    (p : HitProgram) (g : HField) :=
  Classical.epsilon (programLift u (fromCenter D K w u p g))

def beforeGenuine (A : Curve) (x : Sph) :=
  x ∈ A.trace ∧ Disjoint (A.through {x}).openTrace (frontier half)

def commonInterior (Z : BankPair) :=
  {x ∈ Z.contacts ∩ half | ∀ s, beforeGenuine (Z s) x}

def reachCommon (D : HitBook) (K : ℝ) (w : Word) (u : ℂ) (g : HField) :=
  let Z := geometricBanks K w u g
  let X := fullLift K w u g
  let W := fun p => strictLift D K w u p g
  let A := HitProgram.dictionary D
  (∀ x ∈ commonInterior Z,
    (∀ p ∈ A, x ∈ (W p).trace) ∧
    closure (⋃ p ∈ A, ((W p).through {x}).trace) = (X.after (X.through {x})).trace) ∧
  ((∀ s, Disjoint (Z s).openTrace (frontier half)) →
    closure (⋃ x ∈ commonInterior Z, (X.after (X.through {x})).trace) = X.trace)

/-- 69.1. The common contact is a point of the chosen lift,
even if another sheet has the same physical landing. -/
theorem n69_1 (D : HitBook) (K : ℝ) (w : Word) (u : ℂ)
    (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) (hD : D.forProfile w u) :
    ∀ᵐ g ∂w.field K, reachCommon D K w u g := by
  sorry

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
  coordField hWin (localCoord (coverIn u ∘ C.chart)) C.arg (chi (dual K)) g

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
  Lift H (localCoord (coverIn u ∘ C.chart)) C.arg ∧
  lapAt '' Ioo l (l+1) ⊆ frontier C.region ∧ C.word.legal ∧
  IsChord C.region C.closing C.source (C.chord K u g)

end SlitCopy

structure SlitJourney where
  letter : ℤ
  perimeter : ℝ
  stem : Curve
  copies : Fin (letter.natAbs+1) → SlitCopy

namespace SlitJourney

def orient (J : SlitJourney) : Side := if J.letter < 0 then .right else .left
def base (J : SlitJourney) := J.perimeter + J.letter - 1

def ofAccess (J : SlitJourney) (K : ℝ) (w : Word) (u : ℂ) (g : HField) :=
  let X := geometricBanks K w u g .right
  let A := outwardArrival K w u (Side.right.θ+π) g
  let x := J.stem.finish
  J.perimeter ∈ Ioo 0 1 ∧ J.letter = A.index ∧
  J.stem = X.through (frontier half \ {pt 0}) ∧ x ≠ pole ∧
  lapOf x = J.base+1 ∧
  (∀ i, let C := J.copies i
    C.marked K u g (J.base + J.orient.sign*i.val) ∧
    C.west = lapAt (J.base + J.orient.sign*i.val) ∧
    C.east = lapAt (J.base + J.orient.sign*i.val+1) ∧
    (i.val = J.letter.natAbs → C.closing = pole) ∧
    (i.val < J.letter.natAbs → C.closing = J.orient.select C.east C.west)) ∧
  ∀ i j, i.val+1 = j.val →
    let C := J.copies i
    let E := J.copies j
    E.source = J.orient.select E.west E.east ∧
      coverOut u C.closing = coverOut u E.source

def junctions (J : SlitJourney) (D : HitBook) (K : ℝ)
    (w : Word) (u : ℂ) (p : HitProgram) (g : HField) :=
  ∀ i j, i.val+1 = j.val →
    let C := J.copies i
    let E := J.copies j
    let X := C.out D K u p g
    let Y := E.out D K u p g
    let k := dual K
    let θ := (C.run D K u p g).state.last
    θ = ((E.run D K u p g).log.headD ⟨θ,none,none,0,false,false⟩).θ ∧
    let A := X.map (coverOut u)
    let B := Y.map (coverOut u)
    (∃ r ∈ Ioo 0 1, ∃ t ∈ Ioo 0 1, ∃ a b : ℝ,
        ((A.part r 1).join (B.part 0 t)) = linePiece a b) ∨
    ∃ plan : BoundaryPlan, (∃ turn ∈ plan, turn.θ = θ) ∧
      throughJoint A B
        ((Outward.result k (w.outerSteps K) plan (centeredOut k g)).state.past)

end SlitJourney

def lowerFirstGenuine (K : ℝ) (w : Word) (u : ℂ) (g : HField) :=
  ((geometricBanks K w u g .right).through (frontier half \ {pt 0})).finish ≠ pole

/-- 69.2. The fields are transports of one sample using
the indicated lift in each copy. -/
theorem n69_2 (K : ℝ) (w : Word) (u : ℂ)
    (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) :
    ∀ᵐ g ∂w.field K, lowerFirstGenuine K w u g →
      ∃ J : SlitJourney, J.ofAccess K w u g := by
  sorry

/-- 69.3. The directed genuine advance and the ordinary
graph are tested in the physical chart, not on the projection
of an unmarked concatenation. -/
theorem n69_3 (D : HitBook) (K : ℝ) (w : Word) (u : ℂ)
    (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) (hD : D.forProfile w u) :
    ∀ᵐ g ∂w.field K, lowerFirstGenuine K w u g →
      ∃ J : SlitJourney, J.ofAccess K w u g ∧
        (∀ p ∈ HitProgram.dictionary D ∪ range HitProgram.extreme,
          J.junctions D K w u p g) := by
  sorry

def SlitJourney.seedSeam (J : SlitJourney) (D : HitBook) (K : ℝ)
    (w : Word) (u : ℂ) (g : HField) :=
  let C := J.copies ⟨0,Nat.zero_lt_succ _⟩
  let X := fullLift K w u g
  let W := fun p => strictLift D K w u p g
  let A := HitProgram.dictionary D
  (∀ p ∈ A ∪ {HitProgram.extreme .left},
    C.source ∈ (W p).trace ∧
    ∀ B ∈ (geometricBanks K w u g).disks,
      X.firstTime {C.source} ≤ B.first X →
        ((W p).through {C.source}).trace ∩ B.U ≠ ∅) ∧
  closure (⋃ p ∈ A, ((W p).through {C.source}).trace) =
    (X.after (X.through {C.source})).trace

/-- 69.4. The seam is shared by all the designated programs,
including the case in which it is their seed. -/
theorem n69_4 (D : HitBook) (K : ℝ) (w : Word) (u : ℂ)
    (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) (hD : D.forProfile w u) :
    ∀ᵐ g ∂w.field K, lowerFirstGenuine K w u g →
      ∃ J : SlitJourney, J.ofAccess K w u g ∧
        J.seedSeam D K w u g := by
  sorry

end IGBlueprint
