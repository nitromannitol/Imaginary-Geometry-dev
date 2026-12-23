import IGBlueprint.S77SupportData
import IGBlueprint.S30AccessData

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- The outer trajectories have been observed with their real
marks. The attachment times are not coordinates of this data. -/
structure OuterObservation where
  paths : DirectedPair
  diskChart : SphereMap
  receivers : Bool → Set ℝ
  boundary : Steps
  offsets : Bool → ℤ
  seeds : Bool → ℂ
  auxiliary : Bool → Window

namespace OuterObservation

def region (M : OuterObservation) :=
  connectedComponentIn ((M.paths.1.trace ∪ M.paths.2.trace)ᶜ) (pt 0)

def good (M : OuterObservation) :=
  M.diskChart (pt 0) = pt 0 ∧ Extended M.diskChart disc M.region ∧
    0 < (deriv (localCoord M.diskChart) 0).re ∧
    (deriv (localCoord M.diskChart) 0).im = 0 ∧
    (∀ j, ∃ a b : ℝ, a < b ∧ M.receivers j = Ioo a b) ∧
    Disjoint (cis '' M.receivers false) (cis '' M.receivers true) ∧
    (∀ j, M.seeds j ∈ points (M.auxiliary j)) ∧
    Disjoint (points (M.auxiliary false)) (points (M.auxiliary true))

def append (M : OuterObservation) (B : DirectedPair) :=
  (B.1.join (M.paths.1.between B.1.finish pole),
   B.2.join (M.paths.2.between B.2.finish pole))

end OuterObservation

instance : MeasurableSpace OuterObservation := observed fun M : OuterObservation =>
  (M.paths,M.diskChart,M.receivers,M.boundary.value,M.offsets,M.seeds)

/-- The stub records the actual logarithmic capacity cut and its
two accesses in the normalized annulus. -/
structure AnnularCut where
  outer : OuterObservation
  stub : Curve
  time : ℝ
  modulus : ℝ
  map : SphereMap
  driver : ℝ
  force : ℝ
  rightBank : Steps

namespace AnnularCut

def fill (I : AnnularCut) :=
  (connectedComponentIn I.stub.traceᶜ pole)ᶜ

def region (I : AnnularCut) := I.outer.region \ I.fill
def window (I : AnnularCut) := win (pt ⁻¹' I.region)
def ring (s : ℝ) := {z : ℂ | Real.exp (-s) < ‖z‖ ∧ ‖z‖ < 1}
def logPoint (I : AnnularCut) (z : ℂ) :=
  I.map (pt (Complex.exp (z-(I.modulus : ℂ))))
def separated (I : AnnularCut) := I.force-I.driver ∈ Ioo 0 fullTurn

def marked (I : AnnularCut) :=
  I.outer.good ∧ I.fill ⊆ I.outer.region ∧ IsCompact I.fill ∧
    0 < I.modulus ∧ Extended I.map (pt '' ring I.modulus) I.region ∧
    I.logPoint (I.driver*Complex.I) = I.stub.finish ∧
    I.force-I.driver ∈ Icc 0 fullTurn ∧
    ∃ e : PlaneRay, e.generated ∧ I.stub = e.prefixTo I.time

def oneEdge (I : AnnularCut) := pt '' {z : ℂ | z.re = I.modulus}
def base (_I : AnnularCut) := pt '' {z : ℂ | z.re = 0}
def strip (I : AnnularCut) := pt '' {z : ℂ | z.re ∈ Ioo 0 I.modulus}

def receive (I : AnnularCut) (s : Bool) :=
  {z ∈ I.oneEdge | ∃ a ∈ I.outer.receivers s,
    I.logPoint (value z) = I.outer.diskChart (cpt a) ∧
    |(value z).im-a-fullTurn*I.outer.offsets s| < π}

def start (I : AnnularCut) (s : Bool) := pt ((if s then I.force else I.driver)*Complex.I)

def extendedLine (A : Curve) (I : AnnularCut) : Passage :=
  ⟨univ,fun t => if t < 0 then value A.start+t else if t ≤ 1 then value (A.run t)
    else value A.finish+(t-1 : ℝ), 0, I.modulus⟩

def crossing (I : AnnularCut) (A : DirectedPair) :=
  let a := I.extendedLine A.1
  let b := I.extendedLine A.2
  (∀ s : Bool, let B := if s then A.2 else A.1
    B.Simple ∧ B.start = I.start s ∧ B.finish ∈ I.receive s ∧
      B.trace ⊆ closure I.strip ∧ B.firstTime I.oneEdge = 1 ∧
      ∀ j : ℤ, ∀ e : Bool, pt (deck j (value (I.start e))) ∉ B.openTrace) ∧
  Disjoint (A.1.trace \ {A.1.start})
    (pt '' (fun y : ℝ => y*Complex.I) '' Icc (I.force-fullTurn) I.force) ∧
  (∀ j : ℤ, let C := a.translate j
             let D := b.translate j
             C.lower D ∧ D.lower (a.translate (j+1)) ∧
               ¬ C.sharedAny D ∧ ¬ D.sharedAny (a.translate (j+1)))

def liftShift (A : Curve) (j : ℤ) := A.map (atInfinity (deck j))

/-- Complete a held pair at the left bank using its incident
arcs. For the other order take the nearest contacts to W. -/
def nearestBase (I : AnnularCut) (A : Curve) (s : Side) :=
  if s = .right then
    sSup {y ∈ Icc (I.force-fullTurn) I.driver |
      pt (y*Complex.I) ∈ (liftShift A (-1)).trace}
  else sInf {y ∈ Icc I.driver I.force | pt (y*Complex.I) ∈ A.trace}

def pieces (I : AnnularCut) (A : Curve) (second : Bool) : Curve × Curve :=
  if second then
    (((linePiece I.force I.driver).map (atInfinity (fun z => z*Complex.I))).join A,
     ((linePiece I.force (I.driver+fullTurn)).map (atInfinity (fun z => z*Complex.I))).join
       (liftShift A 1))
  else
    let B := liftShift A (-1)
    let u := I.nearestBase A .right
    let v := I.nearestBase A .left
    (((linePiece I.driver u).map (atInfinity (fun z => z*Complex.I))).join
       (B.between (pt (u*Complex.I)) B.finish),
     ((linePiece I.driver v).map (atInfinity (fun z => z*Complex.I))).join
       (A.between (pt (v*Complex.I)) A.finish))

def disks (I : AnnularCut) (A : Curve) (second : Bool) :=
  let (B,C) := I.pieces A second
  {D : Chamber | IsComp (I.strip \ (B.trace ∪ C.trace)) D.U ∧ D.marked ∧
    D.enter ∈ B.trace ∩ C.trace ∧
    D.leave ∈ (B.trace ∩ C.trace) ∪ I.oneEdge}

def word (p : PairParameters) (second : Bool) (I : AnnularCut) (A : Curve) (D : Chamber) :=
  let x := fun s => (value (InverseOn D.chart (closure half) (pt (I.nearestBase A s*Complex.I)))).re
  if second then p.word
  else if D.enter = I.start false then
    ⟨[(x .left,p.right)],[(x .right,p.left)]⟩
  else p.swap.word

def terminalWord (p : PairParameters) (second : Bool) (I : AnnularCut) (A : Curve)
    (D : Chamber) (w : Word) :=
  let v := word p second I A D
  w.legal ∧
    (∀ s r, 0 ≤ r → D.chart (realPt (s.sign*r)) ∉ I.oneEdge → w.cum s r = v.cum s r) ∧
    ∃ const : ℝ, ∃ arg : ℂ → ℝ, Lift H (localCoord D.chart) arg ∧
    ∀ x ∉ w.breaks, ∀ y : ℝ, D.chart (realPt x) = pt ((I.modulus : ℂ)+y*Complex.I) →
      let j : ℤ := ⌊y/fullTurn⌋
      let t := y-fullTurn*j
      t ∉ I.rightBank.changes →
        w.heights p.q x = I.rightBank.value t-j*p.r-chi p.q*arg x+const

def firstMatch (I : AnnularCut) (D : Chamber) (s : Bool) (B : Curve) :=
  let A := D.piece B
  A.finish ∈ I.receive s ∧ trueLanding I.oneEdge (I.receive s) A ∧
    ∃ u ∈ Ioo (0 : ℝ) 1, (A.part u 1).openTrace ⊆ D.U

def crossingKernel (I : AnnularCut) (p : PairParameters) (A : Curve)
    (second : Bool) (J : Measure Curve) :=
  let L := I.disks A second
  let S := {D ∈ L | Disjoint (closure D.U) I.oneEdge}
  ∃ ν : Measure Curve, IsProbabilityMeasure ν ∧
    (∃ G : Chamber → Curve → HField,
      (∀ D ∈ S, HasLawOn ν (fun B => ((D.piece B).map (InverseOn D.chart (closure half)),G D B))
        (paired p.q (word p second I A D))) ∧
      iIndepFun (fun D : S => fun B => (D.val.piece B,G D.val B)) ν) ∧
    (∃ D ∈ L, (closure D.U ∩ I.oneEdge).Nonempty ∧
      ∃ w : Word, terminalWord p second I A D w ∧
        let F := (inChart D.chart (chordal p.q w)).map (fun B => B.through I.oneEdge)
        Given ν (fun B => B.through {D.enter}) (fun B => B.after (B.through {D.enter}))
          (fun _ => F)) ∧
    (∀ᵐ B ∂ν, ∀ D ∈ S, ∀ C ∈ S, D ≠ C →
      D.prior C B ∨ C.prior D B) ∧
    let E := {B | (∃ D ∈ L, I.firstMatch D second B) ∧
      I.crossing (if second then (A,B) else (B,A))}
    0 < ν E ∧ J = normalize (ν.restrict E)

def twoRules (I : AnnularCut) (p : PairParameters) (J : Measure DirectedPair) :=
  IsProbabilityMeasure J ∧ (∀ᵐ x ∂J, I.crossing x) ∧
    Conditional J Prod.fst Prod.snd (fun A => I.crossingKernel p A true) ∧
    Conditional J Prod.snd Prod.fst (fun A => I.crossingKernel p A false)

end AnnularCut

instance : MeasurableSpace AnnularCut := observed fun I : AnnularCut =>
  (I.outer,I.stub,I.time,I.modulus,I.map,I.driver,I.force,I.rightBank.value)

def markedPrefix (I : AnnularCut) (A : Curve) :=
  I.stub = orderedPrefix A I.time ∧ singleTip A I.time

def logCrossing (I : AnnularCut) (s : Bool) (A : Curve) (B : Curve) :=
  let start := if s then I.logPoint (I.force*Complex.I) else I.stub.finish
  let cutPiece := A.part (A.firstTime {start}) (A.firstTime (frontier I.outer.region))
  B.map (I.logPoint ∘ value) = cutPiece ∧ B.start = I.start s

structure OuterTrial where
  observation : OuterObservation
  data : AnnularCut
  auxiliary : DirectedPair
  crossing : DirectedPair
  full : DirectedPair
  field : PlaneField
  test : Bool

instance : MeasurableSpace OuterTrial := observed fun T : OuterTrial =>
  (T.observation,T.data,T.auxiliary,T.crossing,T.full,T.field,T.test)

def OuterTrial.success (T : OuterTrial) :=
  T.observation = T.data.outer ∧ T.data.marked ∧ T.data.separated ∧
    markedPrefix T.data T.full.1 ∧ T.data.stub.finish ∉ T.full.2.trace ∧
    T.data.crossing T.crossing ∧
    logCrossing T.data false T.full.1 T.crossing.1 ∧
    logCrossing T.data true T.full.2 T.crossing.2 ∧
    (∀ j : Bool, let A := if j then T.auxiliary.2 else T.auxiliary.1
       let B := if j then T.full.2 else T.full.1
       A.Simple ∧ A.openTrace ⊆ onSphere (T.observation.auxiliary j) ∧
         A.start = pt (T.observation.seeds j) ∧ A.finish ∈ B.trace ∧
         Disjoint (A.trace \ {A.finish}) (T.full.1.trace ∪ T.full.2.trace)) ∧
    (let A := T.crossing.1.map (T.data.logPoint ∘ value)
     let B := T.crossing.2.map (T.data.logPoint ∘ value)
     let C := T.observation.append (A,B)
     C.1 = T.full.1.after (T.full.1.through {A.start}) ∧
     C.2 = T.full.2.after (T.full.2.through {B.start}))

def OuterTrial.remaining (T : OuterTrial) (s : Bool) :=
  T.data.region \ ((if s then T.full.2 else T.full.1).trace ∪
    T.auxiliary.1.trace ∪ T.auxiliary.2.trace)

def OuterTrial.localObserved (T : OuterTrial) :=
  T.observation.good ∧ T.data.marked ∧
    ∀ s : Bool, let A := if s then T.auxiliary.2 else T.auxiliary.1
      A.Simple ∧ A.start = pt (T.observation.seeds s) ∧
      A.openTrace ⊆ onSphere (T.observation.auxiliary s)

def OuterTrial.gaussianAfter (R : Measure OuterTrial) (p : PairParameters) (s : Bool) :=
  let J := R.restrict {T | T.localObserved}
  let F := fun T : OuterTrial =>
    (T.observation,T.data,T.auxiliary,if s then T.full.2 else T.full.1)
  ∃ m : OuterTrial → (ℂ → ℝ),
    GreenGiven J (readSigma J F) OuterTrial.field (fun T => regular ⊤ (m T))
      (fun T => pt ⁻¹' T.remaining s) ∧
    ∀ᵐ T ∂J, Harmonic (pt ⁻¹' T.remaining s) (m T) ∧
      ∀ y ∉ T.data.rightBank.changes,
        Tendsto (m T ∘ value ∘ T.data.logPoint)
          (𝓝[{z : ℂ | T.data.logPoint z ∈ T.remaining s}]
            ((T.data.modulus : ℂ)+y*Complex.I))
          (𝓝 (T.data.rightBank.value y + chi p.q *
            (deriv (localCoord (T.data.logPoint ∘ value)) ((T.data.modulus : ℂ)+y*Complex.I)).arg))

def OuterTrial.observationKernel (p : PairParameters) (R : Measure OuterTrial) :=
  let T := fun x : OuterTrial => x.data
  let S := R.restrict {x | x.success}
  (∀ s, gaussianAfter R p s) ∧
  (∀ᵐ x ∂R, x.observation.good → x.test = decide x.success) ∧
    Conditional (normalize S) T OuterTrial.crossing (fun I => I.twoRules p) ∧
    Conditional (normalize S) (fun x => (T x,x.full.1)) (fun x => x.crossing.2)
      (fun z M => ∃ A : Curve, logCrossing z.1 false z.2 A ∧ z.1.crossingKernel p A true M) ∧
    Conditional (normalize S) (fun x => (T x,x.full.2)) (fun x => x.crossing.1)
      (fun z M => ∃ A : Curve, logCrossing z.1 true z.2 A ∧ z.1.crossingKernel p A false M)

/-! ### 1. Conditions on one ribbon beside a closed set `R` -/

/-- Near each end the ribbon contains the sector of the complement of `R` through which its model leaves or arrives. -/
def sectorFull (B : Ribbon) (R : Region) : Prop :=
  IsOpen B.inner ∧ B.endFlanks ⊆ R ∧ ∃ ε > 0,
    (∀ᶠ t in 𝓝[>] (0 : ℝ), connectedComponentIn (sBall B.entry ε \ R) (B.model.run t) ⊆ B.inner) ∧
    (∀ᶠ t in 𝓝[<] (1 : ℝ), connectedComponentIn (sBall B.exit ε \ R) (B.model.run t) ⊆ B.inner)

/-- Near a flank point nothing of the complement of `R` is missing in the disk of the ribbon (igc-c5). -/
def flankFull (B : Ribbon) (R : Region) : Prop :=
  ∀ u ∈ closure half \ half, B.chart u ∈ B.endFlanks → ∃ δ > 0, ∀ᶠ x in 𝓝[half] u,
    connectedComponentIn (sBall (B.chart u) δ \ R) (B.chart x) ⊆ B.outer

/-- `endsFull` ties the access read by the chart at 0 and at the pole to the ends of the model (igc-c5). -/
def ribbonFull (B : Ribbon) (R : Region) : Prop := endsFull B ∧ sectorFull B R ∧ flankFull B R

/-! ### 2. First situation: two retained stubs of the first path -/

def innerFill (A : Curve) : Region := (connectedComponentIn A.traceᶜ pole)ᶜ
def outerFill (D : Curve) : Region := (connectedComponentIn D.traceᶜ (pt 0))ᶜ

def keepsStubs (A D : Curve) (j : ℤ) (x : DirectedPair) : Prop :=
  A.Prefix x.1 ∧ D.rev.Prefix x.1.rev ∧ x.1.visits A.finish = 1 ∧ x.1.visits D.start = 1 ∧
    A.finish ∉ x.2.trace ∧ D.start ∉ x.2.trace ∧
    middleTurns x.1 (x.1.firstTime {A.finish}) (x.1.firstTime {D.start}) = j ∧
    orderedLifts (heldLift x.1) (relativeLift (heldLift x.1) x.2) x

/-- The second path may visit its opening several times. Its exterior part begins at the LAST visit. -/
def Curve.lastTime (c : Curve) (x : Sph) : ℝ := sSup (c.times x)
def Curve.outerPart (c : Curve) (x y : Sph) : Curve := c.part (c.lastTime x) (c.firstTime {y})
/-- What the second path does inside the two filled stubs. -/
def Curve.pocketPart (c : Curve) (x y : Sph) : Curve × Curve :=
  (c.part 0 (c.lastTime x), c.part (c.firstTime {y}) 1)

def inStubRibbons (B C : Ribbon) (x : DirectedPair) : Prop :=
  B.confined (x.1.between B.entry B.exit) ∧ C.confined (x.2.outerPart C.entry C.exit)

def ribbonPair (B C : Ribbon) (A D : Curve) (j : ℤ) : Prop :=
  let R := A.trace ∪ D.trace
  B.valid ∧ C.valid ∧ ribbonFull B R ∧ ribbonFull C R ∧
    Disjoint B.outer C.outer ∧ Disjoint (B.outer ∪ C.outer) R ∧
    B.entry = A.finish ∧ B.exit = D.start ∧
    ∃ E F : Curve, E.trace ⊆ innerFill A ∧ F.trace ⊆ outerFill D ∧ E.finish = C.entry ∧ F.start = C.exit ∧
      keepsStubs A D j ((A.join B.model).join D, (E.join C.model).join F)

/-- Third part: the middle of the first path, the exterior part of the second one AND its pockets have a law equivalent
to a product. `Z` is the fixed law of the pockets. -/
def pairSupport (P : Measure DirectedPair) (A D : Curve) (j : ℤ) (p : PairParameters) : Prop :=
  Conditional P Prod.snd Prod.fst (fun Y M => ∀ X, keepsStubs A D j (X,Y) → supportAt M X) ∧
  Conditional P Prod.fst Prod.snd (fun X M => ∀ Y, keepsStubs A D j (X,Y) → supportAt M Y) ∧
  ∃ Z : Sph → Sph → Measure (Curve × Curve), (∀ a b, IsFiniteMeasure (Z a b)) ∧
    ∀ B C, ribbonPair B C A D j → Positive P {x | inStubRibbons B C x} →
      Equivalent ((P.restrict {x | inStubRibbons B C x}).map fun x =>
          (x.1.between B.entry B.exit, x.2.outerPart C.entry C.exit, x.2.pocketPart C.entry C.exit))
        ((B.reference p.q .bare).prod ((C.reference p.q p.word).prod (Z C.entry C.exit)))

/-! ### 3. Second situation: both paths end by a first attachment to the outer edge (used in 78.2) -/

def lands (I : AnnularCut) (B : Ribbon) (s : Bool) (A : Curve) : Prop :=
  A.start = B.entry ∧ A.openTrace ⊆ B.inner ∪ B.endFlanks ∧ trueLanding I.oneEdge (I.receive s) A

/-- Two ribbons in the strip, disjoint in the annulus, whose models form an admissible crossing. -/
def matchPair (I : AnnularCut) (B C : Ribbon) : Prop :=
  let R := I.base ∪ I.oneEdge
  B.valid ∧ C.valid ∧ ribbonFull B R ∧ ribbonFull C R ∧ B.outer ∪ C.outer ⊆ I.strip ∧
    (∀ j : ℤ, Disjoint B.outer (atInfinity (deck j) '' C.outer)) ∧
    (∀ j : ℤ, j ≠ 0 → Disjoint B.outer (atInfinity (deck j) '' B.outer) ∧
      Disjoint C.outer (atInfinity (deck j) '' C.outer)) ∧
    I.crossing (B.model, C.model)

/-- `M s B` is a fixed reference for path `s` in the ribbon `B`. For two laws with the same rules take the same `M`. -/
def matchSupport (P : Measure DirectedPair) (I : AnnularCut) (M : Bool → Ribbon → Measure Curve) : Prop :=
  Conditional P Prod.snd Prod.fst (fun Y K => ∀ X, I.crossing (X,Y) → supportAt K X) ∧
  Conditional P Prod.fst Prod.snd (fun X K => ∀ Y, I.crossing (X,Y) → supportAt K Y) ∧
  ∀ B C, matchPair I B C →
    IsFiniteMeasure (M false B) ∧ IsFiniteMeasure (M true C) ∧
    supportAt (M false B) B.model ∧ supportAt (M true C) C.model ∧
    (Positive P {x | lands I B false x.1 ∧ lands I C true x.2} →
      Equivalent (P.restrict {x | lands I B false x.1 ∧ lands I C true x.2}) ((M false B).prod (M true C)))

end IGBlueprint
