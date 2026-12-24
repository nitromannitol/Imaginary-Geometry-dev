import IGBlueprint.S77OrderedData
import IGBlueprint.S77SupportData
import IGBlueprint.S76LimitData
import IGBlueprint.S29ConesData
import IGBlueprint.S29BanksData
import IGBlueprint.Lib.N29_1W
import IGBlueprint.Lib.N4_3Rep
import IGBlueprint.Lib.N27_3_Flat
import IGBlueprint.Lib.N27_5ExitIdent
import IGBlueprint.Lib.N35_3ChartFree
import IGBlueprint.Lib.N77_4Arc
import IGBlueprint.Lib.N29_1X
import IGBlueprint.Lib.N77_4Narrow
import IGBlueprint.Lib.N77_4Band
import IGBlueprint.Lib.N77_4DeformCover
import IGBlueprint.Lib.N17_2Window
import IGBlueprint.Lib.N27_1PrefixState
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.CurveMeasCore
import IGBlueprint.Lib.N6_3OpeningSegment
import IGBlueprint.Lib.N31_6
import IGBlueprint.Lib.SphereTopology
import IGBlueprint.S30AccessData
import IGBlueprint.S60ShoreData
import IGBlueprint.Lib.N30_2Trace
import IGBlueprint.Lib.N28_2AccessBoundary
import IGBlueprint.Lib.N21_3ExtLog
import IGBlueprint.Lib.N27_4_DiskAtlas
import IGBlueprint.Lib.N14_1RecordRead
import IGBlueprint.Lib.N1_1Prefix
import IGBlueprint.Lib.N1_1Join
import IGBlueprint.Curves
import IGBlueprint.Geometry
import IGBlueprint.Lib.N1_1LiftMeas
import IGBlueprint.Lib.N17_2Chart

section Records
section File_S78AnnulusData


set_option autoImplicit false
noncomputable section Nc_S78AnnulusData

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

/-! ig-max, 23 December 2026: new records (question ig-78-records), `receive` as one lift, `ordered`, `matched`. NOT COMPILED BY ME.
Every field of a record is a real or complex number, an integer, a bit, a curve, a field, or a finite list of pairs of reals, and every field is
observed. What the fields determine (`diskChart`, `map`, `rightBank`, ...) is a definition with the old name. -/

/-- The outer trajectories have been observed with their real
marks. The attachment times are not coordinates of this data. -/
structure OuterObservation where
  /-- The two outer lines, each from its seed to infinity. -/
  paths : DirectedPair
  /-- Both ends of each receiver, as disk angles. -/
  receiverEnds : Bool → ℝ × ℝ
  /-- Places and sizes of the jumps of the outer datum over one turn of the disk angle. A jump at 0 gives the first value. -/
  jumps : Marks
  offsets : Bool → ℤ
  seeds : Bool → ℂ
  /-- Centre and radius of the two small disks. -/
  spots : Bool → ℂ × ℝ

instance : MeasurableSpace OuterObservation := observed fun M : OuterObservation =>
  (M.paths,M.receiverEnds,M.jumps,M.offsets,M.seeds,M.spots)

namespace OuterObservation

def region (M : OuterObservation) :=
  connectedComponentIn ((M.paths.1.trace ∪ M.paths.2.trace)ᶜ) (pt 0)

def receivers (M : OuterObservation) (s : Bool) : Set ℝ :=
  Ioo (M.receiverEnds s).1 (M.receiverEnds s).2

def auxiliary (M : OuterObservation) (s : Bool) : Window :=
  win (Metric.ball (M.spots s).1 (M.spots s).2)

/-- The outer datum as a step function of the disk angle in one turn. -/
def boundary (M : OuterObservation) : Steps where
  value := fun x => (M.jumps.map fun m => if m.1 ≤ x then m.2 else 0).sum
  changes := (M.jumps.map Prod.fst).toFinset

/-- The Riemann map of `region` with 0 ↦ 0 and positive derivative, `pole` outside the closed disc. -/
def diskChart (M : OuterObservation) : SphereMap :=
  Classical.epsilon fun f => f (pt 0) = pt 0 ∧ Extended f disc M.region ∧
    0 < (deriv (localCoord f) 0).re ∧ (deriv (localCoord f) 0).im = 0 ∧ ∀ z ∉ closure disc, f z = pole

def good (M : OuterObservation) :=
  M.paths.1.finish = pole ∧ M.paths.2.finish = pole ∧
  M.diskChart (pt 0) = pt 0 ∧ Extended M.diskChart disc M.region ∧
    0 < (deriv (localCoord M.diskChart) 0).re ∧
    (deriv (localCoord M.diskChart) 0).im = 0 ∧
    (∀ z ∉ closure disc, M.diskChart z = pole) ∧
    (∀ j, (M.receiverEnds j).1 < (M.receiverEnds j).2) ∧
    Disjoint (cis '' M.receivers false) (cis '' M.receivers true) ∧
    (∀ j, M.seeds j ∈ points (M.auxiliary j)) ∧
    Disjoint (points (M.auxiliary false)) (points (M.auxiliary true)) ∧
    (M.jumps.map Prod.fst).Pairwise (· < ·) ∧ ∀ m ∈ M.jumps, m.1 ∈ Ico 0 fullTurn

/-- Outer datum at the lifted disk angle `x`. One turn up subtracts `r`. -/
def height (p : PairParameters) (M : OuterObservation) (x : ℝ) :=
  M.boundary.value (x-fullTurn*(⌊x/fullTurn⌋ : ℤ)) - (⌊x/fullTurn⌋ : ℤ)*p.r

/-- The receivers are compatible (IG.tex 35461 and 35475). On the lifts given by `offsets` the second one lies above the first
and below its next copy, and each shows the height of a line of its own colour: the left side of a line that goes up, or the
right side of a line that goes down. -/
def matched (p : PairParameters) (M : OuterObservation) :=
  (∀ a ∈ M.receivers false, ∀ b ∈ M.receivers true,
    (b+fullTurn*M.offsets true)-(a+fullTurn*M.offsets false) ∈ Ioo 0 fullTurn) ∧
  ∀ s : Bool, ∃ c : ℝ, (c = π*chi p.q/2-lam p.q ∨ c = lam p.q-3*π*chi p.q/2) ∧
    ∀ a ∈ M.receivers s,
      let x := a+fullTurn*M.offsets s
      let u := x-fullTurn*(⌊x/fullTurn⌋ : ℤ)
      u ∈ Ioo 0 fullTurn → u ∉ M.boundary.changes → M.height p x + (if s then p.d else 0) = c

def append (M : OuterObservation) (B : DirectedPair) :=
  (B.1.join (M.paths.1.between B.1.finish pole),
   B.2.join (M.paths.2.between B.2.finish pole))

end OuterObservation

/-- The stub records the actual logarithmic capacity cut and its
two accesses in the normalized annulus. -/
structure AnnularCut where
  outer : OuterObservation
  stub : Curve
  time : ℝ
  modulus : ℝ
  driver : ℝ
  force : ℝ

instance : MeasurableSpace AnnularCut := observed fun I : AnnularCut =>
  (I.outer,I.stub,I.time,I.modulus,I.driver,I.force)

namespace AnnularCut

def fill (I : AnnularCut) :=
  (connectedComponentIn I.stub.traceᶜ pole)ᶜ

def region (I : AnnularCut) := I.outer.region \ I.fill
def window (I : AnnularCut) := win (pt ⁻¹' I.region)
def ring (s : ℝ) := {z : ℂ | Real.exp (-s) < ‖z‖ ∧ ‖z‖ < 1}
def openStrip (I : AnnularCut) : Set ℂ := {w | w.re ∈ Ioo 0 I.modulus}

/-- The map of the ring onto the region between the stub and the outer lines, `pole` outside the closed ring. It is turned so that
the outer edge at height 0 is the disk angle 0. -/
def map (I : AnnularCut) : SphereMap :=
  Classical.epsilon fun f => Extended f (pt '' ring I.modulus) I.region ∧
    Tendsto (fun w : ℂ => localCoord (InverseOn I.outer.diskChart disc)
        (value (f (pt (Complex.exp (w-(I.modulus : ℂ)))))))
      (𝓝[I.openStrip] (I.modulus : ℂ)) (𝓝 1) ∧
    ∀ z ∉ closure (pt '' ring I.modulus), f z = pole

def logPoint (I : AnnularCut) (z : ℂ) :=
  I.map (pt (Complex.exp (z-(I.modulus : ℂ))))
def separated (I : AnnularCut) := I.force-I.driver ∈ Ioo 0 fullTurn

def diskLog (I : AnnularCut) (w : ℂ) :=
  localCoord (InverseOn I.outer.diskChart disc) (value (I.logPoint w))

/-- The outer edge at height 0 is the disk angle 0, and every height of it reads a disk angle. -/
def fits (I : AnnularCut) :=
  Tendsto I.diskLog (𝓝[I.openStrip] (I.modulus : ℂ)) (𝓝 1) ∧
  (∀ z ∉ closure (pt '' ring I.modulus), I.map z = pole) ∧
  ∀ y ∈ Ioo 0 fullTurn, ∃ a ∈ Ioo 0 fullTurn,
    Tendsto I.diskLog (𝓝[I.openStrip] ((I.modulus : ℂ)+y*Complex.I)) (𝓝 (cis a))

/-- The driver is the height at which the ray's own driver reads the tip. -/
def readsTip (I : AnnularCut) (e : PlaneRay) :=
  Tendsto (fun w => value (e.j I.time (I.logPoint w))) (𝓝[I.openStrip] (I.driver*Complex.I))
    (𝓝 (cis (e.w I.time)))

def marked (I : AnnularCut) :=
  I.outer.good ∧ I.fill ⊆ I.outer.region ∧ IsCompact I.fill ∧
    0 < I.modulus ∧ Extended I.map (pt '' ring I.modulus) I.region ∧
    I.logPoint (I.driver*Complex.I) = I.stub.finish ∧
    I.force-I.driver ∈ Icc 0 fullTurn ∧
    (∃ e : PlaneRay, e.generated ∧ I.stub = e.prefixTo I.time ∧ I.readsTip e) ∧ I.fits

def γ (p : PairParameters) := p.r/fullTurn

/-- Logarithm of the disk coordinate along the strip, 0 at the outer edge at height 0. -/
def diskLift (I : AnnularCut) : ℂ → ℂ :=
  Classical.epsilon fun ζ => DifferentiableOn ℂ ζ I.openStrip ∧
    (∀ w ∈ I.openStrip, Complex.exp (ζ w) = I.diskLog w) ∧
    Tendsto ζ (𝓝[I.openStrip] (I.modulus : ℂ)) (𝓝 0)

/-- Continuous argument of its derivative, 0 at the same place. -/
def diskTurn (I : AnnularCut) : ℂ → ℝ :=
  Classical.epsilon fun a => Lift I.openStrip I.diskLift a ∧
    Tendsto a (𝓝[I.openStrip] (I.modulus : ℂ)) (𝓝 0)

/-- Disk angle read at height `y` of the outer edge, on the lift that is 0 at height 0. -/
def edgeAngle (I : AnnularCut) (y : ℝ) : ℝ :=
  (limUnder (𝓝[I.openStrip] ((I.modulus : ℂ)+y*Complex.I)) I.diskLift).im

/-- The outer datum over one turn of the outer edge. -/
def rightBank (I : AnnularCut) : Steps where
  value := fun y => if y ∈ Ioo 0 fullTurn then I.outer.boundary.value (I.edgeAngle y) else 0
  changes := insert 0 (I.outer.boundary.changes.image fun a =>
    Classical.epsilon fun y : ℝ => y ∈ Ico 0 fullTurn ∧ I.edgeAngle y = a)

def rightHeight (p : PairParameters) (I : AnnularCut) (y : ℝ) :=
  let n : ℤ := ⌊y/fullTurn⌋
  I.rightBank.value (y-fullTurn*n) - n*p.r

/-- At every height where `V` fills the strip near the outer edge, `u` has from inside the limit `rightHeight`. -/
def takesRight (p : PairParameters) (I : AnnularCut) (V : Set ℂ) (u : ℂ → ℝ) :=
  ∀ y : ℝ, y-fullTurn*(⌊y/fullTurn⌋ : ℤ) ∉ I.rightBank.changes →
    (∀ᶠ w in 𝓝[I.openStrip] ((I.modulus : ℂ)+y*Complex.I), w ∈ V) →
      Tendsto u (𝓝[I.openStrip] ((I.modulus : ℂ)+y*Complex.I)) (𝓝 (I.rightHeight p y))

def oneEdge (I : AnnularCut) := pt '' {z : ℂ | z.re = I.modulus}
def base (_I : AnnularCut) := pt '' {z : ℂ | z.re = 0}
def strip (I : AnnularCut) := pt '' {z : ℂ | z.re ∈ Ioo 0 I.modulus}

/-- ONE lift of the receiver: the disk angle, on the lift of `edgeAngle` moved back by `offsets` turns, is in the receiver. -/
def receive (I : AnnularCut) (s : Bool) :=
  {z ∈ I.oneEdge | I.edgeAngle (value z).im-fullTurn*I.outer.offsets s ∈ I.outer.receivers s}

def start (I : AnnularCut) (s : Bool) := pt ((if s then I.force else I.driver)*Complex.I)

def extendedLine (A : Curve) (I : AnnularCut) : Passage :=
  ⟨univ,fun t => if t < 0 then value A.start+t else if t ≤ 1 then value (A.run t)
    else value A.finish+(t-1 : ℝ), 0, I.modulus⟩

/-- All conditions on a crossing pair except the places of landing. -/
def ordered (I : AnnularCut) (A : DirectedPair) :=
  let a := I.extendedLine A.1
  let b := I.extendedLine A.2
  (∀ s : Bool, let B := if s then A.2 else A.1
    B.Simple ∧ B.start = I.start s ∧ B.finish ∈ I.oneEdge ∧
      B.trace ⊆ closure I.strip ∧ B.firstTime I.oneEdge = 1 ∧
      ∀ j : ℤ, ∀ e : Bool, pt (deck j (value (I.start e))) ∉ B.openTrace) ∧
  Disjoint (A.1.trace \ {A.1.start})
    (pt '' (fun y : ℝ => y*Complex.I) '' Icc (I.force-fullTurn) I.force) ∧
  (∀ j : ℤ, let C := a.translate j
             let D := b.translate j
             C.lower D ∧ D.lower (a.translate (j+1)) ∧
               ¬ C.sharedAny D ∧ ¬ D.sharedAny (a.translate (j+1)))

def crossing (I : AnnularCut) (A : DirectedPair) :=
  I.ordered A ∧ A.1.finish ∈ I.receive false ∧ A.2.finish ∈ I.receive true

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

/-- The part of the strip between the two lifts of the held path on both sides of the moving path. -/
def gap (I : AnnularCut) (A : Curve) (second : Bool) : Set ℂ :=
  let a := I.extendedLine A
  if second then a.above ∩ (a.translate 1).below else (a.translate (-1)).above ∩ a.below

def disks (I : AnnularCut) (A : Curve) (second : Bool) :=
  let (B,C) := I.pieces A second
  {D : Chamber | IsComp (I.strip \ (B.trace ∪ C.trace)) D.U ∧ D.marked ∧
    D.U ⊆ pt '' I.gap A second ∧ D.enter ∈ B.trace ∩ C.trace ∧
    (D.leave ∈ I.oneEdge ∨
      D.leave ∈ B.trace ∩ C.trace ∧ B.firstTime {D.enter} < B.firstTime {D.leave})}

def word (p : PairParameters) (second : Bool) (I : AnnularCut) (A : Curve) (D : Chamber) :=
  let x := fun s => (value (InverseOn D.chart (closure half) (pt (I.nearestBase A s*Complex.I)))).re
  if second then p.word
  else if D.enter = I.start false then
    ⟨[(x .left,p.right)],[(x .right,p.left)]⟩
  else p.swap.word

/-- The outer edge is straight. Seen from the last chamber its direction is π/2 on the right of the moving path
and -3π/2 on the left, so the heights are known exactly. The word may pass the threshold there. -/
def terminalWord (p : PairParameters) (second : Bool) (I : AnnularCut) (A : Curve)
    (D : Chamber) (w : Word) :=
  let v := word p second I A D
  w.ready ∧
    (∀ s r, 0 ≤ r → D.chart (realPt (s.sign*r)) ∉ I.oneEdge → w.cum s r = v.cum s r) ∧
    ∀ x ∉ w.breaks, ∀ y : ℝ, D.chart (realPt x) = pt ((I.modulus : ℂ)+y*Complex.I) →
      y-fullTurn*(⌊y/fullTurn⌋ : ℤ) ∉ I.rightBank.changes →
        w.heights p.q x = I.rightHeight p y + (if second then p.d else 0) -
          chi p.q*(if 0 < x then π/2 else -(3*π/2))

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
    (∀ᵐ B ∂ν, I.ordered (if second then (A,B) else (B,A))) ∧
    let E := {B | (∃ D ∈ L, I.firstMatch D second B) ∧
      I.crossing (if second then (A,B) else (B,A))}
    0 < ν E ∧ J = normalize (ν.restrict E)

def twoRules (I : AnnularCut) (p : PairParameters) (J : Measure DirectedPair) :=
  IsProbabilityMeasure J ∧ (∀ᵐ x ∂J, I.crossing x) ∧
    Conditional J Prod.fst Prod.snd (fun A => I.crossingKernel p A true) ∧
    Conditional J Prod.snd Prod.fst (fun A => I.crossingKernel p A false)

/-- lem:singlestub. The two banks of the stub read its terminal intervals in forward order: the first from the tip at
height `driver` down to the mark at height `force`, the second from the mark up to the tip at height `driver+2π`. The two
times at the mark are those of the contact, or both 0 at the initial end if there is no contact. -/
def stubMark (I : AnnularCut) : Prop :=
  ∃ m₁ m₂ : ℝ → ℝ,
    (ContinuousOn m₁ (Icc I.driver I.force) ∧ AntitoneOn m₁ (Icc I.driver I.force) ∧ m₁ I.driver = 1 ∧
      ∀ y ∈ Icc I.driver I.force,
        m₁ y ∈ Icc (0 : ℝ) 1 ∧ I.logPoint (y*Complex.I) = I.stub.run (m₁ y)) ∧
    (ContinuousOn m₂ (Icc I.force (I.driver+fullTurn)) ∧ MonotoneOn m₂ (Icc I.force (I.driver+fullTurn)) ∧
      m₂ (I.driver+fullTurn) = 1 ∧
      ∀ y ∈ Icc I.force (I.driver+fullTurn),
        m₂ y ∈ Icc (0 : ℝ) 1 ∧ I.logPoint (y*Complex.I) = I.stub.run (m₂ y)) ∧
    (m₁ I.force ≠ m₂ I.force ∨ (m₁ I.force = 0 ∧ m₂ I.force = 0))

end AnnularCut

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
  T.observation = T.data.outer ∧ T.data.marked ∧ T.data.separated ∧ T.data.stubMark ∧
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
  T.data.region \ (if s then T.full.2 else T.full.1).trace

def OuterTrial.localObserved (T : OuterTrial) :=
  T.observation = T.data.outer ∧ T.data.marked

/-- `field` is the regular disk field read at the physical point, as in `AnnularCut.gaussian`, and 0 outside the region.
`s` is the held path. The attachment of the moving path is not observed. -/
def OuterTrial.gaussianAfter (R : Measure OuterTrial) (p : PairParameters) (s : Bool) :=
  let F := fun T : OuterTrial => (T.observation,T.data,if s then T.full.2 else T.full.1)
  (∀ᵐ T ∂ R, T.localObserved) ∧ ∃ m : OuterTrial → (ℂ → ℝ),
    GreenGiven R (readSigma R F) OuterTrial.field (fun T => regular ⊤ (m T))
      (fun T => pt ⁻¹' T.remaining s) ∧
    ∀ᵐ T ∂ R, Harmonic (pt ⁻¹' T.remaining s) (m T) ∧
      T.data.takesRight p {w | T.data.logPoint w ∈ T.remaining s}
        (fun w => m T (value (T.data.logPoint w)) - AnnularCut.γ p*(T.data.diskLift w).im -
          chi p.q*T.data.diskTurn w)

/-- The bit is the success event up to a null set. All events below are written with the bit, so they are measurable. -/
def OuterTrial.tested (R : Measure OuterTrial) := ∀ᵐ x ∂ R, (x.test = true ↔ x.success)

/-- Each order has its own local observation `Q`, with the same law on success. -/
def OuterTrial.observationKernel (p : PairParameters) (R : Measure OuterTrial) :=
  let T := fun x : OuterTrial => x.data
  let S := R.restrict {x | x.test = true}
  (∀ s, ∃ Q : Measure OuterTrial, gaussianAfter Q p s ∧ tested Q ∧
      Q.restrict {x | x.test = true} = S) ∧
  tested R ∧ (∀ᵐ x ∂S, x.observation.matched p) ∧
    Conditional (normalize S) T OuterTrial.crossing (fun I => I.twoRules p) ∧
    Conditional (normalize S) (fun x => (T x,x.full.1)) (fun x => x.crossing.2)
      (fun z M => ∃ A : Curve, logCrossing z.1 false z.2 A ∧ z.1.crossingKernel p A true M) ∧
    Conditional (normalize S) (fun x => (T x,x.full.2)) (fun x => x.crossing.1)
      (fun z M => ∃ A : Curve, logCrossing z.1 true z.2 A ∧ z.1.crossingKernel p A false M)

/-- `R'` is the experiment `R` with a cut of modulus above `D`. Observation and paths have the same law on success. -/
def OuterTrial.deeper (p : PairParameters) (R R' : Measure OuterTrial) (D : ℝ) :=
  IsFiniteMeasure R' ∧ OuterTrial.observationKernel p R' ∧
    (∀ᵐ x ∂ R', x.test = true → D < x.data.modulus) ∧
    (R'.restrict {x | x.test = true}).map (fun x => (x.observation,x.full)) =
      (R.restrict {x | x.test = true}).map (fun x => (x.observation,x.full))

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

end Nc_S78AnnulusData
end File_S78AnnulusData
end Records

section N77_4Chain

/-!
77.4, joining crossing arcs (IG.tex, lem:openprop, the deformation on arcs): any two good pairs are
joined by changing one arc at a time, keeping the ends. The planar lemma (an arc strictly between two disjoint closed
half-strip sets) is taken as a hypothesis. The next `r`-arc lies between the previous one and its
translates and between two translates of the target; a notch at each end keeps it off its own
translate, and lets it keep the end of the previous arc.
-/

set_option autoImplicit false
open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N77_4Chain
open IGBlueprint IGBlueprint.Lib.N29_1

noncomputable section

/-- The arc in logarithmic coordinates, continued by horizontal rays. -/
def xline (m : ℝ) (A : Curve) : Passage :=
  ⟨univ, fun t => if t < 0 then value A.start+t else if t ≤ 1 then value (A.run t)
    else value A.finish+(t-1 : ℝ), 0, m⟩

def oneEdge (m : ℝ) : Set Sph := pt '' {z : ℂ | z.re = m}
def strip (m : ℝ) : Set Sph := pt '' {z : ℂ | z.re ∈ Ioo 0 m}
def start (a b : ℝ) (s : Bool) : Sph := pt (((if s then b else a : ℝ) : ℂ) * Complex.I)

/-- A lift moved by `i` turns (the words of `Passage.translate`, without its module). -/
def tr (a : Passage) (i : ℤ) : Passage := {a with pos := deck i ∘ a.pos}

/-- One lift below another (the words of `Passage.lower`). -/
def low (a b : Passage) : Prop :=
  a.below ⊆ b.below ∧ b.above ⊆ a.above ∧
    range a.pos ⊆ closure b.below ∧ range b.pos ⊆ closure a.above

/-- The conditions of a crossing pair except the places of landing. -/
def Ordered (m a b : ℝ) (A : (Curve × Curve)) : Prop :=
  let p := xline m A.1
  let q := xline m A.2
  (∀ s : Bool, let B := if s then A.2 else A.1
    B.Simple ∧ B.start = start a b s ∧ B.finish ∈ oneEdge m ∧
      B.trace ⊆ closure (strip m) ∧ B.firstTime (oneEdge m) = 1 ∧
      ∀ j : ℤ, ∀ e : Bool, pt (deck j (value (start a b e))) ∉ B.openTrace) ∧
  Disjoint (A.1.trace \ {A.1.start})
    (pt '' (fun y : ℝ => (y : ℂ)*Complex.I) '' Icc (b-fullTurn) b) ∧
  (∀ j : ℤ, let C := tr p j
             let D := tr q j
             low C D ∧ low D (tr p (j+1)) ∧
               ¬ C.sharedAny D ∧ ¬ D.sharedAny (tr p (j+1)))

/-- A crossing pair with open traces in the open strip and off all translates of each other. -/
def Good (m a b : ℝ) (E : Bool → Set Sph) (A : Curve × Curve) : Prop :=
  (Ordered m a b A ∧ A.1.finish ∈ E false ∧ A.2.finish ∈ E true) ∧
    A.1.openTrace ⊆ strip m ∧ A.2.openTrace ⊆ strip m ∧
    ∀ j : ℤ, Disjoint A.1.openTrace (atInfinity (deck j) '' A.2.openTrace)

/-! ## Lines of the strip -/

/-- A proper line which is a horizontal ray at height `h` on the left and at height `e` on the right. -/
structure Line (m : ℝ) (f : ℝ → ℂ) (h e : ℝ) : Prop where
  proper : ProperLine f
  left : ∀ t : ℝ, t ≤ 0 → f t = (h : ℂ) * Complex.I + (t : ℂ)
  right : ∀ t : ℝ, 1 ≤ t → f t = (m : ℂ) + (e : ℂ) * Complex.I + ((t-1 : ℝ) : ℂ)
  mid : ∀ t ∈ Ioo (0:ℝ) 1, (f t).re ∈ Ioo 0 m

def D (j : ℤ) (f : ℝ → ℂ) : ℝ → ℂ := deck j ∘ f

/-- `f` lies under `g`. -/
def Lt (f g : ℝ → ℂ) : Prop := range f ⊆ downSet g

theorem deck_re (k : ℤ) (w : ℂ) : (deck k w).re = w.re := by simp [deck]
theorem deck_im (k : ℤ) (w : ℂ) : (deck k w).im = w.im + fullTurn * k := by simp [deck]
theorem deck_zero (w : ℂ) : deck 0 w = w := by simp [deck]
theorem deck_deck (j k : ℤ) (w : ℂ) : deck j (deck k w) = deck (j+k) w := by
  simp only [deck]; push_cast; ring
theorem cont_deck (j : ℤ) : Continuous (deck j) := by
  unfold deck; exact continuous_id.add continuous_const
theorem D_D (j k : ℤ) (f : ℝ → ℂ) : D j (D k f) = D (j+k) f := by
  funext t; exact deck_deck j k (f t)
theorem D_zero (f : ℝ → ℂ) : D 0 f = f := by funext t; exact deck_zero (f t)

theorem fullTurn_pos : 0 < fullTurn := by unfold fullTurn; positivity
theorem one_lt_half : (4:ℝ) < fullTurn := by
  unfold fullTurn; linarith [Real.pi_gt_three]

theorem Line.translate {m : ℝ} {f : ℝ → ℂ} {h e : ℝ} (hf : Line m f h e) (j : ℤ) :
    Line m (D j f) (h + fullTurn * j) (e + fullTurn * j) where
  proper :=
    { cont := (cont_deck j).comp hf.proper.cont
      inj := fun x y hxy => hf.proper.inj (add_right_cancel (b := fullTurn * j * Complex.I) hxy)
      lo := by
        have : Complex.re ∘ D j f = Complex.re ∘ f := by funext t; exact deck_re j (f t)
        rw [this]; exact hf.proper.lo
      hi := by
        have : Complex.re ∘ D j f = Complex.re ∘ f := by funext t; exact deck_re j (f t)
        rw [this]; exact hf.proper.hi }
  left t ht := by
    change deck j (f t) = _
    rw [hf.left t ht]; unfold deck; push_cast; ring
  right t ht := by
    change deck j (f t) = _
    rw [hf.right t ht]; unfold deck; push_cast; ring
  mid t ht := by
    change (deck j (f t)).re ∈ _
    rw [deck_re]; exact hf.mid t ht

theorem Line.zero {m : ℝ} {f : ℝ → ℂ} {h e : ℝ} (hf : Line m f h e) : f 0 = (h:ℂ) * Complex.I := by
  rw [hf.left 0 le_rfl]; simp

theorem Line.one {m : ℝ} {f : ℝ → ℂ} {h e : ℝ} (hf : Line m f h e) :
    f 1 = (m:ℂ) + (e:ℂ) * Complex.I := by
  rw [hf.right 1 le_rfl]; simp

/-- The point of a line at a given real part outside the strip. -/
theorem Line.cases {m : ℝ} {f : ℝ → ℂ} {h e : ℝ} (hf : Line m f h e) (hm : 0 < m) (t : ℝ) :
    (t ≤ 0 ∧ (f t).re = t ∧ (f t).im = h) ∨ (1 ≤ t ∧ (f t).re = m + (t-1) ∧ (f t).im = e) ∨
      (t ∈ Ioo (0:ℝ) 1 ∧ (f t).re ∈ Ioo 0 m) := by
  rcases le_or_gt t 0 with h0 | h0
  · refine Or.inl ⟨h0, ?_, ?_⟩ <;> rw [hf.left t h0] <;> simp
  rcases le_or_gt 1 t with h1 | h1
  · refine Or.inr (Or.inl ⟨h1, ?_, ?_⟩) <;> rw [hf.right t h1] <;> simp
  · exact Or.inr (Or.inr ⟨⟨h0, h1⟩, hf.mid t ⟨h0, h1⟩⟩)

theorem Line.disj {m : ℝ} {f g : ℝ → ℂ} {h e h' e' : ℝ} (hf : Line m f h e) (hg : Line m g h' e')
    (hm : 0 < m) (hh : h ≠ h') (he : e ≠ e') (hmid : Disjoint (f '' Ioo 0 1) (g '' Ioo 0 1)) :
    Disjoint (range f) (range g) := by
  rw [disjoint_left]
  rintro z ⟨t, rfl⟩ ⟨u, hu⟩
  have hre := congrArg Complex.re hu
  have him := congrArg Complex.im hu
  rcases hf.cases hm t with ⟨ht, a1, a2⟩ | ⟨ht, a1, a2⟩ | ⟨ht, a1⟩ <;>
    rcases hg.cases hm u with ⟨hu', b1, b2⟩ | ⟨hu', b1, b2⟩ | ⟨hu', b1⟩
  · exact hh (by rw [← a2, ← b2, him])
  · linarith
  · linarith [b1.1]
  · linarith
  · exact he (by rw [← a2, ← b2, him])
  · linarith [b1.2]
  · linarith [a1.1]
  · linarith [a1.2]
  · exact disjoint_left.1 hmid ⟨t, ht, rfl⟩ ⟨u, hu', hu⟩

theorem lines_lower {f g : ℝ → ℂ} (hf : ProperLine f) (hg : ProperLine g)
    (hd : Disjoint (range f) (range g)) (M a b : ℝ)
    (hfr : ∀ t, M < (f t).re → (f t).im = a) (hgr : ∀ t, M < (g t).re → (g t).im = b) (hab : a < b) :
    downSet f ⊆ downSet g ∧ upSet g ⊆ upSet f ∧ range f ⊆ downSet g ∧ range g ⊆ upSet f := by
  have at_re : ∀ {k : ℝ → ℂ}, ProperLine k → ∀ x : ℝ, ∃ t, (k t).re = x := by
    intro k hk x
    obtain ⟨t₁, h₁⟩ := (hk.lo.eventually (eventually_lt_atBot x)).exists
    obtain ⟨t₂, h₂⟩ := (hk.hi.eventually (eventually_gt_atTop x)).exists
    obtain ⟨t, ht⟩ := intermediate_value_univ t₁ t₂ (Complex.continuous_re.comp hk.cont)
      ⟨le_of_lt h₁, le_of_lt h₂⟩
    exact ⟨t, ht⟩
  obtain ⟨t0, ht0⟩ := at_re hf (M+1)
  obtain ⟨u0, hu0⟩ := at_re hg (M+1)
  have ha : (f t0).im = a := hfr t0 (by rw [ht0]; linarith)
  have hb : (g u0).im = b := hgr u0 (by rw [hu0]; linarith)
  have hq : g u0 ∈ upSet f := by
    refine hf.mem_upSet_of_ray fun t ht ⟨v, hv⟩ => ?_
    have hre : (f v).re = M+1 := by rw [hv]; simp [hu0]
    have him := hfr v (by rw [hre]; linarith)
    rw [hv] at him
    simp [hb] at him
    linarith
  have hp : f t0 ∈ downSet g := by
    refine hg.mem_downSet_of_ray fun t ht ⟨v, hv⟩ => ?_
    have hre : (g v).re = M+1 := by rw [hv]; simp [ht0]
    have him := hgr v (by rw [hre]; linarith)
    rw [hv] at him
    simp [ha] at him
    linarith
  obtain ⟨hUf, hDf, hdf, hcf, -, hPDf, ⟨Y1, hY1⟩, ⟨Z1, hZ1⟩⟩ := hf.sides
  obtain ⟨hUg, hDg, hdg, hcg, hPUg, -, ⟨Y2, hY2⟩, ⟨Z2, hZ2⟩⟩ := hg.sides
  have hfg : range f ⊆ (range g)ᶜ := fun z hz => disjoint_left.1 hd hz
  have hgf : range g ⊆ (range f)ᶜ := fun z hz => disjoint_right.1 hd hz
  have h1 : range g ⊆ upSet f :=
    (isPreconnected_range hg.cont).subset_left_of_subset_union hUf hDf hdf (hcf ▸ hgf) ⟨g u0, ⟨u0, rfl⟩, hq⟩
  have h2 : range f ⊆ downSet g :=
    (isPreconnected_range hf.cont).subset_right_of_subset_union hUg hDg hdg (hcg ▸ hfg) ⟨f t0, ⟨t0, rfl⟩, hp⟩
  refine ⟨?_, ?_, h2, h1⟩
  · refine hPDf.subset_right_of_subset_union hUg hDg hdg ?_ ?_
    · rw [hcg]
      rintro z hz ⟨u, rfl⟩
      exact Set.disjoint_left.1 hdf (h1 ⟨u, rfl⟩) hz
    · exact ⟨((min Z1 Z2 : ℝ) : ℂ) * Complex.I, hZ1 _ (min_le_left _ _), hZ2 _ (min_le_right _ _)⟩
  · refine hPUg.subset_left_of_subset_union hUf hDf hdf ?_ ?_
    · rw [hcf]
      rintro z hz ⟨t, rfl⟩
      exact Set.disjoint_left.1 hdg hz (h2 ⟨t, rfl⟩)
    · exact ⟨((max Y1 Y2 : ℝ) : ℂ) * Complex.I, hY2 _ (le_max_right _ _), hY1 _ (le_max_left _ _)⟩

theorem Line.right_height {m : ℝ} {f : ℝ → ℂ} {h e : ℝ} (hf : Line m f h e) (hm : 0 < m) :
    ∀ t, m < (f t).re → (f t).im = e := by
  intro t ht
  rcases hf.cases hm t with ⟨h0, a1, -⟩ | ⟨-, -, a2⟩ | ⟨-, a1⟩
  · linarith
  · exact a2
  · linarith [a1.2]

theorem Lt.of_disj {m : ℝ} {f g : ℝ → ℂ} {h e h' e' : ℝ} (hf : Line m f h e) (hg : Line m g h' e')
    (hm : 0 < m) (hd : Disjoint (range f) (range g)) (he : e < e') : Lt f g :=
  (lines_lower hf.proper hg.proper hd m e e' (hf.right_height hm) (hg.right_height hm) he).2.2.1

theorem Lt.disj {f g : ℝ → ℂ} (hg : ProperLine g) (hl : Lt f g) : Disjoint (range f) (range g) := by
  rw [disjoint_left]
  intro z hz hz'
  have h1 := hl hz
  have h2 : z ∈ (range g)ᶜ := hg.sides.2.2.2.1 ▸ Or.inr h1
  exact h2 hz'

/-- What the order gives. -/
theorem Lt.all {m : ℝ} {f g : ℝ → ℂ} {h e h' e' : ℝ} (hf : Line m f h e) (hg : Line m g h' e')
    (hm : 0 < m) (hl : Lt f g) :
    e < e' ∧ downSet f ⊆ downSet g ∧ upSet g ⊆ upSet f ∧ range g ⊆ upSet f := by
  have hd := hl.disj hg.proper
  have hlt : e < e' := by
    rcases lt_trichotomy e e' with h1 | h1 | h1
    · exact h1
    · exfalso
      refine disjoint_left.1 hd ⟨2, rfl⟩ ⟨2, ?_⟩
      rw [hg.right 2 (by norm_num), hf.right 2 (by norm_num), h1]
    · exfalso
      have H := lines_lower hg.proper hf.proper hd.symm m e' e (hg.right_height hm)
        (hf.right_height hm) h1
      exact disjoint_left.1 hg.proper.sides.2.2.1 (H.2.2.2 ⟨0, rfl⟩) (hl ⟨0, rfl⟩)
  have H := lines_lower hf.proper hg.proper hd m e e' (hf.right_height hm) (hg.right_height hm) hlt
  exact ⟨hlt, H.1, H.2.1, H.2.2.2⟩

theorem Lt.of_above {m : ℝ} {f g : ℝ → ℂ} {h e h' e' : ℝ} (hf : Line m f h e) (hg : Line m g h' e')
    (hm : 0 < m) (hs : range g ⊆ upSet f) : Lt f g := by
  have hd : Disjoint (range f) (range g) := by
    rw [disjoint_left]
    intro z hz hz'
    have h2 : z ∈ (range f)ᶜ := hf.proper.sides.2.2.2.1 ▸ Or.inl (hs hz')
    exact h2 hz
  refine Lt.of_disj hf hg hm hd ?_
  rcases lt_trichotomy e e' with h1 | h1 | h1
  · exact h1
  · exfalso
    refine disjoint_left.1 hd ⟨2, rfl⟩ ⟨2, ?_⟩
    rw [hg.right 2 (by norm_num), hf.right 2 (by norm_num), h1]
  · exfalso
    have H := lines_lower hg.proper hf.proper hd.symm m e' e (hg.right_height hm)
      (hf.right_height hm) h1
    exact disjoint_left.1 hf.proper.sides.2.2.1 (hs ⟨0, rfl⟩) (H.2.2.1 ⟨0, rfl⟩)

theorem Lt.trans {m : ℝ} {f g k : ℝ → ℂ} {h' e' h'' e'' : ℝ} (hg : Line m g h' e')
    (hk : Line m k h'' e'') (hm : 0 < m) (h1 : Lt f g) (h2 : Lt g k) : Lt f k :=
  Subset.trans h1 (Lt.all hg hk hm h2).2.1

/-! ## Translation of the sides -/

theorem up_deck {f : ℝ → ℂ} (hf : ProperLine f) (hg : ∀ j, ProperLine (D j f)) (j : ℤ) {z : ℂ}
    (hz : z ∈ upSet f) : deck j z ∈ upSet (D j f) := by
  obtain ⟨-, -, -, hcov, hpc, -, ⟨Y, hY⟩, -⟩ := hf.sides
  obtain ⟨hU, hDn, hdisj, hcov', -, -, ⟨Y', hY'⟩, -⟩ := (hg j).sides
  have hsub : deck j '' upSet f ⊆ upSet (D j f) ∪ downSet (D j f) := by
    rw [hcov']
    rintro _ ⟨w, hw, rfl⟩ ⟨t, ht⟩
    have h1 : f t = w := add_right_cancel (b := fullTurn * j * Complex.I) ht
    have h2 : w ∈ (range f)ᶜ := hcov ▸ Or.inl hw
    exact h2 ⟨t, h1⟩
  refine (hpc.image _ (cont_deck j).continuousOn).subset_left_of_subset_union hU hDn hdisj hsub
    ?_ ⟨z, hz, rfl⟩
  set y := max Y (Y' - fullTurn * j)
  refine ⟨deck j ((y:ℂ) * Complex.I), ⟨_, hY y (le_max_left _ _), rfl⟩, ?_⟩
  have e1 : deck j ((y:ℂ) * Complex.I) = ((y + fullTurn * j : ℝ) : ℂ) * Complex.I := by
    unfold deck; push_cast; ring
  rw [e1]
  exact hY' _ (by have := le_max_right Y (Y' - fullTurn * j); linarith)

theorem down_deck {f : ℝ → ℂ} (hf : ProperLine f) (hg : ∀ j, ProperLine (D j f)) (j : ℤ) {z : ℂ}
    (hz : z ∈ downSet f) : deck j z ∈ downSet (D j f) := by
  obtain ⟨-, -, -, hcov, -, hpc, -, ⟨Y, hY⟩⟩ := hf.sides
  obtain ⟨hU, hDn, hdisj, hcov', -, -, -, ⟨Y', hY'⟩⟩ := (hg j).sides
  have hsub : deck j '' downSet f ⊆ upSet (D j f) ∪ downSet (D j f) := by
    rw [hcov']
    rintro _ ⟨w, hw, rfl⟩ ⟨t, ht⟩
    have h1 : f t = w := add_right_cancel (b := fullTurn * j * Complex.I) ht
    have h2 : w ∈ (range f)ᶜ := hcov ▸ Or.inr hw
    exact h2 ⟨t, h1⟩
  refine (hpc.image _ (cont_deck j).continuousOn).subset_right_of_subset_union hU hDn hdisj hsub
    ?_ ⟨z, hz, rfl⟩
  set y := min Y (Y' - fullTurn * j)
  refine ⟨deck j ((y:ℂ) * Complex.I), ⟨_, hY y (min_le_left _ _), rfl⟩, ?_⟩
  have e1 : deck j ((y:ℂ) * Complex.I) = ((y + fullTurn * j : ℝ) : ℂ) * Complex.I := by
    unfold deck; push_cast; ring
  rw [e1]
  exact hY' _ (by have := min_le_right Y (Y' - fullTurn * j); linarith)

theorem Lt.shift {m : ℝ} {f g : ℝ → ℂ} {h e : ℝ} (hg : Line m g h e) (hl : Lt f g) (j : ℤ) :
    Lt (D j f) (D j g) := by
  rintro _ ⟨t, rfl⟩
  exact down_deck hg.proper (fun k => (hg.translate k).proper) j (hl ⟨t, rfl⟩)

/-- Shifting a relation between two translates. -/
theorem Lt.shift' {m : ℝ} {f g : ℝ → ℂ} {h e : ℝ} (hg : Line m g h e) {i k : ℤ}
    (hl : Lt (D i f) (D k g)) (j i' k' : ℤ) (hi : j + i = i') (hk : j + k = k') :
    Lt (D i' f) (D k' g) := by
  have := Lt.shift (hg.translate k) hl j
  rwa [D_D, D_D, hi, hk] at this

/-- The translates of a line which lies over its predecessor are increasing. -/
theorem Lt.iterate {m : ℝ} {f : ℝ → ℂ} {h e : ℝ} (hf : Line m f h e) (hm : 0 < m)
    (hs : Lt (D (-1) f) f) {i k : ℤ} (hik : i < k) : Lt (D i f) (D k f) := by
  have step : ∀ n : ℤ, Lt (D n f) (D (n+1) f) := by
    intro n
    have h0 : Lt (D (-1) f) (D 0 f) := by rwa [D_zero]
    exact Lt.shift' hf h0 (n+1) n (n+1) (by ring) (by ring)
  have : ∀ n : ℕ, Lt (D i f) (D (i + 1 + n) f) := by
    intro n
    induction n with
    | zero => simpa using step i
    | succ n ih =>
      have e1 : i + 1 + ((n+1 : ℕ) : ℤ) = (i+1+n) + 1 := by push_cast; ring
      rw [e1]
      exact Lt.trans (hf.translate _) (hf.translate _) hm ih (step _)
  have e2 : k = i + 1 + ((k - i - 1).toNat : ℤ) := by
    rw [Int.toNat_of_nonneg (by omega)]; ring
  rw [e2]; exact this _

theorem Lt.iterate_le {m : ℝ} {f : ℝ → ℂ} {h e : ℝ} (hf : Line m f h e) (hm : 0 < m)
    (hs : Lt (D (-1) f) f) {g : ℝ → ℂ} {i k : ℤ} (hik : i ≤ k) (hg : Lt g (D i f)) :
    Lt g (D k f) := by
  rcases eq_or_lt_of_le hik with h1 | h1
  · rwa [← h1]
  · exact Lt.trans (hf.translate _) (hf.translate _) hm hg (Lt.iterate hf hm hs h1)

theorem Lt.le_iterate {m : ℝ} {f : ℝ → ℂ} {h e : ℝ} (hf : Line m f h e) (hm : 0 < m)
    (hs : Lt (D (-1) f) f) {g : ℝ → ℂ} {h' e' : ℝ} (hg : Line m g h' e') {i k : ℤ} (hik : i ≤ k)
    (hl : Lt (D k f) g) : Lt (D i f) g := by
  rcases eq_or_lt_of_le hik with h1 | h1
  · rwa [h1]
  · exact Lt.trans (hf.translate _) hg hm (Lt.iterate hf hm hs h1) hl

/-! ## Lower and upper closed sides -/

def Lc (f : ℝ → ℂ) : Set ℂ := (upSet f)ᶜ
def Uc (f : ℝ → ℂ) : Set ℂ := (downSet f)ᶜ

theorem isClosed_Lc {f : ℝ → ℂ} (hf : ProperLine f) : IsClosed (Lc f) := hf.sides.1.isClosed_compl
theorem isClosed_Uc {f : ℝ → ℂ} (hf : ProperLine f) : IsClosed (Uc f) := hf.sides.2.1.isClosed_compl

theorem disj_Lc_Uc {m : ℝ} {f g : ℝ → ℂ} {h e h' e' : ℝ} (hf : Line m f h e) (hg : Line m g h' e')
    (hm : 0 < m) (hl : Lt f g) : Disjoint (Lc f) (Uc g) := by
  rw [disjoint_left]
  intro z hz hz'
  apply hz'
  by_cases h1 : z ∈ range f
  · exact hl h1
  · have h2 : z ∈ upSet f ∪ downSet f := by rw [hf.proper.sides.2.2.2.1]; exact h1
    exact (Lt.all hf hg hm hl).2.1 (h2.resolve_left hz)

theorem up_of_ray {f : ℝ → ℂ} (hf : ProperLine f) {z : ℂ}
    (h : ∀ t, (f t).re = z.re → (f t).im < z.im) : z ∈ upSet f := by
  refine hf.mem_upSet_of_ray fun s hs ⟨t, ht⟩ => ?_
  have h1 : (f t).re = z.re := by rw [ht]; simp
  have h2 := h t h1
  rw [ht] at h2
  simp at h2
  linarith

theorem down_of_ray {f : ℝ → ℂ} (hf : ProperLine f) {z : ℂ}
    (h : ∀ t, (f t).re = z.re → z.im < (f t).im) : z ∈ downSet f := by
  refine hf.mem_downSet_of_ray fun s hs ⟨t, ht⟩ => ?_
  have h1 : (f t).re = z.re := by rw [ht]; simp
  have h2 := h t h1
  rw [ht] at h2
  simp at h2
  linarith

theorem Line.side_of {m : ℝ} {f : ℝ → ℂ} {h e : ℝ} (hf : Line m f h e) {z : ℂ} {c : ℝ}
    (hz : ∀ t, (f t).re = z.re → (f t).im = c) (hr : z.im = c → z ∈ range f) :
    (z ∈ Lc f ↔ z.im ≤ c) ∧ (z ∈ Uc f ↔ c ≤ z.im) := by
  have hdisj := hf.proper.sides.2.2.1
  have hcov := hf.proper.sides.2.2.2.1
  rcases lt_trichotomy z.im c with h1 | h1 | h1
  · have hd : z ∈ downSet f := down_of_ray hf.proper fun t ht => by rw [hz t ht]; exact h1
    refine ⟨⟨fun _ => h1.le, fun _ hu => disjoint_left.1 hdisj hu hd⟩,
      ⟨fun h2 => (h2 hd).elim, fun h2 => by linarith⟩⟩
  · have h2 := hr h1
    have h3 : z ∉ upSet f ∪ downSet f := by rw [hcov]; exact fun h4 => h4 h2
    exact ⟨⟨fun _ => h1.le, fun _ hu => h3 (Or.inl hu)⟩, ⟨fun _ => h1.ge, fun _ hd => h3 (Or.inr hd)⟩⟩
  · have hu : z ∈ upSet f := up_of_ray hf.proper fun t ht => by rw [hz t ht]; exact h1
    refine ⟨⟨fun h2 => (h2 hu).elim, fun h2 => by linarith⟩,
      ⟨fun _ => h1.le, fun _ hd => disjoint_left.1 hdisj hu hd⟩⟩

theorem Line.side_left {m : ℝ} {f : ℝ → ℂ} {h e : ℝ} (hf : Line m f h e) (hm : 0 < m) {z : ℂ}
    (hz : z.re ≤ 0) : (z ∈ Lc f ↔ z.im ≤ h) ∧ (z ∈ Uc f ↔ h ≤ z.im) := by
  refine hf.side_of (fun t ht => ?_) (fun h1 => ⟨z.re, ?_⟩)
  · rcases hf.cases hm t with ⟨-, -, a2⟩ | ⟨h1, a1, a2⟩ | ⟨-, a1⟩
    · exact a2
    · linarith
    · linarith [a1.1]
  · rw [hf.left _ hz]
    apply Complex.ext <;> simp [h1]

theorem Line.side_right {m : ℝ} {f : ℝ → ℂ} {h e : ℝ} (hf : Line m f h e) (hm : 0 < m) {z : ℂ}
    (hz : m ≤ z.re) : (z ∈ Lc f ↔ z.im ≤ e) ∧ (z ∈ Uc f ↔ e ≤ z.im) := by
  refine hf.side_of (fun t ht => ?_) (fun h1 => ⟨1 + (z.re - m), ?_⟩)
  · rcases hf.cases hm t with ⟨h0, a1, -⟩ | ⟨-, -, a2⟩ | ⟨-, a1⟩
    · linarith
    · exact a2
    · linarith [a1.2]
  · rw [hf.right _ (by linarith)]
    apply Complex.ext <;> simp [h1]

theorem Line.bdd {m : ℝ} {f : ℝ → ℂ} {h e : ℝ} (hf : Line m f h e) (hm : 0 < m) :
    ∃ B : ℝ, ∀ t, |(f t).im| ≤ B := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0:ℝ) 1)
    (Complex.continuous_im.comp hf.proper.cont).continuousOn
  refine ⟨max (max |h| |e|) B, fun t => ?_⟩
  rcases hf.cases hm t with ⟨-, -, a2⟩ | ⟨-, -, a2⟩ | ⟨a1, -⟩
  · rw [a2]; exact le_max_of_le_left (le_max_left _ _)
  · rw [a2]; exact le_max_of_le_left (le_max_right _ _)
  · exact le_max_of_le_right (hB t ⟨a1.1.le, a1.2.le⟩)

theorem Line.bdd_sides {m : ℝ} {f : ℝ → ℂ} {h e : ℝ} (hf : Line m f h e) (hm : 0 < m) :
    ∃ B : ℝ, (∀ z ∈ Lc f, z.im ≤ B) ∧ (∀ z ∈ Uc f, -B ≤ z.im) := by
  obtain ⟨B, hB⟩ := hf.bdd hm
  refine ⟨B, fun z hz => ?_, fun z hz => ?_⟩
  · by_contra hc
    exact hz (up_of_ray hf.proper fun t _ => lt_of_le_of_lt ((abs_le.1 (hB t)).2) (not_le.1 hc))
  · by_contra hc
    exact hz (down_of_ray hf.proper fun t _ => lt_of_lt_of_le (not_le.1 hc) ((abs_le.1 (hB t)).1))

/-- Near the left edge the lower side of a line stays near its starting height. -/
theorem Line.near {m : ℝ} {f : ℝ → ℂ} {h e : ℝ} (hf : Line m f h e) (hm : 0 < m) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ Lc f, z.re ≤ ε → z.im ≤ h + 1/2 := by
  set K := Icc (0:ℝ) 1 ∩ {t | (1/2:ℝ) ≤ |(f t).im - h|}
  have hK : IsCompact K := isCompact_Icc.inter_right (isClosed_le continuous_const
    (continuous_abs.comp ((Complex.continuous_im.comp hf.proper.cont).sub continuous_const)))
  have hpos : ∀ t ∈ K, 0 < (f t).re := by
    rintro t ⟨ht, h1⟩
    change (1/2:ℝ) ≤ |(f t).im - h| at h1
    rcases hf.cases hm t with ⟨-, -, a2⟩ | ⟨ht1, a1, -⟩ | ⟨-, a1⟩
    · rw [a2] at h1; norm_num at h1
    · linarith
    · exact a1.1
  have : ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ K, ε < (f t).re := by
    rcases K.eq_empty_or_nonempty with h0 | h0
    · exact ⟨1, one_pos, fun t ht => by rw [h0] at ht; exact ht.elim⟩
    · obtain ⟨t0, ht0, hmin⟩ := hK.exists_isMinOn h0
        (Complex.continuous_re.comp hf.proper.cont).continuousOn
      refine ⟨(f t0).re/2, half_pos (hpos t0 ht0), fun t ht => ?_⟩
      have h1 : (f t0).re ≤ (f t).re := hmin ht
      linarith [hpos t0 ht0]
  obtain ⟨ε, hε, hK'⟩ := this
  refine ⟨min ε (m/2), lt_min hε (half_pos hm), fun z hz hre => ?_⟩
  by_contra hc
  refine hz (up_of_ray hf.proper fun t ht => ?_)
  have h1 : (f t).re ≤ min ε (m/2) := ht ▸ hre
  have hz' := not_le.1 hc
  rcases hf.cases hm t with ⟨-, -, a2⟩ | ⟨ht1, a1, -⟩ | ⟨a0, -⟩
  · rw [a2]; linarith
  · have := min_le_right ε (m/2); linarith
  · by_contra h2
    have h3 : t ∈ K := by
      refine ⟨⟨a0.1.le, a0.2.le⟩, ?_⟩
      change (1/2:ℝ) ≤ |(f t).im - h|
      refine le_trans ?_ (le_abs_self _)
      linarith [not_lt.1 h2]
    have := hK' t h3
    have := min_le_left ε (m/2)
    linarith

/-- Near the right edge a line stays near its final height. -/
theorem Line.near_right {m : ℝ} {f : ℝ → ℂ} {h e : ℝ} (hf : Line m f h e) (hm : 0 < m) :
    ∃ δ : ℝ, 0 < δ ∧ δ < m/2 ∧ ∀ z : ℂ, m - δ ≤ z.re →
      (z ∈ Lc f → z.im ≤ e + 1/2) ∧ (z ∈ Uc f → e - 1/2 ≤ z.im) := by
  set K := Icc (0:ℝ) 1 ∩ {t | (1/2:ℝ) ≤ |(f t).im - e|}
  have hK : IsCompact K := isCompact_Icc.inter_right (isClosed_le continuous_const
    (continuous_abs.comp ((Complex.continuous_im.comp hf.proper.cont).sub continuous_const)))
  have hlt : ∀ t ∈ K, (f t).re < m := by
    rintro t ⟨ht, h1⟩
    change (1/2:ℝ) ≤ |(f t).im - e| at h1
    rcases hf.cases hm t with ⟨h0, a1, -⟩ | ⟨-, -, a2⟩ | ⟨-, a1⟩
    · linarith
    · rw [a2] at h1; norm_num at h1
    · exact a1.2
  have : ∃ δ : ℝ, 0 < δ ∧ δ < m/2 ∧ ∀ t ∈ K, (f t).re < m - δ := by
    rcases K.eq_empty_or_nonempty with h0 | h0
    · exact ⟨m/4, by linarith, by linarith, fun t ht => by rw [h0] at ht; exact ht.elim⟩
    · obtain ⟨t0, ht0, hmax⟩ := hK.exists_isMaxOn h0
        (Complex.continuous_re.comp hf.proper.cont).continuousOn
      have h1 := hlt t0 ht0
      refine ⟨min ((m - (f t0).re)/2) (m/4), lt_min (by linarith) (by linarith),
        lt_of_le_of_lt (min_le_right _ _) (by linarith), fun t ht => ?_⟩
      have h2 : (f t).re ≤ (f t0).re := hmax ht
      have := min_le_left ((m - (f t0).re)/2) (m/4)
      linarith
  obtain ⟨δ, hδ, hδm, hK'⟩ := this
  have key : ∀ (z : ℂ), m - δ ≤ z.re → ∀ t, (f t).re = z.re →
      (f t).im = e ∨ |(f t).im - e| < 1/2 := by
    intro z hz t ht
    rcases hf.cases hm t with ⟨h0, a1, -⟩ | ⟨-, -, a2⟩ | ⟨a0, -⟩
    · linarith
    · exact Or.inl a2
    · refine Or.inr (not_le.1 fun h1 => ?_)
      have := hK' t ⟨⟨a0.1.le, a0.2.le⟩, h1⟩
      linarith
  refine ⟨δ, hδ, hδm, fun z hz => ⟨fun h1 => ?_, fun h1 => ?_⟩⟩
  · by_contra hc
    refine h1 (up_of_ray hf.proper fun t ht => ?_)
    have h2 := not_le.1 hc
    rcases key z hz t ht with h3 | h3
    · rw [h3]; linarith
    · have := (abs_lt.1 h3).2; linarith
  · by_contra hc
    refine h1 (down_of_ray hf.proper fun t ht => ?_)
    have h2 := not_le.1 hc
    rcases key z hz t ht with h3 | h3
    · rw [h3]; linarith
    · have := (abs_lt.1 h3).1; linarith

/-! ## Arcs -/

def Arc (m : ℝ) (h : ℝ) (c : Curve) (e : ℝ) : Prop :=
  c.Simple ∧ c.start = pt ((h:ℂ) * Complex.I) ∧ c.finish = pt ((m:ℂ) + (e:ℂ) * Complex.I) ∧
    c.openTrace ⊆ strip m

def L (m : ℝ) (c : Curve) : ℝ → ℂ := (xline m c).pos

theorem run_cont (c : Curve) : Continuous c.run := by
  have : c.run = Set.IccExtend zero_le_one c.rep := by
    funext t
    unfold Curve.run
    split_ifs with h h'
    · rw [Set.IccExtend_of_mem _ _ h]
    · rw [Set.IccExtend_of_le_left _ _ h'.le]; rfl
    · have : 1 ≤ t := by
        by_contra h1; exact h ⟨not_lt.1 h', (not_le.1 h1).le⟩
      rw [Set.IccExtend_of_right_le _ _ this]; rfl
  rw [this]
  exact c.rep.continuous.comp continuous_projIcc

theorem run_low (c : Curve) {t : ℝ} (ht : t ≤ 0) : c.run t = c.start := by
  unfold Curve.start Curve.run
  rcases eq_or_lt_of_le ht with h | h
  · rw [h]
  · have h1 : t ∉ unitInterval := fun h2 => by linarith [h2.1]
    have h2 : (0:ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
    rw [dif_neg h1, dif_pos h2, if_pos h]
    rfl

theorem run_high (c : Curve) {t : ℝ} (ht : 1 ≤ t) : c.run t = c.finish := by
  unfold Curve.finish Curve.run
  rcases eq_or_lt_of_le ht with h | h
  · rw [← h]
  · have h1 : t ∉ unitInterval := fun h2 => by linarith [h2.2]
    have h2 : (1:ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
    rw [dif_neg h1, dif_pos h2, if_neg (by linarith)]
    rfl

theorem Arc.fin {m h e : ℝ} {c : Curve} (hc : Arc m h c e) (t : ℝ) :
    c.run t = pt (value (c.run t)) := by
  have : ∃ z, c.run t = pt z := by
    rcases le_or_gt t 0 with h0 | h0
    · exact ⟨_, (run_low c h0).trans hc.2.1⟩
    rcases le_or_gt 1 t with h1 | h1
    · exact ⟨_, (run_high c h1).trans hc.2.2.1⟩
    · obtain ⟨z, -, hz⟩ := hc.2.2.2 ⟨t, ⟨h0, h1⟩, rfl⟩
      exact ⟨z, hz.symm⟩
  obtain ⟨z, hz⟩ := this
  rw [hz]; rfl

theorem Arc.L_eq {m h e : ℝ} {c : Curve} (hc : Arc m h c e) (t : ℝ) :
    L m c t = value (c.run t) + ((min t 0 : ℝ) : ℂ) + ((max (t-1) 0 : ℝ) : ℂ) := by
  change (if t < 0 then value c.start+(t:ℂ) else if t ≤ 1 then value (c.run t)
    else value c.finish+((t-1 : ℝ) : ℂ)) = _
  split_ifs with h0 h1
  · rw [run_low c h0.le, min_eq_left h0.le, max_eq_right (by linarith)]; simp
  · rw [min_eq_right (not_lt.1 h0), max_eq_right (by linarith)]; simp
  · have h2 := not_le.1 h1
    rw [run_high c h2.le, min_eq_right (not_lt.1 h0), max_eq_left (by linarith)]; simp

theorem Arc.line {m h e : ℝ} {c : Curve} (hc : Arc m h c e) (hm : 0 < m) : Line m (L m c) h e := by
  have hleft : ∀ t : ℝ, t ≤ 0 → L m c t = (h:ℂ) * Complex.I + (t:ℂ) := by
    intro t ht
    rw [hc.L_eq, run_low c ht, hc.2.1, min_eq_left ht, max_eq_right (by linarith)]
    simp [value, pt]
  have hright : ∀ t : ℝ, 1 ≤ t → L m c t = (m:ℂ) + (e:ℂ) * Complex.I + ((t-1 : ℝ) : ℂ) := by
    intro t ht
    rw [hc.L_eq, run_high c ht, hc.2.2.1, min_eq_right (by linarith), max_eq_left (by linarith)]
    simp [value, pt]
  have hmidv : ∀ t ∈ Ioo (0:ℝ) 1, L m c t = value (c.run t) := by
    intro t ht
    rw [hc.L_eq, min_eq_right ht.1.le, max_eq_right (by linarith [ht.2])]
    simp
  have hmid : ∀ t ∈ Ioo (0:ℝ) 1, (L m c t).re ∈ Ioo 0 m := by
    intro t ht
    rw [hmidv t ht]
    obtain ⟨z, hz, he⟩ := hc.2.2.2 ⟨t, ht, rfl⟩
    rw [← he]
    exact hz
  have hcont : Continuous (L m c) := by
    have h1 : Continuous fun t => value (c.run t) := by
      refine continuous_iff_continuousAt.2 fun t => ?_
      have h2 : ContinuousAt value (c.run t) := by
        rw [hc.fin t]
        refine (OnePoint.isOpenEmbedding_coe.continuousAt_iff).1 ?_
        exact continuousAt_id
      exact h2.comp (run_cont c).continuousAt
    have h3 : L m c = fun t => value (c.run t) + ((min t 0 : ℝ) : ℂ) + ((max (t-1) 0 : ℝ) : ℂ) :=
      funext hc.L_eq
    rw [h3]
    exact (h1.add (Complex.continuous_ofReal.comp (continuous_id.min continuous_const))).add
      (Complex.continuous_ofReal.comp ((continuous_id.sub continuous_const).max continuous_const))
  have hcases : ∀ t : ℝ, (t ≤ 0 ∧ (L m c t).re = t) ∨ (1 ≤ t ∧ (L m c t).re = m + (t-1)) ∨
      (t ∈ Ioo (0:ℝ) 1 ∧ (L m c t).re ∈ Ioo 0 m) := by
    intro t
    rcases le_or_gt t 0 with h0 | h0
    · refine Or.inl ⟨h0, ?_⟩; rw [hleft t h0]; simp
    rcases le_or_gt 1 t with h1 | h1
    · refine Or.inr (Or.inl ⟨h1, ?_⟩); rw [hright t h1]; simp
    · exact Or.inr (Or.inr ⟨⟨h0, h1⟩, hmid t ⟨h0, h1⟩⟩)
  refine ⟨⟨hcont, ?_, ?_, ?_⟩, hleft, hright, hmid⟩
  · intro x y hxy
    have hre := congrArg Complex.re hxy
    rcases hcases x with ⟨hx, a1⟩ | ⟨hx, a1⟩ | ⟨hx, a1⟩ <;>
      rcases hcases y with ⟨hy, b1⟩ | ⟨hy, b1⟩ | ⟨hy, b1⟩
    · linarith
    · linarith
    · linarith [b1.1]
    · linarith
    · linarith
    · linarith [b1.2]
    · linarith [a1.1]
    · linarith [a1.2]
    · rw [hmidv x hx, hmidv y hy] at hxy
      refine hc.1 ⟨hx.1.le, hx.2.le⟩ ⟨hy.1.le, hy.2.le⟩ ?_
      rw [hc.fin x, hc.fin y, hxy]
  · refine tendsto_id.congr' ?_
    filter_upwards [eventually_le_atBot (0:ℝ)] with t ht
    change t = (L m c t).re
    rw [hleft t ht]; simp
  · have h1 : Tendsto (fun t : ℝ => t + (m-1)) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
    change t + (m-1) = (L m c t).re
    rw [hright t ht]; simp; ring

/-- The open trace of an arc is the middle part of its line. -/
theorem Arc.mem_open {m h e : ℝ} {c : Curve} (hc : Arc m h c e) (x : Sph) :
    x ∈ c.openTrace ↔ ∃ z ∈ L m c '' Ioo 0 1, x = pt z := by
  have hmidv : ∀ t ∈ Ioo (0:ℝ) 1, pt (L m c t) = c.run t := by
    intro t ht
    rw [hc.L_eq, min_eq_right ht.1.le, max_eq_right (by linarith [ht.2])]
    simp only [Complex.ofReal_zero, add_zero]
    exact (hc.fin t).symm
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨_, ⟨t, ht, rfl⟩, (hmidv t ht).symm⟩
  · rintro ⟨z, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨t, ht, (hmidv t ht).symm⟩

/-! ## The planar lemma -/

/-- The words of the planar lemma (tasks/77.4/ArcBetween.lean). -/
abbrev Planar : Prop :=
  ∀ (m : ℝ), 0 < m → ∀ (F G : Set ℂ), IsClosed F → IsClosed G → Disjoint F G →
  ∀ a0 a1 c0 c1 : ℝ,
    (∀ z : ℂ, z.re ≤ 0 → (z ∈ F ↔ z.im ≤ a0)) → (∀ z : ℂ, m ≤ z.re → (z ∈ F ↔ z.im ≤ a1)) →
    (∀ z : ℂ, z.re ≤ 0 → (z ∈ G ↔ c0 ≤ z.im)) → (∀ z : ℂ, m ≤ z.re → (z ∈ G ↔ c1 ≤ z.im)) →
  ∀ y0 ∈ Ioo a0 c0, ∀ y1 ∈ Ioo a1 c1,
    JoinedIn Fᶜ (((-1 : ℝ) : ℂ) + (y0 : ℂ) * Complex.I) (((m + 1 : ℝ) : ℂ) + (y1 : ℂ) * Complex.I) →
    JoinedIn Gᶜ (((-1 : ℝ) : ℂ) + (y0 : ℂ) * Complex.I) (((m + 1 : ℝ) : ℂ) + (y1 : ℂ) * Complex.I) →
    ∃ s : Curve, s.Simple ∧ s.start = pt ((y0 : ℂ) * Complex.I) ∧
      s.finish = pt ((m : ℂ) + (y1 : ℂ) * Complex.I) ∧
      s.openTrace ⊆ pt '' {z : ℂ | z.re ∈ Ioo 0 m} ∧ ∀ z : ℂ, pt z ∈ s.trace → z ∉ F ∪ G

/-- Two points over the set (in the direction `σ`) are joined by going far up or down. -/
theorem joined_far (S : Set ℂ) (σ x0 x1 y0 y1 Y : ℝ) (h0 : ∀ y, σ * y0 ≤ σ * y → (x0:ℂ) + (y:ℂ) * Complex.I ∉ S)
    (h1 : ∀ y, σ * y1 ≤ σ * y → (x1:ℂ) + (y:ℂ) * Complex.I ∉ S)
    (hY : ∀ z : ℂ, z.im = Y → z ∉ S) (hY0 : σ * y0 ≤ σ * Y) (hY1 : σ * y1 ≤ σ * Y) :
    JoinedIn Sᶜ ((x0:ℂ) + (y0:ℂ) * Complex.I) ((x1:ℂ) + (y1:ℂ) * Complex.I) := by
  have vert : ∀ x y : ℝ, (∀ t, σ * y ≤ σ * t → (x:ℂ) + (t:ℂ) * Complex.I ∉ S) → σ * y ≤ σ * Y →
      JoinedIn Sᶜ ((x:ℂ) + (y:ℂ) * Complex.I) ((x:ℂ) + (Y:ℂ) * Complex.I) := by
    intro x y h hy
    refine JoinedIn.of_segment_subset ?_
    rintro w ⟨p, q, hp, hq, hpq, rfl⟩
    have e1 : p • ((x:ℂ) + (y:ℂ) * Complex.I) + q • ((x:ℂ) + (Y:ℂ) * Complex.I)
        = (x:ℂ) + ((p*y + q*Y : ℝ) : ℂ) * Complex.I := by
      have : (p:ℂ) + (q:ℂ) = 1 := by exact_mod_cast hpq
      simp only [Complex.real_smul]
      push_cast
      linear_combination (x:ℂ) * this
    rw [e1]
    refine h _ ?_
    have e2 : σ * (p*y + q*Y) = σ*y + q * (σ*Y - σ*y) := by
      have : p = 1 - q := by linarith
      rw [this]; ring
    rw [e2]
    have := mul_nonneg hq (sub_nonneg.2 hy)
    linarith
  have hor : JoinedIn Sᶜ ((x0:ℂ) + (Y:ℂ) * Complex.I) ((x1:ℂ) + (Y:ℂ) * Complex.I) := by
    refine JoinedIn.of_segment_subset ?_
    rintro w ⟨p, q, -, -, hpq, rfl⟩
    refine hY _ ?_
    simp only [Complex.real_smul, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul, add_zero, zero_add]
    have : p = 1 - q := by linarith
    simp [this]; ring
  exact ((vert x0 y0 h0 hY0).trans hor).trans (vert x1 y1 h1 hY1).symm

theorem arc_between (hP : Planar) {m : ℝ} (hm : 0 < m) {F G : Set ℂ} (hF : IsClosed F)
    (hG : IsClosed G) (hFG : Disjoint F G) {a0 a1 c0 c1 : ℝ}
    (hF0 : ∀ z : ℂ, z.re ≤ 0 → (z ∈ F ↔ z.im ≤ a0)) (hF1 : ∀ z : ℂ, m ≤ z.re → (z ∈ F ↔ z.im ≤ a1))
    (hG0 : ∀ z : ℂ, z.re ≤ 0 → (z ∈ G ↔ c0 ≤ z.im)) (hG1 : ∀ z : ℂ, m ≤ z.re → (z ∈ G ↔ c1 ≤ z.im))
    (hFb : ∃ B : ℝ, ∀ z ∈ F, z.im ≤ B) (hGb : ∃ B : ℝ, ∀ z ∈ G, B ≤ z.im)
    {y0 y1 : ℝ} (hy0 : y0 ∈ Ioo a0 c0) (hy1 : y1 ∈ Ioo a1 c1) :
    ∃ s : Curve, Arc m y0 s y1 ∧ ∀ z ∈ range (L m s), z ∉ F ∧ z ∉ G := by
  obtain ⟨B, hB⟩ := hFb
  obtain ⟨B', hB'⟩ := hGb
  have re0 : ∀ x y : ℝ, ((x:ℂ) + (y:ℂ) * Complex.I).re = x := by intro x y; simp
  have im0 : ∀ x y : ℝ, ((x:ℂ) + (y:ℂ) * Complex.I).im = y := by intro x y; simp
  have JF : JoinedIn Fᶜ (((-1 : ℝ) : ℂ) + (y0 : ℂ) * Complex.I)
      (((m + 1 : ℝ) : ℂ) + (y1 : ℂ) * Complex.I) := by
    set Y := max (B+1) (max y0 y1)
    refine joined_far F 1 _ _ _ _ Y (fun y hy h => ?_) (fun y hy h => ?_) (fun z hz h => ?_) ?_ ?_
    · have := (hF0 _ (by rw [re0]; norm_num)).1 h
      rw [im0] at this; linarith [hy0.1]
    · have := (hF1 _ (by rw [re0]; linarith)).1 h
      rw [im0] at this; linarith [hy1.1]
    · have := hB z h
      have := le_max_left (B+1) (max y0 y1); linarith
    · rw [one_mul, one_mul]; exact le_trans (le_max_left _ _) (le_max_right _ _)
    · rw [one_mul, one_mul]; exact le_trans (le_max_right _ _) (le_max_right _ _)
  have JG : JoinedIn Gᶜ (((-1 : ℝ) : ℂ) + (y0 : ℂ) * Complex.I)
      (((m + 1 : ℝ) : ℂ) + (y1 : ℂ) * Complex.I) := by
    set Y := min (B'-1) (min y0 y1)
    refine joined_far G (-1) _ _ _ _ Y (fun y hy h => ?_) (fun y hy h => ?_) (fun z hz h => ?_) ?_ ?_
    · have := (hG0 _ (by rw [re0]; norm_num)).1 h
      rw [im0] at this; linarith [hy0.2]
    · have := (hG1 _ (by rw [re0]; linarith)).1 h
      rw [im0] at this; linarith [hy1.2]
    · have := hB' z h
      have := min_le_left (B'-1) (min y0 y1); linarith
    · have : Y ≤ y0 := le_trans (min_le_right _ _) (min_le_left _ _)
      linarith
    · have : Y ≤ y1 := le_trans (min_le_right _ _) (min_le_right _ _)
      linarith
  obtain ⟨s, h1, h2, h3, h4, h5⟩ :=
    hP m hm F G hF hG hFG a0 a1 c0 c1 hF0 hF1 hG0 hG1 y0 hy0 y1 hy1 JF JG
  have hs : Arc m y0 s y1 := ⟨h1, h2, h3, h4⟩
  refine ⟨s, hs, ?_⟩
  rintro z ⟨t, rfl⟩
  have hl := hs.line hm
  rcases hl.cases hm t with ⟨ht, a1', a2'⟩ | ⟨ht, a1', a2'⟩ | ⟨ht, -⟩
  · have hre : (L m s t).re ≤ 0 := by rw [a1']; exact ht
    exact ⟨fun h => by have := (hF0 _ hre).1 h; linarith [hy0.1, a2'],
      fun h => by have := (hG0 _ hre).1 h; linarith [hy0.2, a2']⟩
  · have hre : m ≤ (L m s t).re := by rw [a1']; linarith
    exact ⟨fun h => by have := (hF1 _ hre).1 h; linarith [hy1.1, a2'],
      fun h => by have := (hG1 _ hre).1 h; linarith [hy1.2, a2']⟩
  · have h6 : pt (L m s t) ∈ s.trace := by
      have h7 : pt (L m s t) ∈ s.openTrace := (hs.mem_open _).2 ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      obtain ⟨u, hu, he⟩ := h7
      exact ⟨u, ⟨hu.1.le, hu.2.le⟩, he⟩
    have h8 := h5 _ h6
    exact ⟨fun h => h8 (Or.inl h), fun h => h8 (Or.inr h)⟩

/-! ## From lines to a good pair and back -/

theorem ofFun_congr {f g : ℝ → Sph} (h : EqOn f g unitInterval) : Curve.ofFun f = Curve.ofFun g := by
  unfold Curve.ofFun
  have : (fun p : RawCurve => ∀ u : unitInterval, p u = f u)
      = fun p : RawCurve => ∀ u : unitInterval, p u = g u := by
    funext p
    exact propext (forall_congr' fun u => by rw [h u.2])
  rw [this]

theorem not_shared (a b : Passage) (ha : Continuous a.pos) (hb : Continuous b.pos)
    (hd : Disjoint (range a.pos) (range b.pos)) : ¬ a.sharedAny b := by
  rintro ⟨s, _, u, _, t, _, v, _, _, _, he⟩
  have key : ∀ c : Passage, Continuous c.pos → ∀ x y, (c.piece x y).start = pt (c.pos x) := by
    intro c hc x y
    unfold Passage.piece
    rw [IGBlueprint.Lib.N4_3Rep.start_ofFun]
    · simp
    · exact (OnePoint.continuous_coe.comp
        (hc.comp (continuous_const.add (continuous_const.mul continuous_id)))).continuousOn
  have h := congrArg Curve.start he
  rw [key a ha, key b hb] at h
  exact disjoint_left.1 hd ⟨s, rfl⟩ ⟨t, (OnePoint.coe_injective h).symm⟩

theorem shared_of_right (a b : Passage) (h : ∀ t : ℝ, 1 ≤ t → a.pos t = b.pos t) (ha : a.I = univ)
    (hb : b.I = univ) : a.sharedAny b := by
  refine ⟨1, by rw [ha]; trivial, 2, by rw [ha]; trivial, 1, by rw [hb]; trivial, 2,
    by rw [hb]; trivial, by norm_num, by norm_num, ?_⟩
  unfold Passage.piece
  refine ofFun_congr fun u hu => ?_
  change pt _ = pt _
  rw [h _ (by have := hu.1; linarith)]

/-- A good pair from the order of its lines. -/
theorem good_of_lines {m a b : ℝ} (hm : 0 < m) {E : Bool → Set Sph} {P R : Curve} {d e : ℝ}
    (hP : Arc m a P d) (hR : Arc m b R e) (hPE : P.finish ∈ E false) (hRE : R.finish ∈ E true)
    (h1 : Lt (D (-1) (L m R)) (L m P)) (h2 : Lt (L m P) (L m R)) : Good m a b E (P, R) := by
  have lP := hP.line hm
  have lR := hR.line hm
  have hself : Lt (D (-1) (L m R)) (L m R) := Lt.trans lP lR hm h1 h2
  have arcfacts : ∀ (h f : ℝ) (B : Curve), Arc m h B f →
      B.finish ∈ oneEdge m ∧ B.trace ⊆ closure (strip m) ∧ B.firstTime (oneEdge m) = 1 ∧
        ∀ z : ℂ, z.re = 0 → pt z ∉ B.openTrace := by
    intro h f B hB
    have hfin : B.finish ∈ oneEdge m := by
      rw [hB.2.2.1]; exact ⟨_, by simp, rfl⟩
    have htr : B.trace ⊆ closure (strip m) := by
      have h1 : B.run '' closure (Ioo (0:ℝ) 1) ⊆ closure (B.run '' Ioo (0:ℝ) 1) :=
        image_closure_subset_closure_image (run_cont B)
      rw [closure_Ioo (by norm_num : (0:ℝ) ≠ 1)] at h1
      exact h1.trans (closure_mono hB.2.2.2)
    have hno : ∀ z : ℂ, z.re = 0 → pt z ∉ B.openTrace := by
      intro z hz hc
      obtain ⟨w, hw, he⟩ := hB.2.2.2 hc
      have : w = z := OnePoint.coe_injective he
      rw [this] at hw
      exact absurd hz (ne_of_gt hw.1)
    refine ⟨hfin, htr, ?_, hno⟩
    refine le_antisymm (csInf_le ⟨0, ?_⟩ (mem_insert _ _))
      (le_csInf ⟨1, mem_insert _ _⟩ ?_)
    · rintro x (rfl | hx)
      · exact zero_le_one
      · exact hx.1.1
    · rintro x (rfl | ⟨hx, hx'⟩)
      · exact le_rfl
      by_contra hc
      have hlt : x < 1 := not_le.1 hc
      obtain ⟨w, hw, he⟩ := hx'
      rcases eq_or_lt_of_le hx.1 with h0 | h0
      · have h3 : B.run x = pt ((h:ℂ) * Complex.I) := by rw [← h0]; exact hB.2.1
        rw [h3] at he
        have : w = (h:ℂ) * Complex.I := OnePoint.coe_injective he
        rw [this] at hw
        change ((h:ℂ) * Complex.I).re = m at hw
        simp at hw
        linarith
      · obtain ⟨w', hw', he'⟩ := hB.2.2.2 ⟨x, ⟨h0, hlt⟩, rfl⟩
        have : w' = w := OnePoint.coe_injective (he'.trans he.symm)
        rw [this] at hw'
        exact absurd hw (ne_of_lt hw'.2)
  have FP := arcfacts _ _ P hP
  have FR := arcfacts _ _ R hR
  refine ⟨⟨⟨?_, ?_, ?_⟩, hPE, hRE⟩, hP.2.2.2, hR.2.2.2, ?_⟩
  · intro s
    cases s
    · refine ⟨hP.1, hP.2.1, FP.1, FP.2.1, FP.2.2.1, fun j e' => FP.2.2.2 _ ?_⟩
      rw [deck_re]; cases e' <;> simp [start, value, pt]
    · refine ⟨hR.1, hR.2.1, FR.1, FR.2.1, FR.2.2.1, fun j e' => FR.2.2.2 _ ?_⟩
      rw [deck_re]; cases e' <;> simp [start, value, pt]
  · change Disjoint (P.trace \ {P.start}) _
    rw [disjoint_left]
    rintro x ⟨⟨t, ht, rfl⟩, hns⟩ ⟨_, ⟨y, -, rfl⟩, he⟩
    have hre : ((y:ℂ) * Complex.I).re = 0 := by simp
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · exact hns (by rw [← h0]; rfl)
    rcases eq_or_lt_of_le ht.2 with h3 | h3
    · have h4 : P.run t = pt ((m:ℂ) + (d:ℂ) * Complex.I) := by rw [h3]; exact hP.2.2.1
      rw [h4] at he
      have := congrArg Complex.re (OnePoint.coe_injective he)
      simp at this
      linarith
    · exact FP.2.2.2 _ hre (he ▸ ⟨t, ⟨h0, h3⟩, rfl⟩)
  · intro j
    change low (tr (xline m P) j) (tr (xline m R) j) ∧
      low (tr (xline m R) j) (tr (xline m P) (j+1)) ∧
      ¬ (tr (xline m P) j).sharedAny (tr (xline m R) j) ∧
      ¬ (tr (xline m R) j).sharedAny (tr (xline m P) (j+1))
    have lowAll : ∀ (p q : Passage) (hp hq hp' hq' : ℝ), Line m p.pos hp hp' → Line m q.pos hq hq' →
        Lt p.pos q.pos → low p q ∧ ¬ p.sharedAny q := by
      intro p q _ _ _ _ lp lq hl
      have H := Lt.all lp lq hm hl
      refine ⟨⟨H.2.1, H.2.2.1, Subset.trans hl subset_closure, Subset.trans H.2.2.2 subset_closure⟩, ?_⟩
      exact not_shared p q lp.proper.cont lq.proper.cont (hl.disj lq.proper)
    have A1 := lowAll (tr (xline m P) j) (tr (xline m R) j) _ _ _ _
      (lP.translate j) (lR.translate j) (Lt.shift lR h2 j)
    have A2 := lowAll (tr (xline m R) j) (tr (xline m P) (j+1)) _ _ _ _
      (lR.translate j) (lP.translate (j+1)) (by
        have h0 : Lt (D (-1) (L m R)) (D 0 (L m P)) := by rwa [D_zero]
        exact Lt.shift' lP h0 (j+1) j (j+1) (by ring) (by ring))
    exact ⟨A1.1, A2.1, A1.2, A2.2⟩
  · intro j
    rw [disjoint_left]
    rintro x hx ⟨y, hy, he⟩
    obtain ⟨z, hz, rfl⟩ := (hP.mem_open x).1 hx
    obtain ⟨w, hw, rfl⟩ := (hR.mem_open y).1 hy
    have hzw : deck j w = z := OnePoint.coe_injective he
    have hz' : z ∈ range (L m P) := image_subset_range _ _ hz
    have hz'' : z ∈ range (D j (L m R)) := by
      obtain ⟨t, -, rfl⟩ := hw
      exact ⟨t, hzw⟩
    rcases lt_or_ge j 0 with hj | hj
    · have h3 : Lt (D j (L m R)) (L m P) :=
        Lt.le_iterate lR hm hself lP (show j ≤ -1 by omega) h1
      exact disjoint_left.1 (h3.disj lP.proper) hz'' hz'
    · have h3 : Lt (L m P) (D j (L m R)) := by
        refine Lt.iterate_le lR hm hself hj ?_
        rwa [D_zero]
      exact disjoint_left.1 (h3.disj (lR.translate j).proper) hz' hz''

/-- The heights and the order of the lines of a good pair. -/
theorem lines_of_good {m a b : ℝ} (hm : 0 < m) (hab : b - a ∈ Ioo 0 fullTurn) {E : Bool → Set Sph}
    (hE : ∀ s, E s ⊆ oneEdge m) {A : Curve × Curve} (hA : Good m a b E A) :
    ∃ d e : ℝ, Arc m a A.1 d ∧ Arc m b A.2 e ∧ Lt (D (-1) (L m A.2)) (L m A.1) ∧
      Lt (L m A.1) (L m A.2) := by
  obtain ⟨⟨⟨hO, -, hC⟩, hPE, hRE⟩, hPo, hRo, hdis⟩ := hA
  have hfin : ∀ (s : Bool) (B : Curve), B.finish ∈ E s →
      ∃ e : ℝ, B.finish = pt ((m:ℂ) + (e:ℂ) * Complex.I) := by
    intro s B hB
    obtain ⟨z, hz, he⟩ := hE s hB
    refine ⟨z.im, he.symm.trans (congrArg pt ?_)⟩
    apply Complex.ext <;> simp [show z.re = m from hz]
  obtain ⟨d, hd⟩ := hfin false A.1 hPE
  obtain ⟨e, he⟩ := hfin true A.2 hRE
  have hP : Arc m a A.1 d := ⟨(hO false).1, (hO false).2.1, hd, hPo⟩
  have hR : Arc m b A.2 e := ⟨(hO true).1, (hO true).2.1, he, hRo⟩
  have lP := hP.line hm
  have lR := hR.line hm
  refine ⟨d, e, hP, hR, ?_⟩
  have mid : ∀ j : ℤ, Disjoint (L m A.1 '' Ioo 0 1) (D j (L m A.2) '' Ioo 0 1) := by
    intro j
    rw [disjoint_left]
    rintro z hz ⟨t, ht, hzt⟩
    refine disjoint_left.1 (hdis j) ((hP.mem_open _).2 ⟨z, hz, rfl⟩) ?_
    exact ⟨pt (L m A.2 t), (hR.mem_open _).2 ⟨_, ⟨t, ht, rfl⟩, rfl⟩, congrArg pt hzt⟩
  have notL : ∀ (p q : ℝ → ℂ) (hp hp' hq hq' : ℝ), Line m p hp hp' → Line m q hq hq' →
      Disjoint (range p) (range q) → range p ⊆ closure (downSet q) → Lt p q := by
    intro p q _ _ _ _ lp lq hd' hcl z hz
    have h1 : z ∈ upSet q ∪ downSet q := by
      rw [lq.proper.sides.2.2.2.1]; exact disjoint_left.1 hd' hz
    refine h1.resolve_left fun hu => ?_
    obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1 (hcl hz) _ lq.proper.sides.1 hu
    exact disjoint_left.1 lq.proper.sides.2.2.1 hy hy'
  have C0 := hC 0
  have C1 := hC (-1)
  have E0 : (tr (xline m A.1) 0).pos = L m A.1 := D_zero (L m A.1)
  have E1 : (tr (xline m A.1) (-1+1)).pos = L m A.1 := D_zero (L m A.1)
  have F0 : (tr (xline m A.2) 0).pos = L m A.2 := D_zero (L m A.2)
  have F1 : (tr (xline m A.2) (-1)).pos = D (-1) (L m A.2) := rfl
  constructor
  · refine notL _ _ _ _ _ _ (lR.translate (-1)) lP ?_ ?_
    · refine (lR.translate (-1)).disj lP hm ?_ ?_ (mid (-1)).symm
      · push_cast; intro h3; linarith [hab.2]
      · push_cast
        intro h3
        refine C1.2.2.2 (shared_of_right _ _ (fun t ht => ?_) rfl rfl)
        change D (-1) (L m A.2) t = (tr (xline m A.1) (-1+1)).pos t
        rw [E1, (lR.translate (-1)).right t ht, lP.right t ht]
        rw [← h3]
        push_cast
        ring
    · have h3 := C1.2.1.2.2.1
      change range (D (-1) (L m A.2)) ⊆ closure (downSet ((tr (xline m A.1) (-1+1)).pos)) at h3
      rwa [E1] at h3
  · refine notL _ _ _ _ _ _ lP lR ?_ ?_
    · have h0 := mid 0
      rw [D_zero] at h0
      refine lP.disj lR hm (by intro h3; linarith [hab.1]) ?_ h0
      intro h3
      refine C0.2.2.1 (shared_of_right _ _ (fun t ht => ?_) rfl rfl)
      rw [E0, F0, lP.right t ht, lR.right t ht, h3]
    · have h3 := C0.1.2.2.1
      change range ((tr (xline m A.1) 0).pos) ⊆
        closure (downSet ((tr (xline m A.2) 0).pos)) at h3
      rwa [E0, F0] at h3

/-! ## The chain -/

/-- Two second arcs with a common first arc; `fP`, `fR` are the ends kept along the chain. -/
def Adj (m a b : ℝ) (E : Bool → Set Sph) (fP fR : Sph) (R R' : Curve) : Prop :=
  ∃ P : Curve, P.finish = fP ∧ R.finish = fR ∧ Good m a b E (P, R) ∧ Good m a b E (P, R')

theorem chain_of_adj {m a b : ℝ} {E : Bool → Set Sph} {fP fR : Sph} {R R' : Curve}
    (h : Relation.ReflTransGen (Adj m a b E fP fR) R R') :
    ∃ (N : ℕ) (r s : ℕ → Curve), r 0 = R ∧ r N = R' ∧
      ∀ k < N, Good m a b E (s k, r k) ∧ Good m a b E (s k, r (k+1)) ∧
        (s k).finish = fP ∧ (r k).finish = fR := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, fun _ => R', fun _ => R', rfl, rfl, fun k hk => (Nat.not_lt_zero k hk).elim⟩
  | @head x y h1 _ ih =>
    obtain ⟨N, r, s, h0, hN, hs⟩ := ih
    obtain ⟨P, f1, f2, g1, g2⟩ := h1
    refine ⟨N+1, fun k => match k with | 0 => x | j+1 => r j, fun k => match k with | 0 => P | j+1 => s j,
      rfl, hN, fun k hk => ?_⟩
    cases k with
    | zero => exact ⟨g1, by change Good m a b E (P, r 0); rw [h0]; exact g2, f1, f2⟩
    | succ k => exact hs k (by omega)

theorem chain (hP : Planar) (m a b : ℝ) (hm : 0 < m) (hab : b - a ∈ Ioo 0 fullTurn)
    (E : Bool → Set Sph) (hE : ∀ s, E s ⊆ oneEdge m) (hr : ∀ s, IsPreconnected (E s))
    (hmod : ∀ y z : ℝ, pt ((m:ℂ) + (y:ℂ) * Complex.I) ∈ E false →
      pt ((m:ℂ) + (z:ℂ) * Complex.I) ∈ E true → ∀ k : ℤ, y ≠ z + fullTurn * k)
    (A A' : Curve × Curve) (hA : Good m a b E A) (hA' : Good m a b E A') :
    ∃ (N : ℕ) (r s : ℕ → Curve), r 0 = A.2 ∧ r N = A'.2 ∧
      ∀ k < N, Good m a b E (s k, r k) ∧ Good m a b E (s k, r (k+1)) ∧
        (s k).finish = A.1.finish ∧ (r k).finish = A.2.finish := by
  apply chain_of_adj
  have hπ := one_lt_half
  set T := {y : ℝ | pt ((m:ℂ) + (y:ℂ) * Complex.I) ∈ E true} with hT
  obtain ⟨d, e0, hA1, hA2, hA3, hA4⟩ := lines_of_good hm hab hE hA
  obtain ⟨d', eq, hB1, hB2, hB3, hB4⟩ := lines_of_good hm hab hE hA'
  have hdE : pt ((m:ℂ) + (d:ℂ) * Complex.I) ∈ E false := hA1.2.2.1 ▸ hA.1.2.1
  have he0T : e0 ∈ T := by
    change pt _ ∈ E true
    rw [← hA2.2.2.1]; exact hA.1.2.2
  have heqT : eq ∈ T := by
    change pt _ ∈ E true
    rw [← hB2.2.2.1]; exact hA'.1.2.2
  have hTc : IsPreconnected T := by
    have h1 : T = (fun p => (value p).im) '' E true := by
      ext y
      constructor
      · intro hy
        refine ⟨_, hy, ?_⟩
        simp [value, pt]
      · rintro ⟨p, hp, rfl⟩
        obtain ⟨z, hz, rfl⟩ := hE true hp
        have h2 : (m:ℂ) + ((value (pt z)).im : ℂ) * Complex.I = z := by
          apply Complex.ext <;> simp [value, pt, show z.re = m from hz]
        change pt _ ∈ E true
        rw [h2]; exact hp
    rw [h1]
    refine (hr true).image _ ?_
    intro p hp
    obtain ⟨z, -, rfl⟩ := hE true hp
    have h2 : ContinuousAt value (pt z) :=
      (OnePoint.isOpenEmbedding_coe.continuousAt_iff).1 continuousAt_id
    exact (Complex.continuous_im.continuousAt.comp h2).continuousWithinAt
  -- the end of the first arc and the next turn of it enclose all ends of second arcs
  have hd0 : d < e0 ∧ e0 < d + fullTurn := by
    have l1 := hA1.line hm
    have l2 := hA2.line hm
    have h1 := (Lt.all l1 l2 hm hA4).1
    have h2 := (Lt.all (l2.translate (-1)) l1 hm hA3).1
    push_cast at h2
    exact ⟨h1, by linarith⟩
  have hwin : ∀ y ∈ T, d < y ∧ y < d + fullTurn := by
    intro y hy
    constructor
    · by_contra hc
      have h1 : d ∈ T := hTc.ordConnected.out hy he0T ⟨not_lt.1 hc, hd0.1.le⟩
      exact hmod d d hdE h1 0 (by simp)
    · by_contra hc
      have h1 : d + fullTurn ∈ T := hTc.ordConnected.out he0T hy ⟨hd0.2.le, not_lt.1 hc⟩
      exact hmod d (d + fullTurn) hdE h1 (-1) (by push_cast; ring)
  -- good second arcs
  set Rok : Curve → ℝ → Prop := fun R e => e ∈ T ∧ Arc m b R e ∧ Lt (D (-1) (L m R)) (L m R)
  have hadj : ∀ R e R' e', Rok R e → Rok R' e' → Lt (D (-1) (L m R)) (L m R') →
      Lt (D (-1) (L m R')) (L m R) → e = e0 → Adj m a b E A.1.finish A.2.finish R R' := by
    rintro R e R' e' ⟨heT, hR, hRs⟩ ⟨heT', hR', hRs'⟩ h12 h21 hee
    have l := hR.line hm
    have l' := hR'.line hm
    have w := hwin e heT
    have w' := hwin e' heT'
    have lm := l.translate (-1)
    have lm' := l'.translate (-1)
    set F := Lc (D (-1) (L m R)) ∪ Lc (D (-1) (L m R'))
    set G := Uc (L m R) ∪ Uc (L m R')
    have hFG : Disjoint F G := by
      refine disjoint_union_left.2 ⟨disjoint_union_right.2 ⟨?_, ?_⟩,
        disjoint_union_right.2 ⟨?_, ?_⟩⟩
      · exact disj_Lc_Uc lm l hm hRs
      · exact disj_Lc_Uc lm l' hm h12
      · exact disj_Lc_Uc lm' l hm h21
      · exact disj_Lc_Uc lm' l' hm hRs'
    obtain ⟨B1, hB1F, -⟩ := lm.bdd_sides hm
    obtain ⟨B2, hB2F, -⟩ := lm'.bdd_sides hm
    obtain ⟨B3, -, hB3G⟩ := l.bdd_sides hm
    obtain ⟨B4, -, hB4G⟩ := l'.bdd_sides hm
    have F0 : ∀ z : ℂ, z.re ≤ 0 → (z ∈ F ↔ z.im ≤ b - fullTurn) := by
      intro z hz
      change z ∈ Lc (D (-1) (L m R)) ∨ z ∈ Lc (D (-1) (L m R')) ↔ _
      rw [(lm.side_left hm hz).1, (lm'.side_left hm hz).1, or_self]
      push_cast
      constructor <;> intro h <;> linarith
    have F1 : ∀ z : ℂ, m ≤ z.re → (z ∈ F ↔ z.im ≤ max e e' - fullTurn) := by
      intro z hz
      change z ∈ Lc (D (-1) (L m R)) ∨ z ∈ Lc (D (-1) (L m R')) ↔ _
      rw [(lm.side_right hm hz).1, (lm'.side_right hm hz).1, ← max_sub_sub_right, le_max_iff]
      push_cast
      simp only [mul_neg_one, ← sub_eq_add_neg]
    have G0 : ∀ z : ℂ, z.re ≤ 0 → (z ∈ G ↔ b ≤ z.im) := by
      intro z hz
      change z ∈ Uc (L m R) ∨ z ∈ Uc (L m R') ↔ _
      rw [(l.side_left hm hz).2, (l'.side_left hm hz).2, or_self]
    have G1 : ∀ z : ℂ, m ≤ z.re → (z ∈ G ↔ min e e' ≤ z.im) := by
      intro z hz
      change z ∈ Uc (L m R) ∨ z ∈ Uc (L m R') ↔ _
      rw [(l.side_right hm hz).2, (l'.side_right hm hz).2, min_le_iff]
    have hd1 : d ∈ Ioo (max e e' - fullTurn) (min e e') := by
      refine ⟨?_, lt_min w.1 w'.1⟩
      have := max_lt w.2 w'.2
      linarith
    obtain ⟨s, hs, hav⟩ := arc_between hP hm
      ((isClosed_Lc lm.proper).union (isClosed_Lc lm'.proper))
      ((isClosed_Uc l.proper).union (isClosed_Uc l'.proper)) hFG F0 F1 G0 G1
      ⟨max B1 B2, fun z hz => hz.elim (fun h => le_max_of_le_left (hB1F z h))
        (fun h => le_max_of_le_right (hB2F z h))⟩
      ⟨min (-B3) (-B4), fun z hz => hz.elim (fun h => min_le_of_left_le (hB3G z h))
        (fun h => min_le_of_right_le (hB4G z h))⟩
      (y0 := a) ⟨by linarith [hab.2], by linarith [hab.1]⟩ hd1
    have ls := hs.line hm
    have up : ∀ k : ℝ → ℂ, ProperLine k → (∀ z ∈ range (L m s), z ∉ Lc k) → range (L m s) ⊆ upSet k :=
      fun k _ h z hz => not_not.1 (h z hz)
    have dn : ∀ k : ℝ → ℂ, (∀ z ∈ range (L m s), z ∉ Uc k) → range (L m s) ⊆ downSet k :=
      fun k h z hz => not_not.1 (h z hz)
    have s1 : Lt (D (-1) (L m R)) (L m s) :=
      Lt.of_above lm ls hm (up _ lm.proper fun z hz h => (hav z hz).1 (Or.inl h))
    have s2 : Lt (D (-1) (L m R')) (L m s) :=
      Lt.of_above lm' ls hm (up _ lm'.proper fun z hz h => (hav z hz).1 (Or.inr h))
    have s3 : Lt (L m s) (L m R) := dn _ fun z hz h => (hav z hz).2 (Or.inl h)
    have s4 : Lt (L m s) (L m R') := dn _ fun z hz h => (hav z hz).2 (Or.inr h)
    have hsE : s.finish ∈ E false := by rw [hs.2.2.1]; exact hdE
    have f1 : s.finish = A.1.finish := by rw [hs.2.2.1, hA1.2.2.1]
    have f2 : R.finish = A.2.finish := by rw [hR.2.2.1, hA2.2.2.1, hee]
    refine ⟨s, f1, f2, good_of_lines hm hs hR hsE ?_ s1 s3, good_of_lines hm hs hR' hsE ?_ s2 s4⟩
    · rw [hR.2.2.1]; exact heT
    · rw [hR'.2.2.1]; exact heT'
  -- the target
  have rokA : Rok A.2 e0 := ⟨he0T, hA2, Lt.trans (hA1.line hm) (hA2.line hm) hm hA3 hA4⟩
  have rokB : Rok A'.2 eq := ⟨heqT, hB2, Lt.trans (hB1.line hm) (hB2.line hm) hm hB3 hB4⟩
  set q := L m A'.2 with hq
  have lq : Line m q b eq := hB2.line hm
  have qs : Lt (D (-1) q) q := rokB.2.2
  have main : ∀ n : ℕ, ∀ (p r : ℕ) (R : Curve), p + r = n → 1 ≤ p → 1 ≤ r → Rok R e0 →
      Lt (D (-(p:ℤ)) q) (L m R) → Lt (L m R) (D (r:ℤ) q) →
      Relation.ReflTransGen (Adj m a b E A.1.finish A.2.finish) R A'.2 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro p r R hn hp hr' hRok hlo hhi
    set e := e0 with hee
    obtain ⟨heT, hR, hRs⟩ := hRok
    have l := hR.line hm
    by_cases hbase : p = 1 ∧ r = 1
    · refine Relation.ReflTransGen.single (hadj R e A'.2 eq ⟨heT, hR, hRs⟩ rokB ?_ ?_ hee)
      · have h0 : Lt (D 0 (L m R)) (D 1 q) := by
          rw [D_zero]; rw [hbase.2] at hhi; simpa using hhi
        have := Lt.shift' lq h0 (-1) (-1) 0 (by ring) (by ring)
        rwa [D_zero] at this
      · rw [hbase.1] at hlo; simpa using hlo
    obtain ⟨p', hp'⟩ : ∃ p' : ℕ, p' = max (p-1) 1 := ⟨_, rfl⟩
    obtain ⟨r', hr''⟩ : ∃ r' : ℕ, r' = max (r-1) 1 := ⟨_, rfl⟩
    have hp1 : 1 ≤ p' := by omega
    have hr1 : 1 ≤ r' := by omega
    have w := hwin e heT
    have wq := hwin eq heqT
    have lm := l.translate (-1)
    have lup := l.translate 1
    have qlo := lq.translate (-(p':ℤ))
    have qhi := lq.translate (r':ℤ)
    have qmid := lq.translate ((r':ℤ)-1)
    have C1 : Lt (D (-1) (L m R)) (D 1 (L m R)) := Lt.iterate l hm hRs (by norm_num)
    have C2 : Lt (D (-1) (L m R)) (D (r':ℤ) q) := by
      have h0 : Lt (D 0 (L m R)) (D ((r':ℤ)+1) q) := by
        rw [D_zero]
        exact Lt.iterate_le lq hm qs (by omega : (r:ℤ) ≤ r'+1) hhi
      exact Lt.shift' lq h0 (-1) (-1) r' (by ring) (by ring)
    have C3 : Lt (D (-(p':ℤ)) q) (D 1 (L m R)) := by
      have h0 : Lt (D (-(p':ℤ)-1) q) (D 0 (L m R)) := by
        rw [D_zero]
        exact Lt.le_iterate lq hm qs l (by omega : -(p':ℤ)-1 ≤ -(p:ℤ)) hlo
      exact Lt.shift' l h0 1 (-(p':ℤ)) 1 (by ring) (by ring)
    have C4 : Lt (D (-(p':ℤ)) q) (D (r':ℤ) q) := Lt.iterate lq hm qs (by omega)
    have C5 : Lt (L m R) (D 1 (L m R)) := by
      have := Lt.iterate l hm hRs (i := 0) (k := 1) (by norm_num)
      rwa [D_zero] at this
    have C6 : Lt (D ((r':ℤ)-1) q) (D (r':ℤ) q) := Lt.iterate lq hm qs (by omega)
    have hpR : (1:ℝ) ≤ p' := by exact_mod_cast hp1
    have hrR : (1:ℝ) ≤ r' := by exact_mod_cast hr1
    have hpt : fullTurn ≤ fullTurn * p' := by
      simpa using mul_le_mul_of_nonneg_left hpR fullTurn_pos.le
    have hrt : fullTurn ≤ fullTurn * r' := by
      simpa using mul_le_mul_of_nonneg_left hrR fullTurn_pos.le
    have hrt0 : 0 ≤ fullTurn * ((r':ℝ) - 1) := mul_nonneg fullTurn_pos.le (by linarith)
    have hlow : eq - fullTurn * p' < e := by linarith [wq.2, w.1]
    have hhigh : e < eq + fullTurn * r' := by linarith [w.2, wq.1]
    obtain ⟨ε1, hε1, n1⟩ := l.near hm
    obtain ⟨ε2, hε2, n2⟩ := lm.near hm
    obtain ⟨ε3, hε3, n3⟩ := qlo.near hm
    obtain ⟨ε, hε, h1, h2, h3, h4, h5'⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε1 ∧ ε ≤ ε2 ∧ ε ≤ ε3 ∧ ε < m/2 ∧
        ε ≤ 1/2 := by
      refine ⟨min (min ε1 ε2) (min ε3 (min (m/4) (1/2))), ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact lt_min (lt_min hε1 hε2) (lt_min hε3 (lt_min (by linarith) (by norm_num)))
      · exact le_trans (min_le_left _ _) (min_le_left _ _)
      · exact le_trans (min_le_left _ _) (min_le_right _ _)
      · exact le_trans (min_le_right _ _) (min_le_left _ _)
      · exact lt_of_le_of_lt (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
          (by linarith)
      · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    obtain ⟨δ1, hδ1, hδm, m1⟩ := l.near_right hm
    obtain ⟨δ2, hδ2, -, m2⟩ := lm.near_right hm
    obtain ⟨δ3, hδ3, -, m3⟩ := qlo.near_right hm
    obtain ⟨δ4, hδ4, -, m4⟩ := lup.near_right hm
    obtain ⟨δ5, hδ5, -, m5⟩ := qhi.near_right hm
    obtain ⟨δ, hδ, d1, d2, d3, d4, d5⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ1 ∧ δ ≤ δ2 ∧ δ ≤ δ3 ∧
        δ ≤ δ4 ∧ δ ≤ δ5 := by
      refine ⟨min (min δ1 δ2) (min δ3 (min δ4 δ5)), ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact lt_min (lt_min hδ1 hδ2) (lt_min hδ3 (lt_min hδ4 hδ5))
      · exact le_trans (min_le_left _ _) (min_le_left _ _)
      · exact le_trans (min_le_left _ _) (min_le_right _ _)
      · exact le_trans (min_le_right _ _) (min_le_left _ _)
      · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
      · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    have hδm' : δ < m/2 := lt_of_le_of_lt d1 hδm
    set N : Set ℂ := ({z | z.im ≤ b - ε} ∪ {z | ε ≤ z.re}) ∩ {z | z.re ≤ m - δ}
    set H0 : Set ℂ := {z | z.re ≤ ε} ∩ {z | b + fullTurn - ε ≤ z.im}
    set H1 : Set ℂ := {z | m - δ ≤ z.re} ∩ {z | e + 1 ≤ z.im}
    set H2 : Set ℂ := {z | m - δ ≤ z.re} ∩ {z | z.im ≤ e - 1}
    set F := Lc (D (-1) (L m R)) ∪ Lc (D (-(p':ℤ)) q) ∪ (Lc (L m R) ∩ Lc (D ((r':ℤ)-1) q) ∩ N) ∪ H2
      with hF
    set G := Uc (D 1 (L m R)) ∪ Uc (D (r':ℤ) q) ∪ H0 ∪ H1 with hG
    have hN : IsClosed N := ((isClosed_le Complex.continuous_im continuous_const).union
      (isClosed_le continuous_const Complex.continuous_re)).inter
      (isClosed_le Complex.continuous_re continuous_const)
    have hH0 : IsClosed H0 := (isClosed_le Complex.continuous_re continuous_const).inter
      (isClosed_le continuous_const Complex.continuous_im)
    have hH1 : IsClosed H1 := (isClosed_le continuous_const Complex.continuous_re).inter
      (isClosed_le continuous_const Complex.continuous_im)
    have hH2 : IsClosed H2 := (isClosed_le continuous_const Complex.continuous_re).inter
      (isClosed_le Complex.continuous_im continuous_const)
    have hFc : IsClosed F := (((isClosed_Lc lm.proper).union (isClosed_Lc qlo.proper)).union
      (((isClosed_Lc l.proper).inter (isClosed_Lc qmid.proper)).inter hN)).union hH2
    have hGc : IsClosed G := (((isClosed_Uc lup.proper).union (isClosed_Uc qhi.proper)).union
      hH0).union hH1
    have hFG : Disjoint F G := by
      have T1 : Disjoint (Lc (D (-1) (L m R))) H0 := by
        rw [disjoint_left]
        rintro z hz ⟨hz1, hz2⟩
        have := n2 z hz (le_trans hz1 h2)
        change b + fullTurn - ε ≤ z.im at hz2
        push_cast at this
        linarith
      have T2 : Disjoint (Lc (D (-(p':ℤ)) q)) H0 := by
        rw [disjoint_left]
        rintro z hz ⟨hz1, hz2⟩
        have h6 := n3 z hz (le_trans hz1 h3)
        change b + fullTurn - ε ≤ z.im at hz2
        push_cast at h6
        linarith
      have T3 : Disjoint (Lc (L m R)) H0 := by
        rw [disjoint_left]
        rintro z hz ⟨hz1, hz2⟩
        have := n1 z hz (le_trans hz1 h1)
        change b + fullTurn - ε ≤ z.im at hz2
        linarith
      have U1 : Disjoint (Lc (D (-1) (L m R))) H1 := by
        rw [disjoint_left]
        rintro z hz ⟨hz1, hz2⟩
        change m - δ ≤ z.re at hz1
        change e + 1 ≤ z.im at hz2
        have := (m2 z (by linarith)).1 hz
        push_cast at this
        linarith
      have U2 : Disjoint (Lc (D (-(p':ℤ)) q)) H1 := by
        rw [disjoint_left]
        rintro z hz ⟨hz1, hz2⟩
        change m - δ ≤ z.re at hz1
        change e + 1 ≤ z.im at hz2
        have := (m3 z (by linarith)).1 hz
        push_cast at this
        linarith
      have U3 : Disjoint (Lc (L m R)) H1 := by
        rw [disjoint_left]
        rintro z hz ⟨hz1, hz2⟩
        change m - δ ≤ z.re at hz1
        change e + 1 ≤ z.im at hz2
        have := (m1 z (by linarith)).1 hz
        linarith
      have V1 : Disjoint H2 (Uc (D 1 (L m R))) := by
        rw [disjoint_left]
        rintro z ⟨hz1, hz2⟩ hz
        change m - δ ≤ z.re at hz1
        change z.im ≤ e - 1 at hz2
        have := (m4 z (by linarith)).2 hz
        push_cast at this
        linarith
      have V2 : Disjoint H2 (Uc (D (r':ℤ) q)) := by
        rw [disjoint_left]
        rintro z ⟨hz1, hz2⟩ hz
        change m - δ ≤ z.re at hz1
        change z.im ≤ e - 1 at hz2
        have := (m5 z (by linarith)).2 hz
        push_cast at this
        linarith
      have V3 : Disjoint H2 H0 := by
        rw [disjoint_left]
        rintro z ⟨hz1, -⟩ ⟨hz2, -⟩
        change m - δ ≤ z.re at hz1
        change z.re ≤ ε at hz2
        linarith
      have V4 : Disjoint H2 H1 := by
        rw [disjoint_left]
        rintro z ⟨-, hz1⟩ ⟨-, hz2⟩
        change z.im ≤ e - 1 at hz1
        change e + 1 ≤ z.im at hz2
        linarith
      have sub1 : Lc (L m R) ∩ Lc (D ((r':ℤ)-1) q) ∩ N ⊆ Lc (L m R) :=
        inter_subset_left.trans inter_subset_left
      have sub2 : Lc (L m R) ∩ Lc (D ((r':ℤ)-1) q) ∩ N ⊆ Lc (D ((r':ℤ)-1) q) :=
        inter_subset_left.trans inter_subset_right
      refine disjoint_union_left.2 ⟨disjoint_union_left.2 ⟨disjoint_union_left.2 ⟨?_, ?_⟩, ?_⟩, ?_⟩
      · exact disjoint_union_right.2 ⟨disjoint_union_right.2 ⟨disjoint_union_right.2
          ⟨disj_Lc_Uc lm lup hm C1, disj_Lc_Uc lm qhi hm C2⟩, T1⟩, U1⟩
      · exact disjoint_union_right.2 ⟨disjoint_union_right.2 ⟨disjoint_union_right.2
          ⟨disj_Lc_Uc qlo lup hm C3, disj_Lc_Uc qlo qhi hm C4⟩, T2⟩, U2⟩
      · exact disjoint_union_right.2 ⟨disjoint_union_right.2 ⟨disjoint_union_right.2
          ⟨(disj_Lc_Uc l lup hm C5).mono_left sub1, (disj_Lc_Uc qmid qhi hm C6).mono_left sub2⟩,
          T3.mono_left sub1⟩, U3.mono_left sub1⟩
      · exact disjoint_union_right.2 ⟨disjoint_union_right.2 ⟨disjoint_union_right.2
          ⟨V1, V2⟩, V3⟩, V4⟩
    have F0 : ∀ z : ℂ, z.re ≤ 0 → (z ∈ F ↔ z.im ≤ b - ε) := by
      intro z hz
      have h7 : z ∉ H2 := fun h => by
        have h8 : m - δ ≤ z.re := h.1
        linarith
      have h9 : z.re ≤ m - δ := by linarith
      change (((z ∈ Lc (D (-1) (L m R)) ∨ z ∈ Lc (D (-(p':ℤ)) q)) ∨
        ((z ∈ Lc (L m R) ∧ z ∈ Lc (D ((r':ℤ)-1) q)) ∧
          ((z.im ≤ b - ε ∨ ε ≤ z.re) ∧ z.re ≤ m - δ))) ∨ z ∈ H2) ↔ _
      simp only [h7, or_false, h9, and_true]
      rw [(lm.side_left hm hz).1, (qlo.side_left hm hz).1, (l.side_left hm hz).1,
        (qmid.side_left hm hz).1]
      push_cast
      constructor
      · rintro ((h | h) | ⟨-, h | h⟩)
        · linarith
        · linarith
        · exact h
        · linarith
      · intro h
        exact Or.inr ⟨⟨by linarith, by linarith⟩, Or.inl h⟩
    set a1 := max (max (e - fullTurn) (eq - fullTurn * p')) (e - 1) with ha1
    have F1 : ∀ z : ℂ, m ≤ z.re → (z ∈ F ↔ z.im ≤ a1) := by
      intro z hz
      have h9 : ¬ z.re ≤ m - δ := by intro h; linarith
      have h7 : z ∈ H2 ↔ z.im ≤ e - 1 := ⟨fun h => h.2, fun h => ⟨show m - δ ≤ z.re by linarith, h⟩⟩
      change (((z ∈ Lc (D (-1) (L m R)) ∨ z ∈ Lc (D (-(p':ℤ)) q)) ∨
        ((z ∈ Lc (L m R) ∧ z ∈ Lc (D ((r':ℤ)-1) q)) ∧
          ((z.im ≤ b - ε ∨ ε ≤ z.re) ∧ z.re ≤ m - δ))) ∨ z ∈ H2) ↔ _
      simp only [h9, and_false, or_false]
      rw [(lm.side_right hm hz).1, (qlo.side_right hm hz).1, h7, ha1, le_max_iff, le_max_iff]
      push_cast
      simp only [mul_neg_one, mul_neg, ← sub_eq_add_neg, mul_one]
    have G0 : ∀ z : ℂ, z.re ≤ 0 → (z ∈ G ↔ b + fullTurn - ε ≤ z.im) := by
      intro z hz
      have h7 : z ∉ H1 := fun h => by
        have h8 : m - δ ≤ z.re := h.1
        linarith
      change (((z ∈ Uc (D 1 (L m R)) ∨ z ∈ Uc (D (r':ℤ) q)) ∨
        (z.re ≤ ε ∧ b + fullTurn - ε ≤ z.im)) ∨ z ∈ H1) ↔ _
      simp only [h7, or_false]
      rw [(lup.side_left hm hz).2, (qhi.side_left hm hz).2]
      push_cast
      constructor
      · rintro ((h | h) | h)
        · linarith
        · linarith
        · exact h.2
      · intro h
        exact Or.inr ⟨le_trans hz hε.le, h⟩
    set c1 := min (min (e + fullTurn) (eq + fullTurn * r')) (e + 1) with hc1
    have G1 : ∀ z : ℂ, m ≤ z.re → (z ∈ G ↔ c1 ≤ z.im) := by
      intro z hz
      have h7 : z ∈ H1 ↔ e + 1 ≤ z.im := ⟨fun h => h.2, fun h => ⟨show m - δ ≤ z.re by linarith, h⟩⟩
      have h6 : ¬ z.re ≤ ε := by intro h; linarith
      change (((z ∈ Uc (D 1 (L m R)) ∨ z ∈ Uc (D (r':ℤ) q)) ∨
        (z.re ≤ ε ∧ b + fullTurn - ε ≤ z.im)) ∨ z ∈ H1) ↔ _
      simp only [h6, false_and, or_false]
      rw [(lup.side_right hm hz).2, (qhi.side_right hm hz).2, h7, hc1, min_le_iff, min_le_iff]
      push_cast
      simp only [mul_one]
    have hy1m : e ∈ Ioo a1 c1 := by
      constructor
      · exact max_lt (max_lt (by linarith [fullTurn_pos]) hlow) (by linarith)
      · exact lt_min (lt_min (by linarith [fullTurn_pos]) hhigh) (by linarith)
    obtain ⟨B1, hB1F, -⟩ := lm.bdd_sides hm
    obtain ⟨B2, hB2F, -⟩ := qlo.bdd_sides hm
    obtain ⟨B3, hB3F, -⟩ := l.bdd_sides hm
    obtain ⟨B4, -, hB4G⟩ := lup.bdd_sides hm
    obtain ⟨B5, -, hB5G⟩ := qhi.bdd_sides hm
    have hFb : ∃ B : ℝ, ∀ z ∈ F, z.im ≤ B := by
      refine ⟨max (max (max B1 B2) B3) (e - 1), fun z hz => ?_⟩
      rcases hz with ((h | h) | h) | h
      · exact le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (hB1F z h)))
      · exact le_max_of_le_left (le_max_of_le_left (le_max_of_le_right (hB2F z h)))
      · exact le_max_of_le_left (le_max_of_le_right (hB3F z h.1.1))
      · exact le_max_of_le_right h.2
    have hGb : ∃ B : ℝ, ∀ z ∈ G, B ≤ z.im := by
      refine ⟨min (min (min (-B4) (-B5)) (b + fullTurn - ε)) (e + 1), fun z hz => ?_⟩
      rcases hz with ((h | h) | h) | h
      · exact min_le_of_left_le (min_le_of_left_le (min_le_of_left_le (hB4G z h)))
      · exact min_le_of_left_le (min_le_of_left_le (min_le_of_right_le (hB5G z h)))
      · exact min_le_of_left_le (min_le_of_right_le h.2)
      · exact min_le_of_right_le h.2
    obtain ⟨s, hs, hav⟩ := arc_between hP hm hFc hGc hFG F0 F1 G0 G1 hFb hGb (y0 := b)
      (y1 := e) ⟨by linarith, by linarith⟩ hy1m
    have ls := hs.line hm
    have s1 : Lt (D (-1) (L m R)) (L m s) :=
      Lt.of_above lm ls hm fun z hz => not_not.1 fun h => (hav z hz).1 (Or.inl (Or.inl (Or.inl h)))
    have s2 : Lt (D (-(p':ℤ)) q) (L m s) :=
      Lt.of_above qlo ls hm fun z hz => not_not.1 fun h => (hav z hz).1 (Or.inl (Or.inl (Or.inr h)))
    have s3 : Lt (L m s) (D 1 (L m R)) :=
      fun z hz => not_not.1 fun h => (hav z hz).2 (Or.inl (Or.inl (Or.inl h)))
    have s4 : Lt (L m s) (D (r':ℤ) q) :=
      fun z hz => not_not.1 fun h => (hav z hz).2 (Or.inl (Or.inl (Or.inr h)))
    have sself : Lt (D (-1) (L m s)) (L m s) := by
      have lsm := ls.translate (-1)
      refine Lt.of_disj lsm ls hm ?_ (by push_cast; linarith [fullTurn_pos])
      rw [disjoint_left]
      rintro x ⟨t, ht⟩ hx
      have hy : deck 1 x ∈ range (L m s) := by
        refine ⟨t, ?_⟩
        rw [← ht]
        change _ = deck 1 (deck (-1) (L m s t))
        rw [deck_deck]; norm_num [deck_zero]
      have x1 : x ∈ downSet (L m R) := by
        have h6 := down_deck lup.proper (fun k => by rw [D_D]; exact (l.translate _).proper) (-1) (s3 hy)
        rw [D_D, deck_deck] at h6
        norm_num [deck_zero, D_zero] at h6
        exact h6
      have x2 : x ∈ downSet (D ((r':ℤ)-1) q) := by
        have h6 := down_deck qhi.proper (fun k => by rw [D_D]; exact (lq.translate _).proper) (-1) (s4 hy)
        rw [D_D, deck_deck] at h6
        have e1 : (-1:ℤ) + r' = r' - 1 := by ring
        norm_num [deck_zero] at h6
        rwa [e1] at h6
      have x3 : x ∉ N := by
        intro h6
        refine (hav x hx).1 (Or.inl (Or.inr ⟨⟨fun hu => ?_, fun hu => ?_⟩, h6⟩))
        · exact disjoint_left.1 l.proper.sides.2.2.1 hu x1
        · exact disjoint_left.1 qmid.proper.sides.2.2.1 hu x2
      rcases le_or_gt x.re (m - δ) with x0 | x0
      · have x4 : b - ε < x.im := not_le.1 fun h => x3 ⟨Or.inl h, x0⟩
        have x5 : x.re < ε := not_le.1 fun h => x3 ⟨Or.inr h, x0⟩
        refine (hav _ hy).2 (Or.inl (Or.inr ⟨?_, ?_⟩))
        · change (deck 1 x).re ≤ ε
          rw [deck_re]; exact x5.le
        · change b + fullTurn - ε ≤ (deck 1 x).im
          rw [deck_im]; push_cast; linarith
      · have x4 : e - 1 < x.im := not_le.1 fun h =>
          (hav x hx).1 (Or.inr ⟨show m - δ ≤ x.re from x0.le, h⟩)
        refine (hav _ hy).2 (Or.inr ⟨?_, ?_⟩)
        · change m - δ ≤ (deck 1 x).re
          rw [deck_re]; exact x0.le
        · change e + 1 ≤ (deck 1 x).im
          rw [deck_im]; push_cast; linarith
    have rok : Rok s e := ⟨heT, hs, sself⟩
    have s5 : Lt (D (-1) (L m s)) (L m R) := by
      have h0 : Lt (D 0 (L m s)) (D 1 (L m R)) := by rwa [D_zero]
      have := Lt.shift' l h0 (-1) (-1) 0 (by ring) (by ring)
      rwa [D_zero] at this
    have step := hadj R e s e ⟨heT, hR, hRs⟩ rok s1 s5 hee
    exact Relation.ReflTransGen.head step
      (ih (p' + r') (by omega) p' r' s rfl hp1 hr1 rok s2 s4)
  -- the two translates which enclose the first arc
  have l := hA2.line hm
  have w := hwin e0 he0T
  have wq := hwin eq heqT
  obtain ⟨B1, hB1b⟩ := l.bdd hm
  obtain ⟨B2, hB2b⟩ := lq.bdd hm
  obtain ⟨n, hn⟩ := exists_nat_gt (B1 + B2)
  set p := n + 1
  have hpn : B1 + B2 < fullTurn * (p:ℝ) := by
    have h1 : (n:ℝ) ≤ fullTurn * (p:ℝ) := by
      have h2 : (1:ℝ) * (n:ℝ) ≤ fullTurn * (p:ℝ) := by
        refine mul_le_mul (by linarith) ?_ (Nat.cast_nonneg n) fullTurn_pos.le
        simp [p]
      simpa using h2
    linarith
  have hp1 : (1:ℝ) ≤ p := by simp [p]
  have hpt : fullTurn ≤ fullTurn * (p:ℝ) := by
    simpa using mul_le_mul_of_nonneg_left hp1 fullTurn_pos.le
  have far : ∀ j : ℤ, B1 + B2 < |fullTurn * (j:ℝ)| →
      Disjoint (D j q '' Ioo 0 1) (L m A.2 '' Ioo 0 1) := by
    intro j hj
    rw [disjoint_left]
    rintro z ⟨t, -, rfl⟩ ⟨u, -, hu⟩
    have h1 := congrArg Complex.im hu
    change _ = (deck j (q t)).im at h1
    rw [deck_im] at h1
    have h2 := abs_le.1 (hB1b u)
    have h3 := abs_le.1 (hB2b t)
    change -B1 ≤ (L m A.2 u).im ∧ (L m A.2 u).im ≤ B1 at h2
    have h4 : |fullTurn * (j:ℝ)| ≤ B1 + B2 := abs_le.2 ⟨by linarith [h2.1, h3.2], by linarith [h2.2, h3.1]⟩
    linarith
  have habs : |fullTurn * (p:ℝ)| = fullTurn * p := abs_of_nonneg (le_trans fullTurn_pos.le hpt)
  have lo : Lt (D (-(p:ℤ)) q) (L m A.2) := by
    have lq' := lq.translate (-(p:ℤ))
    have hc : ((-(p:ℤ) : ℤ) : ℝ) = -(p:ℝ) := by push_cast; ring
    refine Lt.of_disj lq' l hm (lq'.disj l hm ?_ ?_ (far _ ?_)) ?_
    · rw [hc, mul_neg]; intro h; linarith [fullTurn_pos]
    · rw [hc, mul_neg]; intro h; linarith [w.1, wq.2]
    · rw [hc, mul_neg, abs_neg, habs]; exact hpn
    · rw [hc, mul_neg]; linarith [w.1, wq.2]
  have hi : Lt (L m A.2) (D (p:ℤ) q) := by
    have lq' := lq.translate (p:ℤ)
    have hc : (((p:ℤ) : ℤ) : ℝ) = (p:ℝ) := by push_cast; ring
    refine Lt.of_disj l lq' hm (l.disj lq' hm ?_ ?_ (far _ ?_).symm) ?_
    · rw [hc]; intro h; linarith [fullTurn_pos]
    · rw [hc]; intro h; linarith [wq.1, w.2]
    · rw [hc, habs]; exact hpn
    · rw [hc]; linarith [wq.1, w.2]
  exact main (p+p) p p A.2 rfl (by simp [p]) (by simp [p]) rokA lo hi

end

end IGBlueprint.Lib.N77_4Chain

end N77_4Chain

section N77_4Edge

/-!
77.4: the disk angle along the outer edge of the strip, and `good_chain` in terms of the disk
coordinate. The disk coordinate is holomorphic, never zero, `2πi`-periodic and has a unimodular limit at
every point of the edge, so its logarithm has a limit there and the angle read is periodic mod `2π`.
Hence the two receiving sets stay apart mod `2π`.
-/

set_option autoImplicit false
open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N77_4Chain
open IGBlueprint

def oStrip (m : ℝ) : Set ℂ := {w | w.re ∈ Ioo 0 m}

/-- The logarithm of the disk coordinate, 0 at the outer edge at height 0. -/
noncomputable def lift (m : ℝ) (F : ℂ → ℂ) : ℂ → ℂ :=
  Classical.epsilon fun ζ => DifferentiableOn ℂ ζ (oStrip m) ∧
    (∀ w ∈ oStrip m, Complex.exp (ζ w) = F w) ∧ Tendsto ζ (𝓝[oStrip m] (m : ℂ)) (𝓝 0)

noncomputable def angle (m : ℝ) (F : ℂ → ℂ) (y : ℝ) : ℝ :=
  (limUnder (𝓝[oStrip m] ((m : ℂ) + y * Complex.I)) (lift m F)).im

theorem isOpen_oStrip (m : ℝ) : IsOpen (oStrip m) := isOpen_Ioo.preimage Complex.continuous_re

theorem convex_oStrip (m : ℝ) : Convex ℝ (oStrip m) :=
  (convex_Ioo (0:ℝ) m).linear_preimage Complex.reLm

theorem edge_mem_closure {m : ℝ} (hm : 0 < m) (y : ℝ) : (m : ℂ) + y * Complex.I ∈ closure (oStrip m) := by
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  have h1 : 0 < min (ε/2) (m/2) := lt_min (half_pos hε) (half_pos hm)
  refine ⟨((m - min (ε/2) (m/2) : ℝ) : ℂ) + y * Complex.I, ?_, ?_⟩
  · have h2 := min_le_right (ε/2) (m/2)
    have e : (((m - min (ε/2) (m/2) : ℝ) : ℂ) + y * Complex.I).re = m - min (ε/2) (m/2) := by
      rw [Complex.add_re, Complex.ofReal_re]; simp
    change _ ∈ Ioo 0 m
    rw [e]; exact ⟨by linarith, by linarith⟩
  · have e : (m : ℂ) + y * Complex.I - (((m - min (ε/2) (m/2) : ℝ) : ℂ) + y * Complex.I)
        = (min (ε/2) (m/2) : ℝ) := by push_cast; ring
    rw [Complex.dist_eq, e, Complex.norm_real, Real.norm_of_nonneg h1.le]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)

/-- A continuous logarithm has a limit wherever the function has a nonzero one. -/
theorem lim_log {m : ℝ} (hm : 0 < m) {F ζ : ℂ → ℂ} (hζ : ContinuousOn ζ (oStrip m))
    (he : ∀ w ∈ oStrip m, Complex.exp (ζ w) = F w) {y : ℝ} {c : ℂ} (hc : c ≠ 0)
    (hF : Tendsto F (𝓝[oStrip m] ((m : ℂ) + y * Complex.I)) (𝓝 c)) :
    ∃ L : ℂ, Complex.exp L = c ∧ Tendsto ζ (𝓝[oStrip m] ((m : ℂ) + y * Complex.I)) (𝓝 L) := by
  set p := (m : ℂ) + y * Complex.I with hp
  have hdiv : Tendsto (fun w => F w / c) (𝓝[oStrip m] p) (𝓝 1) := by
    have := hF.div_const c; rwa [div_self hc] at this
  have h1 : ∀ᶠ w in 𝓝[oStrip m] p, F w / c ∈ Metric.ball (1:ℂ) (1/2) :=
    hdiv (Metric.ball_mem_nhds _ (by norm_num))
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhdsWithin_iff.1 h1
  set T := Metric.ball p r ∩ oStrip m with hT
  have hTne : T.Nonempty := by
    obtain ⟨w, hw, hd⟩ := Metric.mem_closure_iff.1 (edge_mem_closure hm y) r hr
    exact ⟨w, by rw [Metric.mem_ball, dist_comm]; exact hd, hw⟩
  have hTc : Convex ℝ T := (convex_ball p r).inter (convex_oStrip m)
  have hslit : ∀ w ∈ T, F w / c ∈ Complex.slitPlane := by
    intro w hw
    have h2 : F w / c ∈ Metric.ball (1:ℂ) (1/2) := hsub hw
    rw [Metric.mem_ball, Complex.dist_eq] at h2
    refine Complex.mem_slitPlane_iff.2 (Or.inl ?_)
    have h3 := (abs_le.1 (Complex.abs_re_le_norm (F w / c - 1))).1
    rw [Complex.sub_re, Complex.one_re] at h3
    linarith
  have hlog : ContinuousOn (fun w => Complex.log (F w / c)) T := by
    have h4 : ContinuousOn F T :=
      (Complex.continuous_exp.comp_continuousOn (hζ.mono inter_subset_right)).congr
        fun w hw => (he w hw.2).symm
    exact (h4.div_const c).clog hslit
  have : PreconnectedSpace T := Subtype.preconnectedSpace hTc.isPreconnected
  obtain ⟨w0, hw0⟩ := hTne
  set ξ : ℂ → ℂ := fun w => ζ w - Complex.log (F w / c) with hξ
  have hξc : ContinuousOn ξ T := (hζ.mono inter_subset_right).sub hlog
  have hexp : ∀ w ∈ T, Complex.exp (ξ w) = c := by
    intro w hw
    have h5 : F w / c ≠ 0 := Complex.slitPlane_ne_zero (hslit w hw)
    have h6 : F w ≠ 0 := by rw [← he w hw.2]; exact Complex.exp_ne_zero _
    rw [hξ]
    change Complex.exp (ζ w - Complex.log (F w / c)) = c
    rw [Complex.exp_sub, Complex.exp_log h5, he w hw.2]
    field_simp
  have hconst : ∀ w ∈ T, ξ w = ξ w0 := by
    intro w hw
    have := IGBlueprint.Lib.N27_3.sub_const_of_exp_eq (X := T) (A := fun x => ξ x)
      (B := fun _ => ξ w0) hξc.restrict continuous_const
      (fun x => (hexp x x.2).trans (hexp w0 hw0).symm) ⟨w0, hw0⟩ ⟨w, hw⟩
    simpa using this
  refine ⟨ξ w0, hexp w0 hw0, ?_⟩
  have h7 : Tendsto (fun w => ξ w0 + Complex.log (F w / c)) (𝓝[oStrip m] p) (𝓝 (ξ w0 + Complex.log 1)) :=
    tendsto_const_nhds.add (hdiv.clog Complex.one_mem_slitPlane)
  rw [Complex.log_one, add_zero] at h7
  refine h7.congr' ?_
  have h8 : ∀ᶠ w in 𝓝[oStrip m] p, w ∈ T :=
    Filter.inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds p hr)) self_mem_nhdsWithin
  filter_upwards [h8] with w hw
  rw [← hconst w hw, hξ]
  change ζ w - Complex.log (F w / c) + Complex.log (F w / c) = ζ w
  ring

theorem exists_lift {m : ℝ} (hm : 0 < m) {F : ℂ → ℂ} (hd : DifferentiableOn ℂ F (oStrip m))
    (h0 : ∀ w ∈ oStrip m, F w ≠ 0) (h1 : Tendsto F (𝓝[oStrip m] (m : ℂ)) (𝓝 1)) :
    ∃ ζ : ℂ → ℂ, DifferentiableOn ℂ ζ (oStrip m) ∧ (∀ w ∈ oStrip m, Complex.exp (ζ w) = F w) ∧
      Tendsto ζ (𝓝[oStrip m] (m : ℂ)) (𝓝 0) := by
  have hne : (oStrip m).Nonempty := by
    have h2 : ((m/2 : ℝ) : ℂ).re = m/2 := Complex.ofReal_re _
    exact ⟨((m/2 : ℝ) : ℂ), by change _ ∈ Ioo 0 m; rw [h2]; exact ⟨by linarith, by linarith⟩⟩
  have : ContractibleSpace (oStrip m) := (convex_oStrip m).contractibleSpace hne
  have : LocallyPathConnectedSpace (oStrip m) := (isOpen_oStrip m).locallyPathConnectedSpace
  obtain ⟨Z, hZ⟩ := IGBlueprint.Lib.N27_3.exists_log_lift (X := oStrip m)
    ⟨(oStrip m).restrict F, hd.continuousOn.restrict⟩ (fun x => h0 x x.2)
  classical
  set z : ℂ → ℂ := fun w => if h : w ∈ oStrip m then Z ⟨w, h⟩ else 0 with hz
  have hzr : (oStrip m).domRestrict z = Z := by
    funext x
    change z x = Z x
    rw [hz]
    exact dif_pos x.2
  have hzc : ContinuousOn z (oStrip m) := by
    rw [continuousOn_iff_continuous_restrict, hzr]; exact Z.continuous
  have hze : ∀ w ∈ oStrip m, Complex.exp (z w) = F w := by
    intro w hw
    have h2 : z w = Z ⟨w, hw⟩ := dif_pos hw
    rw [h2]; exact hZ ⟨w, hw⟩
  have hzd : DifferentiableOn ℂ z (oStrip m) := by
    intro w hw
    have hFw := h0 w hw
    have hFd : DifferentiableAt ℂ F w := (hd w hw).differentiableAt ((isOpen_oStrip m).mem_nhds hw)
    have hg : DifferentiableAt ℂ (fun v => z w + Complex.log (F v / F w)) w := by
      refine (DifferentiableAt.clog (hFd.div_const _) ?_).const_add _
      rw [div_self hFw]; exact Complex.one_mem_slitPlane
    refine (hg.congr_of_eventuallyEq ?_).differentiableWithinAt
    have hzat : ContinuousAt z w := hzc.continuousAt ((isOpen_oStrip m).mem_nhds hw)
    have hn : ∀ᶠ v in 𝓝 w, z v - z w ∈ {u : ℂ | u.im ∈ Ioo (-π) π} := by
      have h3 : Tendsto (fun v => z v - z w) (𝓝 w) (𝓝 0) := by
        have := hzat.tendsto.sub_const (z w); rwa [sub_self] at this
      refine h3 ((isOpen_Ioo.preimage Complex.continuous_im).mem_nhds ?_)
      exact ⟨by rw [Complex.zero_im]; linarith [Real.pi_pos], by rw [Complex.zero_im]; exact Real.pi_pos⟩
    filter_upwards [hn, (isOpen_oStrip m).mem_nhds hw] with v hv hvs
    have h4 : F v / F w = Complex.exp (z v - z w) := by
      rw [Complex.exp_sub, hze v hvs, hze w hw]
    rw [h4, Complex.log_exp hv.1 hv.2.le]; ring
  have h1' : Tendsto F (𝓝[oStrip m] ((m : ℂ) + (0:ℝ) * Complex.I)) (𝓝 1) := by simpa using h1
  obtain ⟨L, hL, hlim⟩ := lim_log hm hzc hze one_ne_zero h1'
  have hlim' : Tendsto z (𝓝[oStrip m] (m : ℂ)) (𝓝 L) := by simpa using hlim
  refine ⟨fun w => z w - L, hzd.sub_const _, fun w hw => ?_, ?_⟩
  · rw [Complex.exp_sub, hL, div_one]; exact hze w hw
  · have := hlim'.sub_const L; rwa [sub_self] at this

/-- The angle read on the edge is periodic mod `2π`. -/
theorem angle_periodic {m : ℝ} (hm : 0 < m) {F : ℂ → ℂ} (hd : DifferentiableOn ℂ F (oStrip m))
    (h0 : ∀ w ∈ oStrip m, F w ≠ 0) (hper : ∀ (w : ℂ) (k : ℤ), F (w + k * (2 * π * Complex.I)) = F w)
    (h1 : Tendsto F (𝓝[oStrip m] (m : ℂ)) (𝓝 1))
    (hE : ∀ y ∈ Ioo 0 fullTurn, ∃ a ∈ Ioo 0 fullTurn,
      Tendsto F (𝓝[oStrip m] ((m : ℂ) + y * Complex.I)) (𝓝 (cis a)))
    (y : ℝ) (k : ℤ) : cis (angle m F (y + fullTurn * k)) = cis (angle m F y) := by
  have htp : 0 < fullTurn := by unfold fullTurn; positivity
  have hz := Classical.epsilon_spec (exists_lift hm hd h0 h1)
  change DifferentiableOn ℂ (lift m F) (oStrip m) ∧ (∀ w ∈ oStrip m, Complex.exp (lift m F w) = F w) ∧
    Tendsto (lift m F) (𝓝[oStrip m] (m : ℂ)) (𝓝 0) at hz
  have shift : ∀ (y : ℝ) (k : ℤ) (c : ℂ),
      Tendsto F (𝓝[oStrip m] ((m : ℂ) + y * Complex.I)) (𝓝 c) →
      Tendsto F (𝓝[oStrip m] ((m : ℂ) + ((y + fullTurn * k : ℝ) : ℂ) * Complex.I)) (𝓝 c) := by
    intro y k c h
    set t : ℂ → ℂ := fun w => w + ((-k : ℤ) : ℂ) * (2 * π * Complex.I) with ht
    have h2 : Tendsto t (𝓝[oStrip m] ((m : ℂ) + ((y + fullTurn * k : ℝ) : ℂ) * Complex.I))
        (𝓝[oStrip m] ((m : ℂ) + y * Complex.I)) := by
      have h3 : t ((m : ℂ) + ((y + fullTurn * k : ℝ) : ℂ) * Complex.I) = (m : ℂ) + y * Complex.I := by
        rw [ht]; unfold fullTurn; push_cast; ring
      rw [← h3]
      refine ContinuousWithinAt.tendsto_nhdsWithin
        (continuous_id.add continuous_const).continuousWithinAt fun w hw => ?_
      have h4 : (t w).re = w.re := by rw [ht]; simp
      change (t w).re ∈ Ioo 0 m
      rw [h4]; exact hw
    refine (h.comp h2).congr fun w => ?_
    exact hper w (-k)
  have uni : ∀ y : ℝ, ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ k : ℤ,
      Tendsto F (𝓝[oStrip m] ((m : ℂ) + ((y + fullTurn * k : ℝ) : ℂ) * Complex.I)) (𝓝 c) := by
    intro y
    set n := toIcoDiv htp 0 y with hn
    set y0 := toIcoMod htp 0 y with hy0
    have hy : y = y0 + fullTurn * n := by
      have := toIcoMod_add_toIcoDiv_zsmul htp 0 y
      rw [← hn, ← hy0, zsmul_eq_mul] at this
      linarith [mul_comm (n:ℝ) fullTurn]
    have hmem : y0 ∈ Ico 0 fullTurn := by
      have := toIcoMod_mem_Ico htp 0 y
      rwa [zero_add] at this
    have : ∃ c : ℂ, ‖c‖ = 1 ∧ Tendsto F (𝓝[oStrip m] ((m : ℂ) + y0 * Complex.I)) (𝓝 c) := by
      rcases eq_or_lt_of_le hmem.1 with h | h
      · refine ⟨1, norm_one, ?_⟩
        rw [← h]; simpa using h1
      · obtain ⟨a, -, ha⟩ := hE y0 ⟨h, hmem.2⟩
        exact ⟨cis a, Complex.norm_exp_ofReal_mul_I a, ha⟩
    obtain ⟨c, hc, hlim⟩ := this
    refine ⟨c, hc, fun k => ?_⟩
    have := shift y0 (n + k) c hlim
    have e : y0 + fullTurn * ((n + k : ℤ) : ℝ) = y + fullTurn * k := by
      rw [hy]; push_cast; ring
    rwa [e] at this
  obtain ⟨c, hc, hlim⟩ := uni y
  have hc0 : c ≠ 0 := by
    intro h; rw [h, norm_zero] at hc; exact zero_ne_one hc
  have val : ∀ t : ℝ, Tendsto F (𝓝[oStrip m] ((m : ℂ) + t * Complex.I)) (𝓝 c) →
      cis (angle m F t) = c := by
    intro t ht
    obtain ⟨L, hL, hlt⟩ := lim_log hm hz.1.continuousOn hz.2.1 hc0 ht
    have : (𝓝[oStrip m] ((m : ℂ) + t * Complex.I)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.1 (edge_mem_closure hm t)
    have h2 : angle m F t = L.im := congrArg Complex.im hlt.limUnder_eq
    have h3 : L.re = 0 := by
      have h4 := congrArg norm hL
      rw [Complex.norm_exp, hc] at h4
      exact (Real.exp_eq_one_iff _).1 h4
    have h5 : (L.im : ℂ) * Complex.I = L := by
      apply Complex.ext <;> simp [h3]
    rw [h2, cis, h5, hL]
  have a0 := hlim 0
  have e0 : y + fullTurn * ((0 : ℤ) : ℝ) = y := by simp
  rw [e0] at a0
  rw [val _ (hlim k), val _ a0]

/-- `good_chain` in terms of the disk coordinate `F` along the strip. -/
theorem good_chain_core (hP : Planar) (m a b : ℝ) (hm : 0 < m) (hab : b - a ∈ Ioo 0 fullTurn)
    (F : ℂ → ℂ) (hd : DifferentiableOn ℂ F (oStrip m)) (h0 : ∀ w ∈ oStrip m, F w ≠ 0)
    (hper : ∀ (w : ℂ) (k : ℤ), F (w + k * (2 * π * Complex.I)) = F w)
    (h1 : Tendsto F (𝓝[oStrip m] (m : ℂ)) (𝓝 1))
    (hE : ∀ y ∈ Ioo 0 fullTurn, ∃ a ∈ Ioo 0 fullTurn,
      Tendsto F (𝓝[oStrip m] ((m : ℂ) + y * Complex.I)) (𝓝 (cis a)))
    (off : Bool → ℤ) (rec : Bool → Set ℝ) (hdis : Disjoint (cis '' rec false) (cis '' rec true))
    (E : Bool → Set Sph)
    (hEdef : ∀ s, E s = {z | z ∈ oneEdge m ∧ angle m F (value z).im - fullTurn * off s ∈ rec s})
    (hr : ∀ s, IsPreconnected (E s))
    (A A' : Curve × Curve) (hA : Good m a b E A) (hA' : Good m a b E A') :
    ∃ (N : ℕ) (r s : ℕ → Curve), r 0 = A.2 ∧ r N = A'.2 ∧
      ∀ k < N, Good m a b E (s k, r k) ∧ Good m a b E (s k, r (k+1)) ∧
        (s k).finish = A.1.finish ∧ (r k).finish = A.2.finish := by
  refine chain hP m a b hm hab E (fun s => ?_) hr (fun y z hy hz k hk => ?_) A A' hA hA'
  · rw [hEdef]; exact fun z hz => hz.1
  rw [hEdef] at hy hz
  have val : ∀ t : ℝ, (value (pt ((m:ℂ) + (t:ℂ) * Complex.I))).im = t := by
    intro t; simp [value, pt]
  have h2 := hy.2
  have h3 := hz.2
  rw [val] at h2 h3
  have cisk : ∀ (t : ℝ) (n : ℤ), cis (t - fullTurn * n) = cis t := by
    intro t n
    unfold cis fullTurn
    have e : ((t - 2 * π * (n:ℝ) : ℝ) : ℂ) * Complex.I
        = (t:ℂ) * Complex.I - (n:ℂ) * (2 * π * Complex.I) := by push_cast; ring
    rw [e, Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one]
  have h4 : cis (angle m F y - fullTurn * off false) = cis (angle m F z - fullTurn * off true) := by
    rw [cisk, cisk, hk]
    exact angle_periodic hm hd h0 hper h1 hE z k
  exact disjoint_left.1 hdis ⟨_, h2, rfl⟩ (h4 ▸ ⟨_, h3, rfl⟩)

/-- The disk coordinate of a point of the strip, read through the two conformal maps. -/
theorem coord_props {m : ℝ} (G φ : SphereMap) (W V : Region)
    (hG : Extended G (pt '' {z : ℂ | Real.exp (-m) < ‖z‖ ∧ ‖z‖ < 1}) W) (hφ : Extended φ disc V)
    (hWV : W ⊆ V) (h00 : φ (pt 0) = pt 0) (h0W : pt 0 ∉ W) (hpole : pole ∉ V)
    (F : ℂ → ℂ) (hF : ∀ w, F w = localCoord (InverseOn φ disc) (value (G (pt (Complex.exp (w - m)))))) :
    DifferentiableOn ℂ F (oStrip m) ∧ (∀ w ∈ oStrip m, F w ≠ 0) ∧
      ∀ (w : ℂ) (k : ℤ), F (w + k * (2 * π * Complex.I)) = F w := by
  set f := localCoord φ with hf
  have hD : ∀ z ∈ IGBlueprint.D, pt z ∈ disc := fun z hz => ⟨z, hz, rfl⟩
  have hfin : ∀ z ∈ IGBlueprint.D, φ (pt z) ≠ pole := fun z hz h => hpole (h ▸ hφ.1.2.2.1.mapsTo (hD z hz))
  have hpv : ∀ p : Sph, p ≠ pole → pt (value p) = p := by
    intro p hp
    induction p using OnePoint.rec with
    | infty => exact (hp rfl).elim
    | coe z => rfl
  have hfd : DifferentiableOn ℂ f IGBlueprint.D := fun z hz =>
    (hφ.1.2.2.2.2 z (hD z hz) (hfin z hz)).differentiableWithinAt
  have hfi : InjOn f IGBlueprint.D := by
    intro z hz z' hz' h
    have h2 : φ (pt z) = φ (pt z') := by
      rw [← hpv _ (hfin z hz), ← hpv _ (hfin z' hz')]; exact congrArg pt h
    exact OnePoint.coe_injective (hφ.1.2.2.1.injOn (hD z hz) (hD z' hz') h2)
  have himg : f '' IGBlueprint.D = pt ⁻¹' V := by
    ext v
    constructor
    · rintro ⟨z, hz, rfl⟩
      change pt (value (φ (pt z))) ∈ V
      rw [hpv _ (hfin z hz)]
      exact hφ.1.2.2.1.mapsTo (hD z hz)
    · intro hv
      obtain ⟨p, ⟨z, hz, rfl⟩, h⟩ := hφ.1.2.2.1.surjOn hv
      refine ⟨z, hz, ?_⟩
      change value (φ (pt z)) = v
      rw [h]; rfl
  have hopen : IsOpen (pt ⁻¹' V) := hφ.1.2.1.1.preimage OnePoint.continuous_coe
  have hDo : IsOpen IGBlueprint.D := Metric.isOpen_ball
  have hinv : DifferentiableOn ℂ (Function.invFunOn f IGBlueprint.D) (pt ⁻¹' V) :=
    himg ▸ IGBlueprint.Lib.N27_5.exit_differentiableOn_inv hDo hfd hfi
  set g : ℂ → ℂ := fun w => value (G (pt (Complex.exp (w - m)))) with hg
  have ring : ∀ w ∈ oStrip m, Complex.exp (w - m) ∈ {z : ℂ | Real.exp (-m) < ‖z‖ ∧ ‖z‖ < 1} := by
    intro w hw
    have e : ‖Complex.exp (w - m)‖ = Real.exp (w.re - m) := by
      rw [Complex.norm_exp, Complex.sub_re, Complex.ofReal_re]
    refine ⟨?_, ?_⟩
    · rw [e, Real.exp_lt_exp]; linarith [hw.1]
    · rw [e, Real.exp_lt_one_iff]; linarith [hw.2]
  have hW : ∀ w ∈ oStrip m, G (pt (Complex.exp (w - m))) ∈ W := fun w hw =>
    hG.1.2.2.1.mapsTo ⟨_, ring w hw, rfl⟩
  have hGfin : ∀ w ∈ oStrip m, G (pt (Complex.exp (w - m))) ≠ pole := fun w hw h =>
    hpole (h ▸ hWV (hW w hw))
  have hgV : ∀ w ∈ oStrip m, g w ∈ pt ⁻¹' V := by
    intro w hw
    change pt (value _) ∈ V
    rw [hpv _ (hGfin w hw)]
    exact hWV (hW w hw)
  have hgd : DifferentiableOn ℂ g (oStrip m) := by
    intro w hw
    have h2 : DifferentiableAt ℂ (localCoord G) (Complex.exp (w - m)) :=
      hG.1.2.2.2.2 _ ⟨_, ring w hw, rfl⟩ (hGfin w hw)
    have h3 : DifferentiableAt ℂ (fun w : ℂ => Complex.exp (w - m)) w :=
      (differentiableAt_id.sub_const _).cexp
    exact (h2.comp w h3).differentiableWithinAt
  have hval : ∀ w ∈ oStrip m, F w = Function.invFunOn f IGBlueprint.D (g w) ∧ Function.invFunOn f IGBlueprint.D (g w) ∈ IGBlueprint.D ∧
      f (Function.invFunOn f IGBlueprint.D (g w)) = g w := by
    intro w hw
    have h2 : g w ∈ f '' IGBlueprint.D := himg.symm ▸ hgV w hw
    have h3 : Function.invFunOn f IGBlueprint.D (g w) ∈ IGBlueprint.D := Function.invFunOn_mem h2
    have h4 : f (Function.invFunOn f IGBlueprint.D (g w)) = g w := Function.invFunOn_eq h2
    refine ⟨?_, h3, h4⟩
    have h5 : φ (pt (Function.invFunOn f IGBlueprint.D (g w))) = pt (g w) := by
      rw [← hpv _ (hfin _ h3)]; exact congrArg pt h4
    have h6 := IGBlueprint.Lib.N35_3.inverseOn_left hφ.1.2.2.1.injOn (hD _ h3)
    rw [h5] at h6
    rw [hF w]
    change value (InverseOn φ disc (pt (g w))) = _
    rw [h6]; rfl
  refine ⟨?_, fun w hw h => ?_, fun w k => ?_⟩
  · refine DifferentiableOn.congr ?_ fun w hw => (hval w hw).1
    exact hinv.comp hgd hgV
  · obtain ⟨e1, -, e3⟩ := hval w hw
    rw [e1] at h
    rw [h] at e3
    have h2 : f 0 = 0 := by
      change value (φ (pt 0)) = 0
      rw [h00]; rfl
    rw [h2] at e3
    refine h0W ?_
    have h3 : G (pt (Complex.exp (w - m))) = pt 0 := by
      rw [← hpv _ (hGfin w hw)]; exact congrArg pt e3.symm
    exact h3 ▸ hW w hw
  · have h2 : Complex.exp (w + k * (2 * π * Complex.I) - m) = Complex.exp (w - m) := by
      rw [add_sub_right_comm, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hF, hF, h2]

end IGBlueprint.Lib.N77_4Chain

end N77_4Edge

section N77_4Second

/-! Node 77.4, second half: `commonVariable` is constant and every `matchPair` of ribbons has positive mass. The
definitions of `ribbonFull`, `matchPair`, `matchSupport` and the annulus records are those of `S78AnnulusData` in the
wording of the joint round (observed fields, `fits`); the older records do not give the edge limits used here. -/

section Second
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N77_4Second
open scoped Topology
open IGBlueprint IGBlueprint.AnnularCut
attribute [-instance] IGBlueprint.curveTopology
attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric IGBlueprint.Lib.CurveBorel.sph_secondCountable

abbrev Cell := Ribbon × Ribbon

def cellSet (I : AnnularCut) (k : Cell) : Set DirectedPair :=
  {x | lands I k.1 false x.1 ∧ lands I k.2 true x.2}

/-- One ribbon changes, the other stays. -/
def Step (I : AnnularCut) (k k' : Cell) : Prop :=
  matchPair I k.1 k.2 ∧ matchPair I k'.1 k'.2 ∧ (k.1 = k'.1 ∨ k.2 = k'.2)

/-! ## Near pieces (proved): a path in the closed strip close to a model lies in the ribbon up to its flanks -/

theorem run_cont (c : Curve) : Continuous c.run := by
  have : c.run = Set.IccExtend zero_le_one c.rep := by
    funext t
    unfold Curve.run
    split_ifs with h h'
    · rw [Set.IccExtend_of_mem _ _ h]
    · rw [Set.IccExtend_of_le_left _ _ h'.le]; rfl
    · have : 1 ≤ t := by
        by_contra h1; exact h ⟨not_lt.1 h', (not_le.1 h1).le⟩
      rw [Set.IccExtend_of_right_le _ _ this]; rfl
  rw [this]
  exact c.rep.continuous.comp continuous_projIcc

theorem close_reps (X M : Curve) {δ : ℝ} (h : X.fd M < δ) :
    ∃ e : unitInterval ≃o unitInterval, ∀ u, sdist (X.rep u) (M.rep (e u)) < δ := by
  have h1 : matchCost X.rep M.rep < δ := by
    rwa [← IGBlueprint.Lib.CurveBorel.dist_ofRaw, IGBlueprint.Lib.CurveMeas.ofRaw_rep, IGBlueprint.Lib.CurveMeas.ofRaw_rep,
      IGBlueprint.Lib.CurveBorel.dist_eq_fd]
  obtain ⟨e, he⟩ := IGBlueprint.Lib.CurveBorel.exists_mc_lt h1
  exact ⟨e, fun u => (IGBlueprint.Lib.CurveBorel.le_mc _ _ e u).trans_lt he⟩

/-- At an end point on a strip edge: nearby points of the closed strip lie in the inner disk or on a flank. -/
theorem end_near (B : Ribbon) (m : ℝ) (hopen : IsOpen B.inner) (hio : B.inner ⊆ B.outer)
    (hfl : closure B.inner \ B.endFlanks ⊆ B.outer) (hos : B.outer ⊆ pt '' {z : ℂ | z.re ∈ Ioo 0 m})
    (p : ℂ) {ε0 : ℝ} (hε0 : 0 < ε0) (F : Filter ℝ) [F.NeBot]
    (hsec : ∀ᶠ t in F, connectedComponentIn
      (sBall (pt p) ε0 \ (pt '' {z : ℂ | z.re = 0} ∪ pt '' {z : ℂ | z.re = m})) (B.model.run t) ⊆ B.inner)
    (hlim : Filter.Tendsto B.model.run F (𝓝 (pt p))) (hmod : ∀ᶠ t in F, B.model.run t ∈ B.inner) :
    ∃ η > 0, ∀ y ∈ closure (pt '' {z : ℂ | z.re ∈ Ioo 0 m}), sdist (pt p) y < η →
      y ∈ B.inner ∪ B.endFlanks := by
  set S : Set ℂ := {z : ℂ | z.re ∈ Ioo 0 m} with hS
  have hpi : Function.Injective pt := OnePoint.coe_injective
  have hcpt : Continuous pt := OnePoint.continuous_coe
  have h1 : ∀ᶠ z in 𝓝 p, sdist (pt p) (pt z) < ε0 := by
    have : Filter.Tendsto (fun z => Real.pi/2 * dist (pt p) (pt z)) (𝓝 p)
        (𝓝 (Real.pi/2 * dist (pt p) (pt p))) :=
      (tendsto_const_nhds.dist (hcpt.tendsto p)).const_mul _
    rw [dist_self, mul_zero] at this
    filter_upwards [this.eventually (gt_mem_nhds hε0)] with z hz
    exact (IGBlueprint.Lib.CurveBorel.sdist_le_dist _ _).trans_lt hz
  obtain ⟨ρ, hρ, hρs⟩ := Metric.eventually_nhds_iff_ball.1 h1
  have hVc : IsPreconnected (pt '' (Metric.ball p ρ ∩ S)) := by
    refine (Convex.isPreconnected ?_).image _ hcpt.continuousOn
    exact (convex_ball p ρ).inter ((convex_Ioo (0 : ℝ) m).linear_preimage Complex.reLm)
  have hU : IsOpen (pt '' Metric.ball p ρ) := OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball
  obtain ⟨η, hη, hηs⟩ := Metric.isOpen_iff.1 hU (pt p) (mem_image_of_mem _ (Metric.mem_ball_self hρ))
  have hVR : pt '' (Metric.ball p ρ ∩ S) ⊆
      sBall (pt p) ε0 \ (pt '' {z : ℂ | z.re = 0} ∪ pt '' {z : ℂ | z.re = m}) := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨hρs z hz.1, ?_⟩
    rintro (⟨w, hw, e⟩ | ⟨w, hw, e⟩) <;> obtain rfl := hpi e
    · exact hz.2.1.ne' hw
    · exact hz.2.2.ne hw
  obtain ⟨t, ht1, ht2, ht3⟩ := (hsec.and (hmod.and (hlim.eventually
    (hU.mem_nhds (mem_image_of_mem _ (Metric.mem_ball_self hρ)))))).exists
  have htV : B.model.run t ∈ pt '' (Metric.ball p ρ ∩ S) := by
    obtain ⟨z, hz, e⟩ := ht3
    obtain ⟨w, hw, e'⟩ := hos (hio ht2)
    obtain rfl := hpi (e'.trans e.symm)
    exact ⟨w, ⟨hz, hw⟩, e'⟩
  have hVin : pt '' (Metric.ball p ρ ∩ S) ⊆ B.inner :=
    (hVc.subset_connectedComponentIn htV hVR).trans ht1
  refine ⟨η, hη, fun y hy hd => ?_⟩
  have hyU : y ∈ pt '' Metric.ball p ρ := by
    refine hηs ?_
    rw [Metric.mem_ball, dist_comm]
    exact (IGBlueprint.Lib.CurveBorel.dist_le_sdist _ _).trans_lt hd
  by_cases hyS : y ∈ pt '' S
  · obtain ⟨z, hz, e⟩ := hyU
    obtain ⟨w, hw, e'⟩ := hyS
    obtain rfl := hpi (e'.trans e.symm)
    exact .inl (hVin ⟨w, ⟨hz, hw⟩, e'⟩)
  · have hcl : y ∈ closure B.inner := by
      refine closure_mono (?_ : pt '' Metric.ball p ρ ∩ pt '' S ⊆ B.inner) (hU.inter_closure ⟨hyU, hy⟩)
      rw [← image_inter hpi]
      exact hVin
    refine .inr ?_
    by_contra hf
    exact hyS (hos (hfl ⟨hcl, hf⟩))

theorem near_path (B : Ribbon) (m : ℝ) (hv : B.valid)
    (hf : sectorFull B (pt '' {z : ℂ | z.re = 0} ∪ pt '' {z : ℂ | z.re = m}))
    (hos : B.outer ⊆ pt '' {z : ℂ | z.re ∈ Ioo 0 m}) (a b : ℂ) (ha : B.entry = pt a) (hb : B.exit = pt b) :
    ∃ ε > 0, ∀ Y : Curve, Y.trace ⊆ closure (pt '' {z : ℂ | z.re ∈ Ioo 0 m}) → B.model.fd Y < ε →
      Y.openTrace ⊆ B.inner ∪ B.endFlanks := by
  obtain ⟨hopen, _, ε0, hε0, hs0, hs1⟩ := hf
  obtain ⟨_, hio, hfl, _, _, hst, hfi, hot⟩ := hv
  have hin : ∀ t ∈ Ioo (0 : ℝ) 1, B.model.run t ∈ B.inner := fun t ht => hot ⟨t, ht, rfl⟩
  have h0 : Filter.Tendsto B.model.run (𝓝[>] 0) (𝓝 (pt a)) := by
    rw [← ha, ← hst]; exact ((run_cont B.model).tendsto 0).mono_left nhdsWithin_le_nhds
  have h1 : Filter.Tendsto B.model.run (𝓝[<] 1) (𝓝 (pt b)) := by
    rw [← hb, ← hfi]; exact ((run_cont B.model).tendsto 1).mono_left nhdsWithin_le_nhds
  have m0 : ∀ᶠ t in 𝓝[>] (0 : ℝ), B.model.run t ∈ B.inner := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht using hin t ht
  have m1 : ∀ᶠ t in 𝓝[<] (1 : ℝ), B.model.run t ∈ B.inner := by
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with t ht using hin t ht
  rw [ha] at hs0; rw [hb] at hs1
  obtain ⟨ηa, hηa, Ha⟩ := end_near B m hopen hio hfl hos a hε0 (𝓝[>] 0) hs0 h0 m0
  obtain ⟨ηb, hηb, Hb⟩ := end_near B m hopen hio hfl hos b hε0 (𝓝[<] 1) hs1 h1 m1
  have hπ := Real.pi_pos
  set ca := ηa/Real.pi with hca
  set cb := ηb/Real.pi with hcb
  have hca0 : 0 < ca := div_pos hηa hπ
  have hcb0 : 0 < cb := div_pos hηb hπ
  set T : Set ℝ := Icc 0 1 ∩ {t | ca ≤ dist (pt a) (B.model.run t) ∧ cb ≤ dist (pt b) (B.model.run t)} with hT
  have hTc : IsCompact T := isCompact_Icc.inter_right
    ((isClosed_le continuous_const (continuous_const.dist (run_cont _))).inter
      (isClosed_le continuous_const (continuous_const.dist (run_cont _))))
  have hK : IsCompact (B.model.run '' T) := hTc.image (run_cont _)
  have hKin : B.model.run '' T ⊆ B.inner := by
    rintro _ ⟨t, ⟨ht, hta, htb⟩, rfl⟩
    refine hin t ⟨ht.1.lt_of_ne ?_, ht.2.lt_of_ne ?_⟩
    · rintro rfl
      have : B.model.run 0 = pt a := hst.trans ha
      rw [this, dist_self] at hta
      exact absurd hta (not_le.2 hca0)
    · rintro rfl
      have : B.model.run 1 = pt b := hfi.trans hb
      rw [this, dist_self] at htb
      exact absurd htb (not_le.2 hcb0)
  obtain ⟨r, hr, hrK⟩ := hK.exists_thickening_subset_open hopen hKin
  refine ⟨min r (min ca cb), lt_min hr (lt_min hca0 hcb0), fun Y htr hd => ?_⟩
  have hd' : Y.fd B.model < min r (min ca cb) := by
    rw [← IGBlueprint.Lib.CurveBorel.dist_eq_fd, dist_comm, IGBlueprint.Lib.CurveBorel.dist_eq_fd]
    exact hd
  obtain ⟨e, he⟩ := close_reps Y B.model hd'
  rintro y ⟨u, hu, rfl⟩
  have huI : u ∈ unitInterval := Ioo_subset_Icc_self hu
  have hyc := htr ⟨u, huI, rfl⟩
  by_cases ha' : sdist (pt a) (Y.run u) < ηa
  · exact Ha _ hyc ha'
  by_cases hb' : sdist (pt b) (Y.run u) < ηb
  · exact Hb _ hyc hb'
  refine .inl (hrK ?_)
  set t := e ⟨u, huI⟩
  have hyt : dist (Y.run u) (B.model.run t) < min r (min ca cb) := by
    have h2 : Y.run u = Y.rep ⟨u, huI⟩ := by unfold Curve.run; rw [dif_pos huI]
    have h3 : B.model.run t = B.model.rep t := by unfold Curve.run; rw [dif_pos t.2]
    rw [h2, h3]
    exact (IGBlueprint.Lib.CurveBorel.dist_le_sdist _ _).trans_lt (he _)
  have far : ∀ (p : Sph) (η : ℝ), ¬ sdist p (Y.run u) < η → 2*(η/Real.pi) ≤ dist p (Y.run u) := by
    intro p η h
    have h2 := (not_lt.1 h).trans (IGBlueprint.Lib.CurveBorel.sdist_le_dist p (Y.run u))
    rw [show 2*(η/Real.pi) = (2*η)/Real.pi by ring, div_le_iff₀ hπ]
    nlinarith
  refine Metric.mem_thickening_iff.2 ⟨B.model.run t, ⟨t, ⟨t.2, ?_, ?_⟩, rfl⟩,
    hyt.trans_le (min_le_left _ _)⟩
  · have h2 := far (pt a) ηa ha'
    have h3 := dist_triangle (pt a) (B.model.run t) (Y.run u)
    rw [dist_comm (B.model.run t)] at h3
    have h4 := hyt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    rw [← hca] at h2
    linarith
  · have h2 := far (pt b) ηb hb'
    have h3 := dist_triangle (pt b) (B.model.run t) (Y.run u)
    rw [dist_comm (B.model.run t)] at h3
    have h4 := hyt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    rw [← hcb] at h2
    linarith

theorem near_land (I : AnnularCut) (B : Ribbon) (s : Bool) (hv : B.valid)
    (hf : ribbonFull B (I.base ∪ I.oneEdge)) (hos : B.outer ⊆ I.strip)
    (hstart : B.model.start = I.start s) (hfin : B.model.finish ∈ I.oneEdge) :
    ∃ ε > 0, ∀ X : Curve, B.model.fd X < ε → X.start = I.start s → X.trace ⊆ closure I.strip →
      X.finish ∈ I.receive s → X.firstTime I.oneEdge = 1 → lands I B s X := by
  have he : B.entry = I.start s := by
    obtain ⟨_, _, _, _, _, hst, _, _⟩ := hv
    exact hst.symm.trans hstart
  have hx : B.exit ∈ I.oneEdge := by
    obtain ⟨_, _, _, _, _, _, hfi, _⟩ := hv
    exact hfi ▸ hfin
  obtain ⟨b, _, hb⟩ := hx
  obtain ⟨ε, hε, H⟩ := near_path B I.modulus hv hf.2.1 hos _ b he hb.symm
  exact ⟨ε, hε, fun X hd hs ht hr h1 =>
    ⟨hs.trans he.symm, H X ht hd, hr, fun _ h => h.1, h1⟩⟩

/-! ## Open pieces -/

section Deform
open IGBlueprint.Lib.N77_4 (Ribbons Good Serves turn)

noncomputable def cellOf (k : Ribbons) : Cell :=
  (⟨k.V, k.U, k.A, k.a.start, k.a.finish, k.E, k.a⟩,
    ⟨k.W, k.Z, k.B, k.a'.start, k.a'.finish, k.E', k.a'⟩)

theorem atInfinity_deck (j : ℤ) : atInfinity (deck j) = OnePoint.map (fun w : ℂ => w + turn j) :=
  congrArg OnePoint.map (funext fun w => IGBlueprint.Lib.N77_4.deck_eq j w)

/-- The statement of `deformation`, word for word. -/
theorem deformation_proved (I : AnnularCut) (hI : I.marked) (hs : I.separated)
    (hr : ∀ s, IsPreconnected (I.receive s)) : ∃ level : Curve → Curve → ℕ,
    (∀ X Y, I.crossing (X,Y) → 0 < level X Y →
      ∃ X', I.crossing (X',Y) ∧ ∃ δ > 0, ∀ X'', X'.fd X'' < δ → I.crossing (X'',Y) →
        ∃ Y', I.crossing (X'',Y') ∧ ∃ η > 0, ∀ Y'', Y'.fd Y'' < η → I.crossing (X'',Y'') →
          level X'' Y'' < level X Y) ∧
    ∃ C : Set Cell, C.Countable ∧ (∀ k ∈ C, matchPair I k.1 k.2) ∧
      ∀ X Y, I.crossing (X,Y) → level X Y = 0 →
        ∃ k ∈ C, lands I k.1 false X ∧ I.crossing (X, k.2.model) := by
  set F : IGBlueprint.Lib.N77_4.Frame := ⟨I.modulus, I.driver, I.force⟩ with hF
  have hm : 0 < F.modulus := hI.2.2.2.1
  have hsF : F.force - F.driver ∈ Ioo 0 fullTurn := hs
  refine ⟨IGBlueprint.Lib.N77_4.level,
    IGBlueprint.Lib.N77_4.deform_xing F hm hs I.receive, ?_⟩
  obtain ⟨C, cC, good, serve⟩ := IGBlueprint.Lib.N77_4.cover F hm hsF I.receive
  refine ⟨cellOf '' C, cC.image _, ?_, fun X Y h hl => ?_⟩
  · rintro _ ⟨k, hk, rfl⟩
    have G := good k hk
    obtain ⟨sa, sa', -, -, -, -⟩ := IGBlueprint.Lib.N77_4.walls_of_xing hm hsF G.xing
    have valid : ∀ {a : Curve} {A : SphereMap} {V U E : Set Sph},
        IGBlueprint.Lib.N77_4Band.Tube I.modulus a A V U E → a.Simple →
        (⟨V, U, A, a.start, a.finish, E, a⟩ : Ribbon).valid ∧
          ribbonFull ⟨V, U, A, a.start, a.finish, E, a⟩ (I.base ∪ I.oneEdge) := by
      intro a A V U E T s
      refine ⟨⟨⟨T.ext, T.zero, T.inf⟩, T.sub, T.cl, T.front, s, rfl, rfl, T.model⟩,
        ⟨T.isOpen, T.ends, T.chord⟩, ⟨T.isOpen, T.onWalls, T.sector⟩, T.flank⟩
    obtain ⟨v1, f1⟩ := valid G.first sa
    obtain ⟨v2, f2⟩ := valid G.second sa'
    refine ⟨v1, v2, f1, f2, G.strip, fun j => ?_, fun j hj => ?_, G.xing⟩
    · rw [atInfinity_deck]
      exact G.apart j
    · rw [atInfinity_deck]
      exact G.self j hj
  · obtain ⟨k, hk, hstart, htrace, hx⟩ := serve X Y h hl
    refine ⟨cellOf k, ⟨k, hk, rfl⟩, ⟨hstart, htrace, hx.2.1, ?_, ?_⟩, hx⟩
    · rintro z hz
      exact hz.1
    · obtain ⟨-, -, pX, -, W, -⟩ := IGBlueprint.Lib.N77_4.walls_of_xing hm hsF hx
      refine le_antisymm (csInf_le ?_ (mem_insert _ _))
        (le_csInf (insert_nonempty _ _) ?_)
      · refine ⟨0, ?_⟩
        rintro t (rfl | ⟨ht, -⟩)
        exacts [zero_le_one, ht.1]
      · rintro t (rfl | ⟨ht, hin⟩)
        · exact le_rfl
        by_contra hlt
        push Not at hlt
        obtain ⟨z, hz, e⟩ := hin
        rw [IGBlueprint.Lib.N77_4.run_eq_pt pX ht] at e
        have lt := W.ult t ⟨ht.1, hlt⟩
        rw [← OnePoint.coe_injective e] at lt
        exact absurd (show z.re = I.modulus from hz) lt.ne

end Deform

/-- IG.tex 34986-35135, the deterministic content of the multiplicity argument. `level` is the largest
multiplicity of a bad point. First clause: push the first path with the second held, then the second with the
first held, and the level drops, stably. Second clause: at level zero the pair fits into countably many
disjoint ribbons. -/
theorem deformation (I : AnnularCut) (hI : I.marked) (hs : I.separated)
    (hr : ∀ s, IsPreconnected (I.receive s)) : ∃ level : Curve → Curve → ℕ,
    (∀ X Y, I.crossing (X,Y) → 0 < level X Y →
      ∃ X', I.crossing (X',Y) ∧ ∃ δ > 0, ∀ X'', X'.fd X'' < δ → I.crossing (X'',Y) →
        ∃ Y', I.crossing (X'',Y') ∧ ∃ η > 0, ∀ Y'', Y'.fd Y'' < η → I.crossing (X'',Y'') →
          level X'' Y'' < level X Y) ∧
    ∃ C : Set Cell, C.Countable ∧ (∀ k ∈ C, matchPair I k.1 k.2) ∧
      ∀ X Y, I.crossing (X,Y) → level X Y = 0 →
        ∃ k ∈ C, lands I k.1 false X ∧ I.crossing (X, k.2.model) :=
  deformation_proved I hI hs hr

/-- A crossing path close to the model of the first ribbon lands in it. -/
theorem near_first (I : AnnularCut) (B C : Ribbon) (h : matchPair I B C) :
    ∃ ε > 0, ∀ X Y : Curve, I.crossing (X,Y) → B.model.fd X < ε → lands I B false X := by
  obtain ⟨hvB, _, hfB, _, hou, _, _, hcr⟩ := h
  have h1 := hcr.1.1 false
  simp only [Bool.false_eq_true, if_false] at h1
  obtain ⟨ε, hε, H⟩ := near_land I B false hvB hfB (subset_union_left.trans hou) h1.2.1 h1.2.2.1
  refine ⟨ε, hε, fun X Y hXY hd => ?_⟩
  have h2 := hXY.1.1 false
  simp only [Bool.false_eq_true, if_false] at h2
  exact H X hd h2.2.1 h2.2.2.2.1 hXY.2.1 h2.2.2.2.2.1

theorem near_second (I : AnnularCut) (B C : Ribbon) (h : matchPair I B C) :
    ∃ ε > 0, ∀ X Y : Curve, I.crossing (X,Y) → C.model.fd Y < ε → lands I C true Y := by
  obtain ⟨_, hvC, _, hfC, hou, _, _, hcr⟩ := h
  have h1 := hcr.1.1 true
  simp only [if_true] at h1
  obtain ⟨ε, hε, H⟩ := near_land I C true hvC hfC (subset_union_right.trans hou) h1.2.1 h1.2.2.1
  refine ⟨ε, hε, fun X Y hXY hd => ?_⟩
  have h2 := hXY.1.1 true
  simp only [if_true] at h2
  exact H Y hd h2.2.1 h2.2.2.2.1 hXY.2.2 h2.2.2.2.2.1

/-! ## Proved: a path landing in a ribbon crosses the other model (IG.tex 35091-35140) -/

open IGBlueprint.Lib.N29_1

theorem at_re {f : ℝ → ℂ} (hf : ProperLine f) (x : ℝ) : ∃ t, (f t).re = x := by
  obtain ⟨t₁, h₁⟩ := (hf.lo.eventually (eventually_lt_atBot x)).exists
  obtain ⟨t₂, h₂⟩ := (hf.hi.eventually (eventually_gt_atTop x)).exists
  obtain ⟨t, ht⟩ := intermediate_value_univ t₁ t₂ (Complex.continuous_re.comp hf.cont)
    ⟨le_of_lt h₁, le_of_lt h₂⟩
  exact ⟨t, ht⟩

theorem lines_lower {f g : ℝ → ℂ} (hf : ProperLine f) (hg : ProperLine g) (hd : ∀ t u, f t ≠ g u) (M a b : ℝ)
    (hfr : ∀ t, M < (f t).re → (f t).im = a) (hgr : ∀ t, M < (g t).re → (g t).im = b) (hab : a < b) :
    downSet f ⊆ downSet g ∧ upSet g ⊆ upSet f ∧ range f ⊆ downSet g ∧ range g ⊆ upSet f := by
  obtain ⟨t0, ht0⟩ := at_re hf (M+1)
  obtain ⟨u0, hu0⟩ := at_re hg (M+1)
  have ha : (f t0).im = a := hfr t0 (by rw [ht0]; linarith)
  have hb : (g u0).im = b := hgr u0 (by rw [hu0]; linarith)
  have hq : g u0 ∈ upSet f := by
    refine hf.mem_upSet_of_ray fun t ht ⟨v, hv⟩ => ?_
    have hre : (f v).re = M+1 := by rw [hv]; simp [hu0]
    have him := hfr v (by rw [hre]; linarith)
    rw [hv] at him
    simp [hb] at him
    linarith
  have hp : f t0 ∈ downSet g := by
    refine hg.mem_downSet_of_ray fun t ht ⟨v, hv⟩ => ?_
    have hre : (g v).re = M+1 := by rw [hv]; simp [ht0]
    have him := hgr v (by rw [hre]; linarith)
    rw [hv] at him
    simp [ha] at him
    linarith
  obtain ⟨hUf, hDf, hdf, hcf, -, hPDf, ⟨Y1, hY1⟩, ⟨Z1, hZ1⟩⟩ := hf.sides
  obtain ⟨hUg, hDg, hdg, hcg, hPUg, -, ⟨Y2, hY2⟩, ⟨Z2, hZ2⟩⟩ := hg.sides
  have hfg : range f ⊆ (range g)ᶜ := by rintro z ⟨t, rfl⟩ ⟨u, hu⟩; exact hd t u hu.symm
  have hgf : range g ⊆ (range f)ᶜ := by rintro z ⟨u, rfl⟩ ⟨t, ht⟩; exact hd t u ht
  have h1 : range g ⊆ upSet f :=
    (isPreconnected_range hg.cont).subset_left_of_subset_union hUf hDf hdf (hcf ▸ hgf) ⟨g u0, ⟨u0, rfl⟩, hq⟩
  have h2 : range f ⊆ downSet g :=
    (isPreconnected_range hf.cont).subset_right_of_subset_union hUg hDg hdg (hcg ▸ hfg) ⟨f t0, ⟨t0, rfl⟩, hp⟩
  refine ⟨?_, ?_, h2, h1⟩
  · refine hPDf.subset_right_of_subset_union hUg hDg hdg ?_ ?_
    · rw [hcg]
      rintro z hz ⟨u, rfl⟩
      exact Set.disjoint_left.1 hdf (h1 ⟨u, rfl⟩) hz
    · exact ⟨((min Z1 Z2 : ℝ) : ℂ) * Complex.I, hZ1 _ (min_le_left _ _), hZ2 _ (min_le_right _ _)⟩
  · refine hPUg.subset_left_of_subset_union hUf hDf hdf ?_ ?_
    · rw [hcf]
      rintro z hz ⟨t, rfl⟩
      exact Set.disjoint_left.1 hdg hz (h2 ⟨t, rfl⟩)
    · exact ⟨((max Y1 Y2 : ℝ) : ℂ) * Complex.I, hY2 _ (le_max_right _ _), hY1 _ (le_max_left _ _)⟩

theorem heights_ne {f g : ℝ → ℂ} (hf : ProperLine f) (hg : ProperLine g) (hd : ∀ t u, f t ≠ g u) (M a b : ℝ)
    (hfr : ∀ t, M < (f t).re → (f t).im = a) (hgr : ∀ t, M < (g t).re → (g t).im = b) : a ≠ b := by
  intro h
  obtain ⟨t0, ht0⟩ := at_re hf (M+1)
  obtain ⟨u0, hu0⟩ := at_re hg (M+1)
  have ha : (f t0).im = a := hfr t0 (by rw [ht0]; linarith)
  have hb : (g u0).im = b := hgr u0 (by rw [hu0]; linarith)
  exact hd t0 u0 (Complex.ext (by rw [ht0, hu0]) (by rw [ha, hb, h]))

theorem lt_of_below {f g : ℝ → ℂ} (hf : ProperLine f) (hg : ProperLine g) (hd : ∀ t u, f t ≠ g u) (M a b : ℝ)
    (hfr : ∀ t, M < (f t).re → (f t).im = a) (hgr : ∀ t, M < (g t).re → (g t).im = b)
    (hs : range f ⊆ downSet g) : a < b := by
  rcases lt_trichotomy a b with h | h | h
  · exact h
  · exact (heights_ne hf hg hd M a b hfr hgr h).elim
  · have H := lines_lower hg hf (fun u t => (hd t u).symm) M b a hgr hfr h
    obtain ⟨t0, -⟩ := at_re hf 0
    exact (Set.disjoint_left.1 hg.sides.2.2.1 (H.2.2.2 ⟨t0, rfl⟩) (hs ⟨t0, rfl⟩)).elim

theorem lt_of_above {f g : ℝ → ℂ} (hf : ProperLine f) (hg : ProperLine g) (hd : ∀ t u, f t ≠ g u) (M a b : ℝ)
    (hfr : ∀ t, M < (f t).re → (f t).im = a) (hgr : ∀ t, M < (g t).re → (g t).im = b)
    (hs : range g ⊆ upSet f) : a < b := by
  rcases lt_trichotomy a b with h | h | h
  · exact h
  · exact (heights_ne hf hg hd M a b hfr hgr h).elim
  · have H := lines_lower hg hf (fun u t => (hd t u).symm) M b a hgr hfr h
    obtain ⟨u0, -⟩ := at_re hg 0
    exact (Set.disjoint_left.1 hf.sides.2.2.1 (hs ⟨u0, rfl⟩) (H.2.2.1 ⟨u0, rfl⟩)).elim

theorem below_of_closure {g : ℝ → ℂ} (hg : ProperLine g) {K : Set ℂ} (h : K ⊆ closure (downSet g))
    (hd : Disjoint K (range g)) : K ⊆ downSet g := by
  intro z hz
  have h1 : z ∈ upSet g ∪ downSet g := by
    rw [hg.sides.2.2.2.1]; exact Set.disjoint_left.1 hd hz
  refine h1.resolve_left fun hu => ?_
  obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1 (h hz) _ hg.sides.1 hu
  exact Set.disjoint_left.1 hg.sides.2.2.1 hy hy'

theorem above_of_closure {g : ℝ → ℂ} (hg : ProperLine g) {K : Set ℂ} (h : K ⊆ closure (upSet g))
    (hd : Disjoint K (range g)) : K ⊆ upSet g := by
  intro z hz
  have h1 : z ∈ upSet g ∪ downSet g := by
    rw [hg.sides.2.2.2.1]; exact Set.disjoint_left.1 hd hz
  refine h1.resolve_right fun hu => ?_
  obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1 (h hz) _ hg.sides.2.1 hu
  exact Set.disjoint_left.1 hg.sides.2.2.1 hy' hy

theorem deck_re (k : ℤ) (w : ℂ) : (deck k w).re = w.re := by simp [deck]
theorem deck_im (k : ℤ) (w : ℂ) : (deck k w).im = w.im + fullTurn * k := by simp [deck]
theorem deck_zero (w : ℂ) : deck 0 w = w := by simp [deck]
theorem deck_add (j k : ℤ) (w : ℂ) : deck j (deck k w) = deck (j+k) w := by
  simp [deck]; ring

theorem proper_deck {f : ℝ → ℂ} (hf : ProperLine f) (k : ℤ) : ProperLine (deck k ∘ f) := by
  have h : Complex.re ∘ (deck k ∘ f) = Complex.re ∘ f := by
    funext t; simp [Function.comp, deck_re]
  refine ⟨?_, ?_, by rw [h]; exact hf.lo, by rw [h]; exact hf.hi⟩
  · show Continuous fun t => f t + fullTurn * k * Complex.I
    exact hf.cont.add continuous_const
  · exact fun x y hxy => hf.inj (add_right_cancel hxy)

theorem not_shared (a b : Passage) (ha : Continuous a.pos) (hb : Continuous b.pos) (hd : ∀ t u, a.pos t ≠ b.pos u) :
    ¬a.sharedAny b := by
  rintro ⟨s, _, u, _, t, _, v, _, _, _, he⟩
  have key : ∀ c : Passage, Continuous c.pos → ∀ x y, (c.piece x y).start = pt (c.pos x) := by
    intro c hc x y
    unfold Passage.piece
    rw [IGBlueprint.Lib.N4_3Rep.start_ofFun]
    · simp
    · exact (OnePoint.continuous_coe.comp
        (hc.comp (continuous_const.add (continuous_const.mul continuous_id)))).continuousOn
  have h := congrArg Curve.start he
  rw [key a ha, key b hb] at h
  exact hd s t (OnePoint.coe_injective h)

/-- The properties of a path of a crossing pair which lands in the ribbon `B`. -/
def Strand (I : AnnularCut) (B : Ribbon) (s : Bool) (A : Curve) : Prop :=
  A.Simple ∧ A.start = I.start s ∧ A.finish ∈ I.oneEdge ∧ A.firstTime I.oneEdge = 1 ∧
    (∀ j : ℤ, ∀ e : Bool, pt (deck j (value (I.start e))) ∉ A.openTrace) ∧
    A.openTrace ⊆ B.inner ∪ B.endFlanks

/-- What the proof uses of one ribbon of a matched pair. -/
def Fit (I : AnnularCut) (B : Ribbon) : Prop :=
  B.valid ∧ ribbonFull B (I.base ∪ I.oneEdge) ∧ B.outer ⊆ I.strip

def height (I : AnnularCut) (s : Bool) : ℝ := if s then I.force else I.driver

def lineOf (I : AnnularCut) (A : Curve) : ℝ → ℂ := (I.extendedLine A).pos

theorem strand_point {I : AnnularCut} {B : Ribbon} {s : Bool} {A : Curve} (hB : Fit I B) (h : Strand I B s A)
    (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
    ∃ z, A.run t = pt z ∧ 0 ≤ z.re ∧ z.re < I.modulus ∧ (0 < z.re → pt z ∈ B.inner) := by
  have hmem : A.run t ∈ A.openTrace := ⟨t, ht, rfl⟩
  have hne : A.run t ∉ I.oneEdge := by
    intro hc
    have h1 : A.firstTime I.oneEdge ≤ t := by
      refine csInf_le ⟨0, ?_⟩ (Or.inr ⟨⟨ht.1.le, ht.2.le⟩, hc⟩)
      rintro x (rfl | hx)
      · exact zero_le_one
      · exact hx.1.1
    rw [h.2.2.2.1] at h1
    exact absurd h1 (not_le.2 ht.2)
  rcases h.2.2.2.2.2 hmem with hi | hf
  · obtain ⟨z, hz, he⟩ := hB.2.2 (hB.1.2.1 hi)
    refine ⟨z, he.symm, hz.1.le, hz.2, fun _ => ?_⟩
    rw [show pt z = A.run t from he]; exact hi
  · rcases hB.2.1.2.1.2.1 hf with ⟨z, hz, he⟩ | ho
    · have hz0 : z.re = 0 := hz
      refine ⟨z, he.symm, by rw [hz0], ?_, fun hc => absurd hz0 (ne_of_gt hc)⟩
      have hm : I.base ∪ I.oneEdge = I.base ∪ I.oneEdge := rfl
      rcases lt_or_ge 0 I.modulus with hm' | hm'
      · rw [hz0]; exact hm'
      · exfalso
        exact hne (he ▸ ⟨z, by
          show z.re = I.modulus
          have h0 : (0:ℝ) ≤ I.modulus := by
            obtain ⟨w, hw, -⟩ := h.2.2.1
            have : ∀ x ∈ I.strip, 0 < I.modulus := by
              rintro x ⟨y, hy, -⟩; exact lt_trans hy.1 hy.2
            by_contra hcon
            have hemp : I.strip = ∅ := eq_empty_iff_forall_notMem.2 fun x hx => hcon (this x hx).le
            have : B.outer.Nonempty := hB.1.1.1.1.2.1.2.nonempty
            obtain ⟨x, hx⟩ := this
            exact (hemp ▸ hB.2.2 hx : x ∈ (∅ : Set Sph))
          rw [hz0]; exact le_antisymm h0 hm', rfl⟩)
    · exact absurd ho hne

theorem modulus_pos {I : AnnularCut} {B : Ribbon} (hB : Fit I B) : 0 < I.modulus := by
  have h2 : IsRegion B.outer := hB.1.1.1.1.2.1
  obtain ⟨x, hx⟩ := h2.2.nonempty
  obtain ⟨y, hy, -⟩ := hB.2.2 hx
  exact lt_trans hy.1 hy.2

theorem strand_line {I : AnnularCut} {B : Ribbon} {s : Bool} {A : Curve} (hB : Fit I B) (h : Strand I B s A) :
    ∃ w : ℂ, w.re = I.modulus ∧ A.run 1 = pt w ∧ A.run 0 = pt ((height I s : ℂ) * Complex.I) ∧
      ProperLine (lineOf I A) ∧
      (∀ t < 0, lineOf I A t = (height I s : ℂ) * Complex.I + t) ∧
      (∀ t ∈ Icc (0:ℝ) 1, A.run t = pt (lineOf I A t)) ∧
      (∀ t, 1 < t → lineOf I A t = w + ((t-1 : ℝ) : ℂ)) := by
  have hm := modulus_pos hB
  obtain ⟨w, hw, hwe⟩ := h.2.2.1
  have hwm : w.re = I.modulus := hw
  have h1 : A.run 1 = pt w := hwe.symm
  have h0 : A.run 0 = pt ((height I s : ℂ) * Complex.I) := h.2.1
  set w0 : ℂ := (height I s : ℂ) * Complex.I with hw0
  have hw0r : w0.re = 0 := by simp [hw0]
  have hfin : ∀ t, ∃ z, A.run t = pt z := by
    intro t
    by_cases ht : t ∈ Ioo (0:ℝ) 1
    · obtain ⟨z, hz, -⟩ := strand_point hB h t ht
      exact ⟨z, hz⟩
    · by_cases ht0 : t ≤ 0
      · refine ⟨w0, ?_⟩
        rw [← h0]
        unfold Curve.run
        rcases eq_or_lt_of_le ht0 with rfl | hlt
        · rfl
        · rw [dif_neg (fun hc : t ∈ unitInterval => absurd hc.1 (not_le.2 hlt)), if_pos hlt,
            dif_pos (show (0:ℝ) ∈ unitInterval from ⟨le_refl _, zero_le_one⟩)]
          rfl
      · have ht1 : 1 ≤ t := by
          by_contra hc
          exact ht ⟨not_le.1 ht0, not_le.1 hc⟩
        refine ⟨w, ?_⟩
        rw [← h1]
        unfold Curve.run
        rcases eq_or_lt_of_le ht1 with rfl | hlt
        · rfl
        · rw [dif_neg (fun hc : t ∈ unitInterval => absurd hc.2 (not_le.2 hlt)),
            if_neg (not_lt.2 (le_of_lt (lt_trans one_pos hlt))),
            dif_pos (show (1:ℝ) ∈ unitInterval from ⟨zero_le_one, le_refl _⟩)]
          rfl
  have hval : Continuous fun t => value (A.run t) := by
    refine continuous_iff_continuousAt.2 fun t => ?_
    obtain ⟨z, hz⟩ := hfin t
    have hc : ContinuousAt value (A.run t) := by
      rw [hz]
      exact OnePoint.continuousAt_coe.2 continuousAt_id
    exact hc.comp (IGBlueprint.Lib.N17_2Window.continuous_run A).continuousAt
  have hmid : ∀ t ∈ Icc (0:ℝ) 1, lineOf I A t = value (A.run t) := by
    intro t ht
    show (if t < 0 then value A.start+t else if t ≤ 1 then value (A.run t) else value A.finish+(t-1 : ℝ)) = _
    rw [if_neg (not_lt.2 ht.1), if_pos ht.2]
  have hleft : ∀ t < 0, lineOf I A t = w0 + t := by
    intro t ht
    show (if t < 0 then value A.start+t else if t ≤ 1 then value (A.run t) else value A.finish+(t-1 : ℝ)) = _
    rw [if_pos ht, show A.start = pt w0 from h0]
    rfl
  have hright : ∀ t, 1 < t → lineOf I A t = w + ((t-1 : ℝ) : ℂ) := by
    intro t ht
    show (if t < 0 then value A.start+t else if t ≤ 1 then value (A.run t) else value A.finish+(t-1 : ℝ)) = _
    rw [if_neg (not_lt.2 (le_of_lt (lt_trans one_pos ht))), if_neg (not_le.2 ht), show A.finish = pt w from h1]
    rfl
  have hrun : ∀ t ∈ Icc (0:ℝ) 1, A.run t = pt (lineOf I A t) := by
    intro t ht
    obtain ⟨z, hz⟩ := hfin t
    rw [hmid t ht, hz]; rfl
  have hre : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ (lineOf I A t).re ∧ (lineOf I A t).re ≤ I.modulus ∧
      (t = 0 → (lineOf I A t).re = 0) ∧ (t = 1 → (lineOf I A t).re = I.modulus) ∧
      (0 < t → t < 1 → (lineOf I A t).re < I.modulus) := by
    intro t ht
    have e0 : t = 0 → lineOf I A t = w0 := by
      rintro rfl; rw [hmid _ ht, h0]; rfl
    have e1 : t = 1 → lineOf I A t = w := by
      rintro rfl; rw [hmid _ ht, h1]; rfl
    have ei : 0 < t → t < 1 → 0 ≤ (lineOf I A t).re ∧ (lineOf I A t).re < I.modulus := by
      intro a b
      obtain ⟨z, hz, c, d, -⟩ := strand_point hB h t ⟨a, b⟩
      have : lineOf I A t = z := by rw [hmid t ht, hz]; rfl
      rw [this]; exact ⟨c, d⟩
    have all : 0 ≤ (lineOf I A t).re ∧ (lineOf I A t).re ≤ I.modulus := by
      rcases eq_or_lt_of_le ht.1 with a | a
      · rw [e0 a.symm, hw0r]; exact ⟨le_refl _, hm.le⟩
      rcases eq_or_lt_of_le ht.2 with b | b
      · rw [e1 b, hwm]; exact ⟨hm.le, le_refl _⟩
      exact ⟨(ei a b).1, (ei a b).2.le⟩
    exact ⟨all.1, all.2, fun a => by rw [e0 a, hw0r], fun a => by rw [e1 a, hwm], fun a b => (ei a b).2⟩
  have hL : ∀ t < 0, (lineOf I A t).re = t := by
    intro t ht; rw [hleft t ht]; simp [hw0r]
  have hR : ∀ t, 1 < t → (lineOf I A t).re = I.modulus + (t-1) := by
    intro t ht; rw [hright t ht, Complex.add_re, Complex.ofReal_re, hwm]
  have hcont : Continuous (lineOf I A) := by
    have e : lineOf I A = fun t : ℝ => if t ≤ 0 then w0 + (t:ℂ) else
        if t ≤ 1 then value (A.run t) else w + ((t-1 : ℝ) : ℂ) := by
      funext t
      by_cases a : t ≤ 0
      · rw [if_pos a]
        rcases eq_or_lt_of_le a with rfl | b
        · rw [hmid 0 ⟨le_refl _, zero_le_one⟩, h0]
          simp [value, pt]
        · exact hleft t b
      · rw [if_neg a]
        by_cases b : t ≤ 1
        · rw [if_pos b]; exact hmid t ⟨(not_le.1 a).le, b⟩
        · rw [if_neg b]; exact hright t (not_le.1 b)
    rw [e]
    refine Continuous.if_le (by fun_prop) (Continuous.if_le hval (by fun_prop) continuous_id continuous_const
      fun x hx => ?_) continuous_id continuous_const fun x hx => ?_
    · subst hx; rw [h1]; simp [value, pt]
    · subst hx; rw [if_pos zero_le_one, h0]; simp [value, pt]
  have hinj : Function.Injective (lineOf I A) := by
    have cls : ∀ t, (t < 0 ∧ (lineOf I A t).re < 0) ∨ (t ∈ Icc (0:ℝ) 1 ∧ 0 ≤ (lineOf I A t).re ∧ (lineOf I A t).re ≤ I.modulus) ∨
        (1 < t ∧ I.modulus < (lineOf I A t).re) := by
      intro t
      rcases lt_or_ge t 0 with a | a
      · exact Or.inl ⟨a, by rw [hL t a]; exact a⟩
      rcases le_or_gt t 1 with b | b
      · exact Or.inr (Or.inl ⟨⟨a, b⟩, (hre t ⟨a, b⟩).1, (hre t ⟨a, b⟩).2.1⟩)
      · exact Or.inr (Or.inr ⟨b, by rw [hR t b]; linarith⟩)
    intro x y hxy
    have he : (lineOf I A x).re = (lineOf I A y).re := by rw [hxy]
    rcases cls x with ⟨a, a'⟩ | ⟨a, a', a''⟩ | ⟨a, a'⟩ <;> rcases cls y with ⟨b, b'⟩ | ⟨b, b', b''⟩ | ⟨b, b'⟩ <;>
      try (exfalso; linarith)
    · rw [hL x a, hL y b] at he; exact he
    · refine h.1 a b ?_
      rw [hrun x a, hrun y b, hxy]
    · rw [hR x a, hR y b] at he; linarith
  have hlo : Tendsto (Complex.re ∘ lineOf I A) atBot atBot := by
    refine tendsto_id.congr' ?_
    filter_upwards [eventually_lt_atBot (0:ℝ)] with t ht
    exact (hL t ht).symm
  have hhi : Tendsto (Complex.re ∘ lineOf I A) atTop atTop := by
    have : Tendsto (fun t : ℝ => (I.modulus - 1) + t) atTop atTop := tendsto_atTop_add_const_left _ _ tendsto_id
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop (1:ℝ)] with t ht
    show _ = (lineOf I A t).re
    rw [hR t ht]; ring
  exact ⟨w, hwm, h1, h0, ⟨hcont, hinj, hlo, hhi⟩, hleft, hrun, hright⟩

theorem right_height {I : AnnularCut} {B : Ribbon} {s : Bool} {A : Curve} (hB : Fit I B) (h : Strand I B s A)
    (w : ℂ) (hw : w.re = I.modulus) (h1 : A.run 1 = pt w) (k : ℤ) :
    ∀ t, I.modulus < (deck k (lineOf I A t)).re → (deck k (lineOf I A t)).im = w.im + fullTurn * k := by
  intro t ht
  obtain ⟨w', hw', h1', h0, -, hl, hr, hR⟩ := strand_line hB h
  have e : w' = w := OnePoint.coe_injective (h1'.symm.trans h1)
  rw [deck_re] at ht
  rw [deck_im]
  have hm := modulus_pos hB
  have ht1 : 1 < t := by
    by_contra hc
    have hc' := not_lt.1 hc
    rcases lt_or_ge t 0 with a | a
    · rw [hl t a] at ht
      simp at ht
      linarith
    · have hp := hr t ⟨a, hc'⟩
      rcases eq_or_lt_of_le hc' with b | b
      · subst b
        have : lineOf I A 1 = w' := OnePoint.coe_injective (hp.symm.trans h1')
        rw [this, hw'] at ht; exact lt_irrefl _ ht
      rcases eq_or_lt_of_le a with c | c
      · subst c
        have : lineOf I A 0 = (height I s : ℂ) * Complex.I := OnePoint.coe_injective (hp.symm.trans h0)
        rw [this] at ht
        simp at ht
        linarith
      · obtain ⟨z, hz, -, d, -⟩ := strand_point hB h t ⟨c, b⟩
        have : lineOf I A t = z := OnePoint.coe_injective (hp.symm.trans hz)
        rw [this] at ht; linarith
  rw [hR t ht1, e]
  simp

/-- A half disk about a flank point of the outer edge lies in the outer disk of the ribbon. -/
theorem flank_disk {I : AnnularCut} {B : Ribbon} (hB : Fit I B) (w : ℂ) (hw : w.re = I.modulus)
    (hfl : pt w ∈ B.endFlanks) : ∃ r > 0, ∀ z ∈ Metric.ball w r, z.re < I.modulus → pt z ∈ B.outer := by
  have hm := modulus_pos hB
  have hext : Extended B.chart half B.outer := hB.1.1.1
  have hopen : IsOpen B.outer := hext.1.2.1.1
  have hcp : IsCompact (B.chart '' closure half) := isClosed_closure.isCompact.image_of_continuousOn hext.2
  have hsub : closure B.outer ⊆ B.chart '' closure half := by
    refine closure_minimal ?_ hcp.isClosed
    rw [← hext.1.2.2.1.image_eq]
    exact image_mono subset_closure
  have hfr := hB.1.2.2.2.1 hfl
  obtain ⟨u, hu, hue⟩ := hsub (frontier_subset_closure hfr)
  have hun : u ∉ half := by
    intro hc
    refine hfr.2 ?_
    rw [hopen.interior_eq, ← hue]
    exact hext.1.2.2.1.mapsTo hc
  obtain ⟨δ, hδ, hev⟩ := hB.2.1.2.2 u ⟨hu, hun⟩ (hue ▸ hfl)
  rw [hue] at hev
  have hball : ∀ᶠ z in 𝓝 w, sdist (pt w) (pt z) < δ := by
    have hc : Tendsto (fun z => pt z) (𝓝 w) (𝓝 (pt w)) := OnePoint.continuous_coe.tendsto w
    have := (Metric.tendsto_nhds.1 hc) (δ / Real.pi) (div_pos hδ Real.pi_pos)
    filter_upwards [this] with z hz
    refine lt_of_le_of_lt (IGBlueprint.Lib.CurveBorel.sdist_le_dist _ _) ?_
    rw [dist_comm]
    have h2 : Real.pi / 2 * dist (pt z) (pt w) ≤ Real.pi / 2 * (δ / Real.pi) :=
      mul_le_mul_of_nonneg_left hz.le (by positivity)
    have h3 : Real.pi / 2 * (δ / Real.pi) = δ / 2 := by
      field_simp
    linarith
  obtain ⟨r, hr, hrb⟩ := Metric.eventually_nhds_iff_ball.1 hball
  set r' := min r I.modulus with hr'
  have hr'0 : 0 < r' := lt_min hr hm
  refine ⟨r', hr'0, fun z hz hzm => ?_⟩
  set D : Set ℂ := Metric.ball w r' ∩ {y | y.re < I.modulus} with hD
  have hDc : IsPreconnected ((fun y => pt y) '' D) :=
    ((convex_ball w r').inter (convex_halfSpace_re_lt I.modulus)).isPreconnected.image _
      OnePoint.continuous_coe.continuousOn
  have hDs : (fun y => pt y) '' D ⊆ sBall (pt w) δ \ (I.base ∪ I.oneEdge) := by
    rintro _ ⟨y, ⟨hy, hym⟩, rfl⟩
    have hym' : y.re < I.modulus := hym
    have hyp : 0 < y.re := by
      have h1 := Complex.abs_re_le_norm (y - w)
      rw [Metric.mem_ball, dist_eq_norm] at hy
      have h2 : |y.re - w.re| < I.modulus := by
        rw [← Complex.sub_re]; exact lt_of_le_of_lt h1 (lt_of_lt_of_le hy (min_le_right _ _))
      rw [hw] at h2
      have := (abs_lt.1 h2).1
      linarith
    refine ⟨hrb y (Metric.ball_subset_ball (min_le_left _ _) hy), ?_⟩
    rintro (⟨v, hv, he⟩ | ⟨v, hv, he⟩)
    · have : v = y := OnePoint.coe_injective he
      subst this
      exact (ne_of_gt hyp) hv
    · have : v = y := OnePoint.coe_injective he
      subst this
      exact (ne_of_lt hym') hv
  have hne : (𝓝[half] u).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hu
  have htend : Tendsto B.chart (𝓝[half] u) (𝓝 (pt w)) := by
    rw [← hue]
    exact (hext.2 u hu).mono subset_closure
  have hop : IsOpen ((fun y => pt y) '' Metric.ball w r') :=
    OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball
  obtain ⟨x, ⟨hx1, hx2⟩, hx3⟩ := ((hev.and (htend.eventually (hop.mem_nhds
    ⟨w, Metric.mem_ball_self hr'0, rfl⟩))).and self_mem_nhdsWithin).exists
  obtain ⟨y, hy, hye⟩ := hx2
  have hxo : B.chart x ∈ B.outer := hext.1.2.2.1.mapsTo hx3
  have hym : y.re < I.modulus := by
    obtain ⟨v, hv, he⟩ := hB.2.2 hxo
    have : v = y := OnePoint.coe_injective (he.trans hye.symm)
    exact this ▸ hv.2
  have hxD : B.chart x ∈ (fun y => pt y) '' D := ⟨y, ⟨hy, hym⟩, hye⟩
  exact hx1 (hDc.subset_connectedComponentIn hxD hDs ⟨z, ⟨hz, hzm⟩, rfl⟩)

theorem finish_flank {I : AnnularCut} {B : Ribbon} {s : Bool} {A : Curve} (hB : Fit I B) (h : Strand I B s A) :
    A.finish ∈ B.endFlanks := by
  have hm := modulus_pos hB
  obtain ⟨w, hw, h1⟩ := h.2.2.1
  have h1' : A.run 1 = pt w := h1.symm
  have hcl : A.run 1 ∈ closure B.inner := by
    have hop : IsOpen ((fun y => pt y) '' {y : ℂ | 0 < y.re}) :=
      OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_lt continuous_const Complex.continuous_re)
    have hmem : A.run 1 ∈ (fun y => pt y) '' {y : ℂ | 0 < y.re} :=
      ⟨w, show 0 < w.re by rw [show w.re = I.modulus from hw]; exact hm, h1'.symm⟩
    have htend : Tendsto A.run (𝓝[<] 1) (𝓝 (A.run 1)) :=
      ((IGBlueprint.Lib.N17_2Window.continuous_run A).tendsto 1).mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto htend ?_
    have hpos : ∀ᶠ t in 𝓝[<] (1:ℝ), 0 < t :=
      nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)
    filter_upwards [htend.eventually (hop.mem_nhds hmem), self_mem_nhdsWithin, hpos] with t ht ht1 ht0
    obtain ⟨y, hy, hye⟩ := ht
    obtain ⟨z, hz, -, -, hin⟩ := strand_point hB h t ⟨ht0, ht1⟩
    have : y = z := OnePoint.coe_injective (hye.trans hz)
    rw [hz]
    exact hin (this ▸ hy)
  by_contra hc
  obtain ⟨y, hy, hye⟩ := hB.2.2 (hB.1.2.2.1 ⟨hcl, hc⟩)
  have : y = w := OnePoint.coe_injective (hye.trans h1')
  rw [this] at hy
  exact (ne_of_lt hy.2) hw

theorem strands_disjoint {I : AnnularCut} (hs : I.separated) {B C : Ribbon} (hB : Fit I B) (hC : Fit I C)
    (hdis : ∀ k : ℤ, Disjoint B.outer (atInfinity (deck k) '' C.outer)) {s e : Bool} (hse : s ≠ e) {A D : Curve}
    (hA : Strand I B s A) (hD : Strand I C e D) (hDm : D.openTrace ⊆ C.inner) (k : ℤ) :
    ∀ t u, lineOf I A t ≠ deck k (lineOf I D u) := by
  intro t u heq
  have hm := modulus_pos hB
  obtain ⟨w, hw, h1, h0, -, hl, hr, hR⟩ := strand_line hB hA
  obtain ⟨v, hv, g1, g0, -, gl, gr, gR⟩ := strand_line hC hD
  have hh : height I s ≠ height I e + fullTurn * k := by
    intro hc
    have hsep : I.force - I.driver ∈ Ioo 0 fullTurn := hs
    have hT : 0 < fullTurn := lt_trans hsep.1 hsep.2
    have key : ∀ n : ℤ, I.force - I.driver ≠ fullTurn * n := by
      intro n hn
      rw [hn] at hsep
      have a : (0:ℝ) < n := pos_of_mul_pos_right hsep.1 hT.le
      have b : (n:ℝ) < 1 := by
        by_contra hb
        have := mul_le_mul_of_nonneg_left (not_lt.1 hb) hT.le
        linarith [hsep.2]
      have a' : 0 < n := by exact_mod_cast a
      have b' : n < 1 := by exact_mod_cast b
      omega
    cases s <;> cases e <;> simp [height] at hc hse
    · exact key (-k) (by push_cast; linarith)
    · exact key k (by linarith)
  have hflank : w = deck k v → False := by
    intro hwv
    have fa : pt w ∈ B.endFlanks := h1 ▸ finish_flank hB hA
    have fd : pt v ∈ C.endFlanks := g1 ▸ finish_flank hC hD
    obtain ⟨r1, hr1, H1⟩ := flank_disk hB w hw fa
    obtain ⟨r2, hr2, H2⟩ := flank_disk hC v hv fd
    set d := min (min r1 r2) I.modulus / 2 with hd
    have hd0 : 0 < d := by
      have : 0 < min (min r1 r2) I.modulus := lt_min (lt_min hr1 hr2) hm
      positivity
    have hd1 : d < r1 := by
      have := le_trans (min_le_left (min r1 r2) I.modulus) (min_le_left _ _)
      linarith
    have hd2 : d < r2 := by
      have := le_trans (min_le_left (min r1 r2) I.modulus) (min_le_right _ _)
      linarith
    have m1 : pt (w - (d:ℂ)) ∈ B.outer := by
      refine H1 _ ?_ ?_
      · rw [Metric.mem_ball, dist_eq_norm]
        simpa [abs_of_pos hd0] using hd1
      · simp [hw, hd0]
    have m2 : pt (v - (d:ℂ)) ∈ C.outer := by
      refine H2 _ ?_ ?_
      · rw [Metric.mem_ball, dist_eq_norm]
        simpa [abs_of_pos hd0] using hd2
      · simp [hv, hd0]
    refine Set.disjoint_left.1 (hdis k) m1 ⟨_, m2, ?_⟩
    show pt (deck k (v - (d:ℂ))) = pt (w - (d:ℂ))
    congr 1
    rw [hwv]; simp [deck]; ring
  have hre : (lineOf I A t).re = (lineOf I D u).re := by rw [heq, deck_re]
  -- position of a point of a line
  have posA : ∀ t, (t < 0 ∧ (lineOf I A t).re < 0) ∨ (t = 0) ∨ (t ∈ Ioo (0:ℝ) 1 ∧ 0 ≤ (lineOf I A t).re ∧ (lineOf I A t).re < I.modulus) ∨
      (t = 1) ∨ (1 < t ∧ I.modulus < (lineOf I A t).re) := by
    intro t
    rcases lt_trichotomy t 0 with a | a | a
    · refine Or.inl ⟨a, ?_⟩
      rw [hl t a]; simpa using a
    · exact Or.inr (Or.inl a)
    rcases lt_trichotomy t 1 with b | b | b
    · obtain ⟨z, hz, c, d, -⟩ := strand_point hB hA t ⟨a, b⟩
      have : lineOf I A t = z := OnePoint.coe_injective ((hr t ⟨a.le, b.le⟩).symm.trans hz)
      exact Or.inr (Or.inr (Or.inl ⟨⟨a, b⟩, this ▸ c, this ▸ d⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl b)))
    · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨b, ?_⟩)))
      rw [hR t b]; simp [hw]; linarith
  have posD : ∀ t, (t < 0 ∧ (lineOf I D t).re < 0) ∨ (t = 0) ∨ (t ∈ Ioo (0:ℝ) 1 ∧ 0 ≤ (lineOf I D t).re ∧ (lineOf I D t).re < I.modulus) ∨
      (t = 1) ∨ (1 < t ∧ I.modulus < (lineOf I D t).re) := by
    intro t
    rcases lt_trichotomy t 0 with a | a | a
    · refine Or.inl ⟨a, ?_⟩
      rw [gl t a]; simpa using a
    · exact Or.inr (Or.inl a)
    rcases lt_trichotomy t 1 with b | b | b
    · obtain ⟨z, hz, c, d, -⟩ := strand_point hC hD t ⟨a, b⟩
      have : lineOf I D t = z := OnePoint.coe_injective ((gr t ⟨a.le, b.le⟩).symm.trans hz)
      exact Or.inr (Or.inr (Or.inl ⟨⟨a, b⟩, this ▸ c, this ▸ d⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl b)))
    · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨b, ?_⟩)))
      rw [gR t b]; simp [hv]; linarith
  have z0A : lineOf I A 0 = (height I s : ℂ) * Complex.I :=
    OnePoint.coe_injective ((hr 0 ⟨le_refl _, zero_le_one⟩).symm.trans h0)
  have z0D : lineOf I D 0 = (height I e : ℂ) * Complex.I :=
    OnePoint.coe_injective ((gr 0 ⟨le_refl _, zero_le_one⟩).symm.trans g0)
  have z1A : lineOf I A 1 = w := OnePoint.coe_injective ((hr 1 ⟨zero_le_one, le_refl _⟩).symm.trans h1)
  have z1D : lineOf I D 1 = v := OnePoint.coe_injective ((gr 1 ⟨zero_le_one, le_refl _⟩).symm.trans g1)
  have r0A : (lineOf I A 0).re = 0 := by rw [z0A]; simp
  have r0D : (lineOf I D 0).re = 0 := by rw [z0D]; simp
  have r1A : (lineOf I A 1).re = I.modulus := by rw [z1A, hw]
  have r1D : (lineOf I D 1).re = I.modulus := by rw [z1D, hv]
  have starts : lineOf I A 0 = deck k (lineOf I D 0) → False := by
    intro hc
    rw [z0A, z0D] at hc
    have := congrArg Complex.im hc
    rw [deck_im] at this
    simp at this
    exact hh this
  have ends : lineOf I A 1 = deck k (lineOf I D 1) → False := by
    intro hc
    rw [z1A, z1D] at hc
    exact hflank hc
  have valS : ∀ e' : Bool, value (I.start e') = (height I e' : ℂ) * Complex.I := by
    intro e'; rfl
  rcases posA t with ⟨a, a'⟩ | a | ⟨a, a', a''⟩ | a | ⟨a, a'⟩
  · rcases posD u with ⟨b, b'⟩ | b | ⟨b, b', b''⟩ | b | ⟨b, b'⟩
    · rw [hl t a, gl u b] at heq
      have h1' := congrArg Complex.re heq
      have h2' := congrArg Complex.im heq
      rw [deck_im] at h2'
      simp at h2'
      exact hh h2'
    · subst b; linarith
    · linarith
    · subst b; linarith
    · linarith
  · subst a
    rcases posD u with ⟨b, b'⟩ | b | ⟨b, b', b''⟩ | b | ⟨b, b'⟩
    · linarith
    · subst b; exact starts heq
    · obtain ⟨z, hz, -⟩ := strand_point hC hD u b
      have hzu : lineOf I D u = z := OnePoint.coe_injective ((gr u ⟨b.1.le, b.2.le⟩).symm.trans hz)
      refine hD.2.2.2.2.1 (-k) s ⟨u, b, ?_⟩
      rw [hz, valS, ← z0A, heq, hzu, deck_add, neg_add_cancel, deck_zero]
    · subst b; linarith
    · linarith
  · rcases posD u with ⟨b, b'⟩ | b | ⟨b, b', b''⟩ | b | ⟨b, b'⟩
    · linarith
    · subst b
      obtain ⟨z, hz, -⟩ := strand_point hB hA t a
      have hzt : lineOf I A t = z := OnePoint.coe_injective ((hr t ⟨a.1.le, a.2.le⟩).symm.trans hz)
      refine hA.2.2.2.2.1 k e ⟨t, a, ?_⟩
      rw [hz, valS, ← z0D, ← heq, hzt]
    · obtain ⟨z, hz, -, -, hin⟩ := strand_point hB hA t a
      have hzt : lineOf I A t = z := OnePoint.coe_injective ((hr t ⟨a.1.le, a.2.le⟩).symm.trans hz)
      have hDin : D.run u ∈ C.inner := hDm ⟨u, b, rfl⟩
      obtain ⟨y, hy, hye⟩ := hC.2.2 (hC.1.2.1 hDin)
      have hyu : lineOf I D u = y := OnePoint.coe_injective ((gr u ⟨b.1.le, b.2.le⟩).symm.trans hye.symm)
      have hz0 : 0 < z.re := by rw [← hzt, hre, hyu]; exact hy.1
      refine Set.disjoint_left.1 (hdis k) (hB.1.2.1 (hin hz0)) ⟨D.run u, hC.1.2.1 hDin, ?_⟩
      rw [← hye]
      show pt (deck k y) = pt z
      rw [← hyu, ← heq, hzt]
    · subst b; linarith
    · linarith
  · subst a
    rcases posD u with ⟨b, b'⟩ | b | ⟨b, b', b''⟩ | b | ⟨b, b'⟩
    · linarith
    · subst b; linarith
    · linarith
    · subst b; exact ends heq
    · linarith
  · rcases posD u with ⟨b, b'⟩ | b | ⟨b, b', b''⟩ | b | ⟨b, b'⟩
    · linarith
    · subst b; linarith
    · linarith
    · subst b; linarith
    · rw [hR t a, gR u b] at heq
      have h1' := congrArg Complex.re heq
      have h2' := congrArg Complex.im heq
      rw [deck_re] at h1'
      rw [deck_im] at h2'
      simp [hw, hv] at h1' h2'
      refine hflank (Complex.ext ?_ ?_)
      · rw [deck_re, hw, hv]
      · rw [deck_im]; exact h2'

/-- Two disjoint lines with right ends in one turn, one above the other, are ordered lifts. -/
theorem lifts_of_heights {I : AnnularCut} {A D : Curve}
    (hf : ProperLine (lineOf I A)) (hg : ProperLine (lineOf I D)) (a b : ℝ)
    (hfr : ∀ k : ℤ, ∀ t, I.modulus < (deck k (lineOf I A t)).re → (deck k (lineOf I A t)).im = a + fullTurn * k)
    (hgr : ∀ k : ℤ, ∀ t, I.modulus < (deck k (lineOf I D t)).re → (deck k (lineOf I D t)).im = b + fullTurn * k)
    (hd : ∀ k : ℤ, ∀ t u, lineOf I A t ≠ deck k (lineOf I D u)) (hab : a < b) (hba : b < a + fullTurn) (j : ℤ) :
    let C := (I.extendedLine A).translate j
    let E := (I.extendedLine D).translate j
    C.lower E ∧ E.lower ((I.extendedLine A).translate (j+1)) ∧
      ¬ C.sharedAny E ∧ ¬ E.sharedAny ((I.extendedLine A).translate (j+1)) := by
  intro C E
  have h1 : ∀ t u, deck j (lineOf I A t) ≠ deck j (lineOf I D u) := by
    intro t u h
    have h' := congrArg (deck (-j)) h
    rw [deck_add, deck_add, neg_add_cancel, deck_zero, deck_zero] at h'
    exact hd 0 t u (by rw [deck_zero]; exact h')
  have h2 : ∀ u t, deck j (lineOf I D u) ≠ deck (j+1) (lineOf I A t) := by
    intro u t h
    have h' := congrArg (deck (-(j+1))) h
    rw [deck_add, deck_add, neg_add_cancel, deck_zero] at h'
    refine hd (-1) t u ?_
    rw [← h']; congr 1; ring
  have L1 := lines_lower (proper_deck hf j) (proper_deck hg j) h1 I.modulus _ _ (hfr j) (hgr j)
    (by linarith)
  have L2 := lines_lower (proper_deck hg j) (proper_deck hf (j+1)) h2 I.modulus _ _ (hgr j) (hfr (j+1))
    (by push_cast; linarith)
  exact ⟨⟨L1.1, L1.2.1, L1.2.2.1.trans subset_closure, L1.2.2.2.trans subset_closure⟩,
    ⟨L2.1, L2.2.1, L2.2.2.1.trans subset_closure, L2.2.2.2.trans subset_closure⟩,
    not_shared C E (proper_deck hf j).cont (proper_deck hg j).cont h1,
    not_shared E _ (proper_deck hg j).cont (proper_deck hf (j+1)).cont h2⟩

theorem strand_of_ordered {I : AnnularCut} {B : Ribbon} {x : DirectedPair} (h : I.ordered x) (s : Bool)
    (hsub : (if s then x.2 else x.1).openTrace ⊆ B.inner ∪ B.endFlanks) :
    Strand I B s (if s then x.2 else x.1) := by
  have h' := h.1 s
  exact ⟨h'.1, h'.2.1, h'.2.2.1, h'.2.2.2.2.1, h'.2.2.2.2.2, hsub⟩

/-- The two models of a matched pair: heights of the right ends. -/
theorem model_heights {I : AnnularCut} (hs : I.separated) {B C : Ribbon} (hB : Fit I B) (hC : Fit I C)
    (hdis : ∀ k : ℤ, Disjoint B.outer (atInfinity (deck k) '' C.outer)) (hord : I.ordered (B.model, C.model))
    (SB : Strand I B false B.model) (SC : Strand I C true C.model) (hCm : C.model.openTrace ⊆ C.inner)
    (b c : ℂ) (hb : b.re = I.modulus) (hc : c.re = I.modulus) (hb1 : B.model.run 1 = pt b) (hc1 : C.model.run 1 = pt c) :
    b.im < c.im ∧ c.im < b.im + fullTurn ∧
      range (deck 0 ∘ lineOf I B.model) ⊆ downSet (deck 0 ∘ lineOf I C.model) ∧
      range (deck 1 ∘ lineOf I B.model) ⊆ upSet (deck 0 ∘ lineOf I C.model) := by
  obtain ⟨_, _, _, _, hfB, -⟩ := strand_line hB SB
  obtain ⟨_, _, _, _, hfC, -⟩ := strand_line hC SC
  have d := strands_disjoint hs hB hC hdis (by decide : false ≠ true) SB SC hCm
  have H := hord.2.2 0
  have h0 : range (deck 0 ∘ lineOf I B.model) ⊆ downSet (deck 0 ∘ lineOf I C.model) := by
    refine below_of_closure (proper_deck hfC 0) H.1.2.2.1 (Set.disjoint_left.2 ?_)
    rintro z ⟨t, rfl⟩ ⟨u, hu⟩
    refine d 0 t u ?_
    simpa [Function.comp, deck_zero] using hu.symm
  have h1 : range (deck 1 ∘ lineOf I B.model) ⊆ upSet (deck 0 ∘ lineOf I C.model) := by
    refine above_of_closure (proper_deck hfC 0) H.2.1.2.2.2 (Set.disjoint_left.2 ?_)
    rintro z ⟨t, rfl⟩ ⟨u, hu⟩
    refine d (-1) t u ?_
    have h' := congrArg (deck (-1)) hu
    simp only [Function.comp] at h'
    rw [deck_add, deck_add, neg_add_cancel, deck_zero] at h'
    rw [← h']; congr 1
  have m := I.modulus
  refine ⟨?_, ?_, h0, h1⟩
  · have := lt_of_below (proper_deck hfB 0) (proper_deck hfC 0)
      (fun t u h => d 0 t u (by simpa [Function.comp, deck_zero] using h)) I.modulus _ _
      (right_height hB SB b hb hb1 0) (right_height hC SC c hc hc1 0) h0
    simpa using this
  · have := lt_of_above (proper_deck hfC 0) (proper_deck hfB 1)
      (fun u t h => by
        refine d (-1) t u ?_
        have h' := congrArg (deck (-1)) h
        simp only [Function.comp] at h'
        rw [deck_add, deck_add, neg_add_cancel, deck_zero] at h'
        rw [← h']; congr 1)
      I.modulus _ _ (right_height hC SC c hc hc1 0) (right_height hB SB b hb hb1 1) h1
    simpa using this

/-- A crossing path which lands in the first ribbon still crosses with the model of the other ribbon. -/
theorem cross_first (I : AnnularCut) (hI : I.marked) (hs : I.separated) (B C : Ribbon) (h : matchPair I B C)
    (X Y : Curve) (hX : lands I B false X) (hXY : I.crossing (X,Y)) : I.crossing (X, C.model) := by
  obtain ⟨hvB, hvC, hfB, hfC, hou, hdis, -, hcr⟩ := h
  have FB : Fit I B := ⟨hvB, hfB, subset_union_left.trans hou⟩
  have FC : Fit I C := ⟨hvC, hfC, subset_union_right.trans hou⟩
  have hCm : C.model.openTrace ⊆ C.inner := hvC.2.2.2.2.2.2.2
  have SX : Strand I B false X := strand_of_ordered hXY.1 false hX.2.1
  have SB : Strand I B false B.model :=
    strand_of_ordered hcr.1 false (hvB.2.2.2.2.2.2.2.trans subset_union_left)
  have SC : Strand I C true C.model := strand_of_ordered hcr.1 true (hCm.trans subset_union_left)
  obtain ⟨x, hx, hx1, -, hfX, hlX, -⟩ := strand_line FB SX
  obtain ⟨b, hb, hb1, -, hfBm, hlB, -⟩ := strand_line FB SB
  obtain ⟨c, hc, hc1, -, hfCm, -⟩ := strand_line FC SC
  have dX := strands_disjoint hs FB FC hdis (by decide : false ≠ true) SX SC hCm
  have dB := strands_disjoint hs FB FC hdis (by decide : false ≠ true) SB SC hCm
  obtain ⟨bc, cb, h0, h1⟩ := model_heights hs FB FC hdis hcr.1 SB SC hCm b c hb hc hb1 hc1
  have shared : lineOf I X (-1) = lineOf I B.model (-1) := by
    rw [hlX (-1) (by norm_num), hlB (-1) (by norm_num)]
  have g := proper_deck hfCm 0
  have X0 : range (deck 0 ∘ lineOf I X) ⊆ downSet (deck 0 ∘ lineOf I C.model) := by
    refine (isPreconnected_range (proper_deck hfX 0).cont).subset_right_of_subset_union
      g.sides.1 g.sides.2.1 g.sides.2.2.1 ?_
      ⟨_, ⟨-1, rfl⟩, ?_⟩
    · rw [g.sides.2.2.2.1]
      rintro z ⟨t, rfl⟩ ⟨u, hu⟩
      refine dX 0 t u ?_
      simpa [Function.comp, deck_zero] using hu.symm
    · have := h0 ⟨-1, rfl⟩
      simpa only [Function.comp, shared] using this
  have X1 : range (deck 1 ∘ lineOf I X) ⊆ upSet (deck 0 ∘ lineOf I C.model) := by
    refine (isPreconnected_range (proper_deck hfX 1).cont).subset_left_of_subset_union
      g.sides.1 g.sides.2.1 g.sides.2.2.1 ?_
      ⟨_, ⟨-1, rfl⟩, ?_⟩
    · rw [g.sides.2.2.2.1]
      rintro z ⟨t, rfl⟩ ⟨u, hu⟩
      refine dX (-1) t u ?_
      have h' := congrArg (deck (-1)) hu
      simp only [Function.comp] at h'
      rw [deck_add, deck_add, neg_add_cancel, deck_zero] at h'
      rw [← h']; congr 1
    · have := h1 ⟨-1, rfl⟩
      simpa only [Function.comp, shared] using this
  have xc : x.im < c.im := by
    have := lt_of_below (proper_deck hfX 0) g
      (fun t u h => dX 0 t u (by simpa [Function.comp, deck_zero] using h)) I.modulus _ _
      (right_height FB SX x hx hx1 0) (right_height FC SC c hc hc1 0) X0
    simpa using this
  have cx : c.im < x.im + fullTurn := by
    have := lt_of_above g (proper_deck hfX 1)
      (fun u t h => by
        refine dX (-1) t u ?_
        have h' := congrArg (deck (-1)) h
        simp only [Function.comp] at h'
        rw [deck_add, deck_add, neg_add_cancel, deck_zero] at h'
        rw [← h']; congr 1)
      I.modulus _ _ (right_height FC SC c hc hc1 0) (right_height FB SX x hx hx1 1) X1
    simpa using this
  refine ⟨⟨fun s => ?_, hXY.1.2.1,
    fun j => lifts_of_heights hfX hfCm x.im c.im (right_height FB SX x hx hx1) (right_height FC SC c hc hc1)
      dX xc cx j⟩, hXY.2.1, hcr.2.2⟩
  cases s
  · exact hXY.1.1 false
  · exact hcr.1.1 true

theorem cross_second (I : AnnularCut) (hI : I.marked) (hs : I.separated) (B C : Ribbon) (h : matchPair I B C)
    (X Y : Curve) (hY : lands I C true Y) (hXY : I.crossing (X,Y)) : I.crossing (B.model, Y) := by
  obtain ⟨hvB, hvC, hfB, hfC, hou, hdis, -, hcr⟩ := h
  have FB : Fit I B := ⟨hvB, hfB, subset_union_left.trans hou⟩
  have FC : Fit I C := ⟨hvC, hfC, subset_union_right.trans hou⟩
  have hdis' : ∀ k : ℤ, Disjoint C.outer (atInfinity (deck k) '' B.outer) := by
    intro k
    refine Set.disjoint_left.2 ?_
    rintro z hz ⟨y, hy, rfl⟩
    refine Set.disjoint_left.1 (hdis (-k)) hy ⟨_, hz, ?_⟩
    obtain ⟨w, -, rfl⟩ := FB.2.2 hy
    show pt (deck (-k) (deck k w)) = pt w
    rw [deck_add, neg_add_cancel, deck_zero]
  have hCm : C.model.openTrace ⊆ C.inner := hvC.2.2.2.2.2.2.2
  have hBm : B.model.openTrace ⊆ B.inner := hvB.2.2.2.2.2.2.2
  have SY : Strand I C true Y := strand_of_ordered hXY.1 true hY.2.1
  have SB : Strand I B false B.model := strand_of_ordered hcr.1 false (hBm.trans subset_union_left)
  have SC : Strand I C true C.model := strand_of_ordered hcr.1 true (hCm.trans subset_union_left)
  obtain ⟨y, hy, hy1, -, hfY, hlY, -⟩ := strand_line FC SY
  obtain ⟨b, hb, hb1, -, hfBm, -⟩ := strand_line FB SB
  obtain ⟨c, hc, hc1, -, hfCm, hlC, -⟩ := strand_line FC SC
  have flip : ∀ D : Curve, (∀ k : ℤ, ∀ t u, lineOf I D t ≠ deck k (lineOf I B.model u)) →
      ∀ k : ℤ, ∀ t u, lineOf I B.model t ≠ deck k (lineOf I D u) := by
    intro D d k t u h
    refine d (-k) u t ?_
    rw [h, deck_add, neg_add_cancel, deck_zero]
  have dY := flip Y (strands_disjoint hs FC FB hdis' (by decide : true ≠ false) SY SB hBm)
  have dC := flip C.model (strands_disjoint hs FC FB hdis' (by decide : true ≠ false) SC SB hBm)
  obtain ⟨bc, cb, -, -⟩ := model_heights hs FB FC hdis hcr.1 SB SC hCm b c hb hc hb1 hc1
  have lifts := fun j => lifts_of_heights hfBm hfCm b.im c.im (right_height FB SB b hb hb1)
    (right_height FC SC c hc hc1) dC bc cb j
  have shared : lineOf I Y (-1) = lineOf I C.model (-1) := by
    rw [hlY (-1) (by norm_num), hlC (-1) (by norm_num)]
  have g0 := proper_deck hfBm 0
  have g1 := proper_deck hfBm 1
  have dis0 : ∀ u t, deck 0 (lineOf I B.model u) ≠ lineOf I Y t := by
    intro u t h
    rw [deck_zero] at h
    exact dY 0 u t (by rw [deck_zero]; exact h)
  have dis1 : ∀ t u, lineOf I Y t ≠ deck 1 (lineOf I B.model u) := by
    intro t u h
    refine dY (-1) u t ?_
    rw [h, deck_add, neg_add_cancel, deck_zero]
  have C0 : range (deck 0 ∘ lineOf I C.model) ⊆ upSet (deck 0 ∘ lineOf I B.model) := by
    have L := lines_lower g0 (proper_deck hfCm 0) (fun t u h => dC 0 t u (by simpa [Function.comp, deck_zero] using h))
      I.modulus _ _ (right_height FB SB b hb hb1 0) (right_height FC SC c hc hc1 0) (by simpa using bc)
    exact L.2.2.2
  have C1 : range (deck 0 ∘ lineOf I C.model) ⊆ downSet (deck 1 ∘ lineOf I B.model) := by
    have L := lines_lower (proper_deck hfCm 0) g1 (fun u t h => by
        refine dC (-1) t u ?_
        have h' := congrArg (deck (-1)) h
        simp only [Function.comp] at h'
        rw [deck_add, deck_add, neg_add_cancel, deck_zero] at h'
        rw [← h']; congr 1)
      I.modulus _ _ (right_height FC SC c hc hc1 0) (right_height FB SB b hb hb1 1) (by simpa using cb)
    exact L.2.2.1
  have Y0 : range (deck 0 ∘ lineOf I Y) ⊆ upSet (deck 0 ∘ lineOf I B.model) := by
    refine (isPreconnected_range (proper_deck hfY 0).cont).subset_left_of_subset_union
      g0.sides.1 g0.sides.2.1 g0.sides.2.2.1 ?_ ⟨_, ⟨-1, rfl⟩, ?_⟩
    · rw [g0.sides.2.2.2.1]
      rintro z ⟨t, rfl⟩ ⟨u, hu⟩
      refine dis0 u t ?_
      simpa [Function.comp, deck_zero] using hu
    · have := C0 ⟨-1, rfl⟩
      simpa only [Function.comp, shared] using this
  have Y1 : range (deck 0 ∘ lineOf I Y) ⊆ downSet (deck 1 ∘ lineOf I B.model) := by
    refine (isPreconnected_range (proper_deck hfY 0).cont).subset_right_of_subset_union
      g1.sides.1 g1.sides.2.1 g1.sides.2.2.1 ?_ ⟨_, ⟨-1, rfl⟩, ?_⟩
    · rw [g1.sides.2.2.2.1]
      rintro z ⟨t, rfl⟩ ⟨u, hu⟩
      refine dis1 t u ?_
      simp only [Function.comp, deck_zero] at hu
      exact hu.symm
    · have := C1 ⟨-1, rfl⟩
      simpa only [Function.comp, shared] using this
  have by' : b.im < y.im := by
    have := lt_of_above g0 (proper_deck hfY 0) (fun u t h => dis0 u t (by simpa [Function.comp, deck_zero] using h))
      I.modulus _ _ (right_height FB SB b hb hb1 0) (right_height FC SY y hy hy1 0) Y0
    simpa using this
  have yb : y.im < b.im + fullTurn := by
    have := lt_of_below (proper_deck hfY 0) g1 (fun t u h => dis1 t u (by simpa [Function.comp, deck_zero] using h))
      I.modulus _ _ (right_height FC SY y hy hy1 0) (right_height FB SB b hb hb1 1) Y1
    simpa using this
  refine ⟨⟨fun s => ?_, hcr.1.2.1,
    fun j => lifts_of_heights hfBm hfY b.im y.im (right_height FB SB b hb hb1) (right_height FC SY y hy hy1)
      dY by' yb j⟩, hcr.2.1, hXY.2.2⟩
  cases s
  · exact hcr.1.1 false
  · exact hXY.1.1 true

/-! ## Connectivity of the matched cells -/

/-- Two ribbons about one model arc contain a third one. -/
theorem narrow_ribbon (B1 B2 : Ribbon) (R : Region) (h1 : B1.valid) (h2 : B2.valid) (f1 : ribbonFull B1 R)
    (f2 : ribbonFull B2 R) (hm : B1.model = B2.model) :
    ∃ B : Ribbon, B.valid ∧ ribbonFull B R ∧ B.outer ⊆ B1.outer ∧ B.outer ⊆ B2.outer ∧ B.model = B1.model := by
  obtain ⟨c1, s1, l1, k1, m1, a1, b1, o1⟩ := h1
  obtain ⟨c2, s2, l2, k2, m2, a2, b2, o2⟩ := h2
  obtain ⟨⟨p1, e1, q1⟩, ⟨-, r1, t1⟩, u1⟩ := f1
  obtain ⟨⟨p2, e2, q2⟩, ⟨-, r2, t2⟩, u2⟩ := f2
  have hx : B2.entry = B1.entry := by rw [← a2, ← hm, a1]
  have hy : B2.exit = B1.exit := by rw [← b2, ← hm, b1]
  have D1 : Lib.N77_4Narrow.Disk R B1.entry B1.exit B1.model B1.outer B1.inner B1.endFlanks B1.chart :=
    ⟨c1, s1, l1, k1, p1, o1, e1, q1, r1, t1, u1⟩
  have D2 : Lib.N77_4Narrow.Disk R B1.entry B1.exit B1.model B2.outer B2.inner B2.endFlanks B2.chart := by
    rw [hm, ← hx, ← hy]; exact ⟨c2, s2, l2, k2, p2, o2, e2, q2, r2, t2, u2⟩
  obtain ⟨U, N, E, f, D, hU, -⟩ := Lib.N77_4Narrow.narrow m1 a1 b1 D1 D2
  exact ⟨⟨N, U, f, B1.entry, B1.exit, E, B1.model⟩,
    ⟨D.chart, D.sub, D.clos, D.flanks, m1, a1, b1, D.arc⟩,
    ⟨⟨D.opn, D.ends, D.chord⟩, ⟨D.opn, D.onR, D.sector⟩, D.flank⟩, hU.trans inter_subset_left,
    hU.trans inter_subset_right, rfl⟩

/-- Two ribbons about one first model contain a narrower one which fits every partner of either. -/
theorem narrow_first (I : AnnularCut) (hI : I.marked) (hs : I.separated) (B1 B2 C1 C2 : Ribbon)
    (h1 : matchPair I B1 C1) (h2 : matchPair I B2 C2) (hm : B1.model = B2.model) :
    ∃ B : Ribbon, (∀ C, matchPair I B1 C → matchPair I B C) ∧ (∀ C, matchPair I B2 C → matchPair I B C) := by
  obtain ⟨v1, -, f1, -⟩ := h1
  obtain ⟨v2, -, f2, -⟩ := h2
  obtain ⟨B, v, f, s1, s2, e⟩ := narrow_ribbon B1 B2 _ v1 v2 f1 f2 hm
  have key : ∀ B' : Ribbon, B.outer ⊆ B'.outer → B.model = B'.model → ∀ C, matchPair I B' C → matchPair I B C := by
    intro B' hs' he C ⟨_, vC, _, fC, hstr, hd, hself, hcr⟩
    refine ⟨v, vC, f, fC, union_subset (hs'.trans (subset_union_left.trans hstr)) (subset_union_right.trans hstr),
      fun j => (hd j).mono_left hs', fun j hj => ⟨(hself j hj).1.mono hs' (image_mono hs'), (hself j hj).2⟩, ?_⟩
    rw [he]; exact hcr
  exact ⟨B, key B1 s1 e, key B2 s2 (e.trans hm)⟩

theorem narrow_second (I : AnnularCut) (hI : I.marked) (hs : I.separated) (B1 B2 C1 C2 : Ribbon)
    (h1 : matchPair I B1 C1) (h2 : matchPair I B2 C2) (hm : C1.model = C2.model) :
    ∃ C : Ribbon, (∀ B, matchPair I B C1 → matchPair I B C) ∧ (∀ B, matchPair I B C2 → matchPair I B C) := by
  obtain ⟨-, v1, -, f1, -⟩ := h1
  obtain ⟨-, v2, -, f2, -⟩ := h2
  obtain ⟨C, v, f, s1, s2, e⟩ := narrow_ribbon C1 C2 _ v1 v2 f1 f2 hm
  have key : ∀ C' : Ribbon, C.outer ⊆ C'.outer → C.model = C'.model → ∀ B, matchPair I B C' → matchPair I B C := by
    intro C' hs' he B ⟨vB, _, fB, _, hstr, hd, hself, hcr⟩
    refine ⟨vB, v, fB, f, union_subset (subset_union_left.trans hstr) (hs'.trans (subset_union_right.trans hstr)),
      fun j => (hd j).mono_right (image_mono hs'), fun j hj => ⟨(hself j hj).1, (hself j hj).2.mono hs' (image_mono hs')⟩, ?_⟩
    rw [he]; exact hcr
  exact ⟨C, key C1 s1 e, key C2 s2 (e.trans hm)⟩

/-- A pair of arcs which are the models of some matched cell. -/
def Arcs (I : AnnularCut) (m : Curve × Curve) : Prop :=
  ∃ k : Cell, matchPair I k.1 k.2 ∧ (k.1.model, k.2.model) = m

/-- A crossing pair whose arcs stay in the open strip between their ends. A crossing arc may touch the base, and then
no ribbon contains it. -/
def Good (I : AnnularCut) (m : Curve × Curve) : Prop :=
  I.crossing m ∧ m.1.openTrace ⊆ I.strip ∧ m.2.openTrace ⊆ I.strip ∧
    ∀ j : ℤ, Disjoint m.1.openTrace (atInfinity (deck j) '' m.2.openTrace)

theorem good_of_arcs (I : AnnularCut) (m : Curve × Curve) (h : Arcs I m) : Good I m := by
  obtain ⟨k, ⟨hB, hC, -, -, hsub, hdis, -, hcr⟩, rfl⟩ := h
  have h1 : k.1.model.openTrace ⊆ k.1.outer := hB.2.2.2.2.2.2.2.trans hB.2.1
  have h2 : k.2.model.openTrace ⊆ k.2.outer := hC.2.2.2.2.2.2.2.trans hC.2.1
  exact ⟨hcr, h1.trans (subset_union_left.trans hsub), h2.trans (subset_union_right.trans hsub),
    fun j => (hdis j).mono h1 (image_mono h2)⟩

section Tubes
open IGBlueprint.Lib.N77_4Band IGBlueprint.Lib.N29_1

private theorem pt_finish_trace (c : Curve) : c.finish ∈ c.trace := ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩

/-- A point of a line strictly inside the strip is a point of the open trace. -/
private theorem line_inside {M y0 y1 : ℝ} {c : Curve} (hM : 0 < M) (hc : IGBlueprint.Lib.N77_4Band.Cross M y0 y1 c) {z : ℂ}
    (hz : z ∈ range (IGBlueprint.Lib.N77_4Band.lineOf c)) (h : z.re ∈ Ioo 0 M) : pt z ∈ c.openTrace := by
  obtain ⟨t, ht, e⟩ := (line_of hM hc).mem_trace hz h.1.le h.2.le
  rcases eq_or_lt_of_le ht.1 with k | k
  · rw [← k, show c.run 0 = c.start from rfl, hc.start] at e
    have := congrArg Complex.re (OnePoint.coe_injective e)
    simp at this
    linarith [h.1]
  rcases eq_or_lt_of_le ht.2 with k' | k'
  · rw [k', show c.run 1 = c.finish from rfl, hc.finish] at e
    have := congrArg Complex.re (OnePoint.coe_injective e)
    simp at this
    linarith [h.2]
  exact ⟨t, ⟨k, k'⟩, e⟩

/-- Two extended lines with the first weakly below the second have ordered right ends. -/
private theorem end_lt {M a0 a1 b0 b1 : ℝ} {f g : ℝ → ℂ} (hf : IGBlueprint.Lib.N77_4Band.Wall M a0 a1 f) (hg : IGBlueprint.Lib.N77_4Band.Wall M b0 b1 g)
    (hsub : range f ⊆ closure (downSet g))
    (hf' : ∀ t : ℝ, 1 < t → f t = (M : ℂ) + a1 * Complex.I + ((t - 1 : ℝ) : ℂ))
    (hg' : ∀ t : ℝ, 1 < t → g t = (M : ℂ) + b1 * Complex.I + ((t - 1 : ℝ) : ℂ))
    (a b : Passage) (ha : a.pos = f) (hb : b.pos = g) (ia : a.I = univ) (ib : b.I = univ)
    (hs : ¬ a.sharedAny b) : a1 < b1 := by
  rcases lt_trichotomy a1 b1 with h | h | h
  · exact h
  · refine absurd ?_ hs
    refine ⟨2, ia ▸ mem_univ _, 3, ia ▸ mem_univ _, 2, ib ▸ mem_univ _, 3, ib ▸ mem_univ _,
      by norm_num, by norm_num, ?_⟩
    refine IGBlueprint.Lib.N77_4Narrow.ofFun_congr fun u hu => ?_
    have k : 1 < 2 + (3 - 2) * u := by linarith [hu.1]
    show pt (a.pos (2 + (3 - 2) * u)) = pt (b.pos (2 + (3 - 2) * u))
    rw [ha, hb, hf' _ k, hg' _ k, h]
  · set z : ℂ := ((M + 1 : ℝ) : ℂ) + a1 * Complex.I with hz
    have zre : M ≤ z.re := by simp [hz]
    have zim : z.im = a1 := by simp [hz]
    have zf : z ∈ range f := (hf.right z zre).2 zim
    have zu : z ∈ upSet g := hg.up_right zre (by rw [zim]; exact h)
    obtain ⟨w, hwu, hwd⟩ := mem_closure_iff.1 (hsub zf) _ hg.open_up zu
    exact absurd (hg.disj.le_bot ⟨hwu, hwd⟩) id

end Tubes

open IGBlueprint.Lib.N77_4Band IGBlueprint.Lib.N29_1 in
/-- PIECE (i): every such pair carries matched ribbons (thin Jordan neighbourhoods of the arcs, with flanks on the
base and on the outer edge). -/
theorem arcs_of_good (I : AnnularCut) (hI : I.marked) (hs : I.separated) (m : Curve × Curve)
    (h : Good I m) : Arcs I m := by
  have hM : 0 < I.modulus := hI.2.2.2.1
  have hcr : I.crossing m := h.1
  have odis := h.2.2.2
  have o1 := h.2.1
  have o2 := h.2.2.1
  obtain ⟨hends, -, hord⟩ := hcr.1
  obtain ⟨s1, b1, ⟨w1, hw1, e1⟩, -⟩ := hends false
  obtain ⟨s2, b2, ⟨w2, hw2, e2⟩, -⟩ := hends true
  replace s1 : m.1.Simple := s1
  replace s2 : m.2.Simple := s2
  replace b1 : m.1.start = pt (I.driver * Complex.I) := b1
  replace b2 : m.2.start = pt (I.force * Complex.I) := b2
  replace e1 : m.1.finish = pt w1 := e1.symm
  replace e2 : m.2.finish = pt w2 := e2.symm
  have wform : ∀ w : ℂ, w.re = I.modulus → w = (I.modulus : ℂ) + (w.im : ℂ) * Complex.I := by
    intro w hw
    apply Complex.ext <;> simp [hw]
  set x1 := w1.im with hx1
  set y1 := w2.im with hy1
  have CX : IGBlueprint.Lib.N77_4Band.Cross I.modulus I.driver x1 m.1 :=
    ⟨s1, b1, by rw [e1]; exact congrArg pt (wform w1 hw1), o1⟩
  have CY : IGBlueprint.Lib.N77_4Band.Cross I.modulus I.force y1 m.2 :=
    ⟨s2, b2, by rw [e2]; exact congrArg pt (wform w2 hw2), o2⟩
  have T0 : 0 < fullTurn := by unfold fullTurn; positivity
  have h0 : I.driver < I.force := by linarith [hs.1]
  have h0' : I.force < I.driver + fullTurn := by linarith [hs.2]
  have LX := line_of hM CX
  have LY := line_of hM CY
  have WX := LX.wall hM
  have WY := LY.wall hM
  have WX' := WX.shift fullTurn
  have tail : ∀ {y0 y : ℝ} {c : Curve}, IGBlueprint.Lib.N77_4Band.Cross I.modulus y0 y c → ∀ t : ℝ, 1 < t →
      IGBlueprint.Lib.N77_4Band.lineOf c t = (I.modulus : ℂ) + y * Complex.I + ((t - 1 : ℝ) : ℂ) := by
    intro y0 y c hc t ht
    unfold IGBlueprint.Lib.N77_4Band.lineOf
    rw [if_neg (by linarith), if_neg (not_le.2 ht), hc.finish]
    rfl
  have tail' : ∀ t : ℝ, 1 < t → IGBlueprint.Lib.N77_4Band.lineOf m.1 t + (fullTurn : ℂ) * Complex.I =
      (I.modulus : ℂ) + ((x1 + fullTurn : ℝ) : ℂ) * Complex.I + ((t - 1 : ℝ) : ℂ) := by
    intro t ht
    rw [tail CX t ht]; push_cast; ring
  have hj := hord 0
  have C0 : ((I.extendedLine m.1).translate 0).pos = IGBlueprint.Lib.N77_4Band.lineOf m.1 := by
    funext t
    show deck 0 (IGBlueprint.Lib.N77_4Band.lineOf m.1 t) = IGBlueprint.Lib.N77_4Band.lineOf m.1 t
    simp [deck]
  have D0 : ((I.extendedLine m.2).translate 0).pos = IGBlueprint.Lib.N77_4Band.lineOf m.2 := by
    funext t
    show deck 0 (IGBlueprint.Lib.N77_4Band.lineOf m.2 t) = IGBlueprint.Lib.N77_4Band.lineOf m.2 t
    simp [deck]
  have C1 : ((I.extendedLine m.1).translate (0 + 1)).pos =
      fun t => IGBlueprint.Lib.N77_4Band.lineOf m.1 t + (fullTurn : ℂ) * Complex.I := by
    funext t
    show deck (0 + 1) (IGBlueprint.Lib.N77_4Band.lineOf m.1 t) = _
    simp [deck]
  have h1 : x1 < y1 :=
    end_lt WX WY (by rw [← C0, ← D0]; exact hj.1.2.2.1) (tail CX) (tail CY) _ _ C0 D0 rfl rfl
      hj.2.2.1
  have h1' : y1 < x1 + fullTurn :=
    end_lt WY WX' (by rw [← D0, ← C1]; exact hj.2.1.2.2.1) (tail CY) tail' _ _ D0 C1 rfl rfl
      hj.2.2.2
  have d1 : Disjoint (range (IGBlueprint.Lib.N77_4Band.lineOf m.1)) (range (IGBlueprint.Lib.N77_4Band.lineOf m.2)) := by
    refine disjoint_left.2 fun z hz hz' => ?_
    by_cases a : z.re ≤ 0
    · have p := (WX.left z a).1 hz
      have q := (WY.left z a).1 hz'
      linarith
    by_cases b : I.modulus ≤ z.re
    · have p := (WX.right z b).1 hz
      have q := (WY.right z b).1 hz'
      linarith
    have k : z.re ∈ Ioo 0 I.modulus := ⟨not_le.1 a, not_le.1 b⟩
    refine disjoint_left.1 (odis 0) (line_inside hM CX hz k) ⟨pt z, line_inside hM CY hz' k, ?_⟩
    show pt (deck 0 z) = pt z
    simp [deck]
  have d2 : Disjoint (range (IGBlueprint.Lib.N77_4Band.lineOf m.2))
      (range (fun t => IGBlueprint.Lib.N77_4Band.lineOf m.1 t + (fullTurn : ℂ) * Complex.I)) := by
    refine disjoint_left.2 fun z hz hz' => ?_
    by_cases a : z.re ≤ 0
    · have p := (WY.left z a).1 hz
      have q := (WX'.left z a).1 hz'
      linarith
    by_cases b : I.modulus ≤ z.re
    · have p := (WY.right z b).1 hz
      have q := (WX'.right z b).1 hz'
      linarith
    have k : z.re ∈ Ioo 0 I.modulus := ⟨not_le.1 a, not_le.1 b⟩
    obtain ⟨t, ht⟩ := hz'
    have k' : (IGBlueprint.Lib.N77_4Band.lineOf m.1 t).re = z.re := by rw [← ht]; simp
    have hX : pt (IGBlueprint.Lib.N77_4Band.lineOf m.1 t) ∈ m.1.openTrace :=
      line_inside hM CX (mem_range_self t) (k' ▸ k)
    refine disjoint_left.1 (odis (-1)) hX ⟨pt z, line_inside hM CY hz k, ?_⟩
    show pt (deck (-1) z) = pt (IGBlueprint.Lib.N77_4Band.lineOf m.1 t)
    rw [← ht]
    congr 1
    simp [deck]
  obtain ⟨F, V, U, E, G, W, Z, E', tX, tY, sub, cross, self⟩ :=
    two_tubes (T := fullTurn) hM CX CY h0 h1 h0' h1' d1 d2
  have valid : ∀ (F : SphereMap) (V U E : Set Sph) (a : Curve), a.Simple → IGBlueprint.Lib.N77_4Band.Tube I.modulus a F V U E →
      (⟨V, U, F, a.start, a.finish, E, a⟩ : Ribbon).valid ∧
        ribbonFull ⟨V, U, F, a.start, a.finish, E, a⟩ (I.base ∪ I.oneEdge) := by
    intro F V U E a ha t
    exact ⟨⟨⟨t.ext, t.zero, t.inf⟩, t.sub, t.cl, t.front, ha, rfl, rfl, t.model⟩,
      ⟨t.isOpen, t.ends, t.chord⟩, ⟨t.isOpen, t.onWalls, t.sector⟩, t.flank⟩
  obtain ⟨vX, fX⟩ := valid F V U E m.1 s1 tX
  obtain ⟨vY, fY⟩ := valid G W Z E' m.2 s2 tY
  exact ⟨(⟨V, U, F, m.1.start, m.1.finish, E, m.1⟩, ⟨W, Z, G, m.2.start, m.2.finish, E', m.2⟩),
    ⟨vX, vY, fX, fY, sub, cross, self, h.1⟩, rfl⟩

/-- PIECE (ii), IG.tex 35143-35168: second arcs are joined by a chain in which consecutive arcs have a common first
partner. With `L(c)` the open side below `c`: take crossings `q = c_0 < c_1 < .. < c_N < D q` and
`r_k` = filled component of `L q ∩ (L q' ∪ D^-k L c_k)`; then `D^-1 r_k < r_(k+1) ≤ r_k`, and the partner lies in that
band. Its end exists because the allowed pairs of ends are convex (`receive` connected). Then the same from `q'`. -/
theorem good_chain_of_planar (hP : IGBlueprint.Lib.N77_4Chain.Planar)
    (I : AnnularCut) (hI : I.marked) (hs : I.separated)
    (hr : ∀ s, IsPreconnected (I.receive s)) (m m' : Curve × Curve) (hm : Good I m) (hm' : Good I m') :
    ∃ (N : ℕ) (r s : ℕ → Curve), r 0 = m.2 ∧ r N = m'.2 ∧
      ∀ k < N, Good I (s k, r k) ∧ Good I (s k, r (k+1)) := by
  obtain ⟨hg, hsub, -, hmod, hmap, -, -, ⟨e, he, hr0⟩, h1, -, hE⟩ := hI
  have hstub : I.stub = e.prefixTo I.time := by first | exact hr0.1 | exact hr0
  obtain ⟨hf1, -, h00, hφ, -, -, -, -, hdis, -⟩ := hg
  have h0W : pt 0 ∉ I.region := by
    intro h
    refine h.2 ?_
    intro h'
    have h2 : pt 0 ∈ I.stub.trace := by
      refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      rw [hstub]
      exact IGBlueprint.Lib.N27_1.PrefixState.start_prefixTo he I.time
    exact connectedComponentIn_subset _ _ h' h2
  have hpole : pole ∉ I.outer.region := fun h =>
    connectedComponentIn_subset _ _ h (Or.inl ⟨1, ⟨zero_le_one, le_rfl⟩, hf1⟩)
  obtain ⟨hd, h0, hper⟩ := IGBlueprint.Lib.N77_4Chain.coord_props (m := I.modulus) I.map I.outer.diskChart
    I.region I.outer.region hmap hφ sdiff_subset h00 h0W hpole I.diskLog (fun _ => rfl)
  obtain ⟨N, r, s, h0', hN, h⟩ := IGBlueprint.Lib.N77_4Chain.good_chain_core hP I.modulus I.driver I.force
    hmod hs I.diskLog hd h0 hper h1 hE I.outer.offsets I.outer.receivers hdis I.receive (fun _ => rfl) hr
    m m' hm hm'
  exact ⟨N, r, s, h0', hN, fun k hk => ⟨(h k hk).1, (h k hk).2.1⟩⟩

/-- The same words without the planar hypothesis: c5's `arcBetween` supplies it. -/
theorem good_chain
    (I : AnnularCut) (hI : I.marked) (hs : I.separated)
    (hr : ∀ s, IsPreconnected (I.receive s)) (m m' : Curve × Curve) (hm : Good I m) (hm' : Good I m') :
    ∃ (N : ℕ) (r s : ℕ → Curve), r 0 = m.2 ∧ r N = m'.2 ∧
      ∀ k < N, Good I (s k, r k) ∧ Good I (s k, r (k+1)) :=
  good_chain_of_planar IGBlueprint.Lib.N77_4Between.arcBetween I hI hs hr m m' hm hm'

/-- IG.tex 35143-35168 on arcs alone: any two pairs of model arcs are joined by changing one arc at a time. -/
theorem arcs_connected (I : AnnularCut) (hI : I.marked) (hs : I.separated)
    (hr : ∀ s, IsPreconnected (I.receive s)) (m m' : Curve × Curve) (hm : Arcs I m) (hm' : Arcs I m') :
    Relation.ReflTransGen (fun a b => Arcs I a ∧ Arcs I b ∧ (a.1 = b.1 ∨ a.2 = b.2)) m m' := by
  obtain ⟨N, r, s, h0, hN, hstep⟩ :=
    good_chain I hI hs hr m m' (good_of_arcs I m hm) (good_of_arcs I m' hm')
  have A := arcs_of_good I hI hs
  have key : ∀ k, k ≤ N → ∃ x, Arcs I (x, r k) ∧
      Relation.ReflTransGen (fun a b => Arcs I a ∧ Arcs I b ∧ (a.1 = b.1 ∨ a.2 = b.2)) m (x, r k) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨m.1, ?_⟩
      rw [h0]
      exact ⟨hm, .refl⟩
    | succ k ih =>
      intro hk
      obtain ⟨x, hx, path⟩ := ih (Nat.le_of_succ_le hk)
      have a := A _ (hstep k hk).1
      have b := A _ (hstep k hk).2
      exact ⟨s k, b, (path.tail ⟨hx, a, Or.inr rfl⟩).tail ⟨a, b, Or.inl rfl⟩⟩
  obtain ⟨x, hx, path⟩ := key N le_rfl
  exact path.tail ⟨hx, hm', Or.inr hN⟩

/-- IG.tex 35143-35170: model crossings deform into one another, one ribbon at a time. -/
theorem connected (I : AnnularCut) (hI : I.marked) (hs : I.separated)
    (hr : ∀ s, IsPreconnected (I.receive s)) (k k' : Cell)
    (hk : matchPair I k.1 k.2) (hk' : matchPair I k'.1 k'.2) :
    Relation.ReflTransGen (Step I) k k' := by
  have same : ∀ k k' : Cell, matchPair I k.1 k.2 → matchPair I k'.1 k'.2 →
      k.1.model = k'.1.model ∨ k.2.model = k'.2.model → Relation.ReflTransGen (Step I) k k' := by
    intro k k' h h' e
    rcases e with e | e
    · obtain ⟨B, h1, h2⟩ := narrow_first I hI hs k.1 k'.1 k.2 k'.2 h h' e
      have a : matchPair I B k.2 := h1 _ h
      have b : matchPair I B k'.2 := h2 _ h'
      have s1 : Step I k (B, k.2) := ⟨h, a, Or.inr rfl⟩
      have s2 : Step I (B, k.2) (B, k'.2) := ⟨a, b, Or.inl rfl⟩
      have s3 : Step I (B, k'.2) k' := ⟨b, h', Or.inr rfl⟩
      exact ((Relation.ReflTransGen.single s1).tail s2).tail s3
    · obtain ⟨C, h1, h2⟩ := narrow_second I hI hs k.1 k'.1 k.2 k'.2 h h' e
      have a : matchPair I k.1 C := h1 _ h
      have b : matchPair I k'.1 C := h2 _ h'
      have s1 : Step I k (k.1, C) := ⟨h, a, Or.inl rfl⟩
      have s2 : Step I (k.1, C) (k'.1, C) := ⟨a, b, Or.inr rfl⟩
      have s3 : Step I (k'.1, C) k' := ⟨b, h', Or.inl rfl⟩
      exact ((Relation.ReflTransGen.single s1).tail s2).tail s3
  have H := arcs_connected I hI hs hr (k.1.model, k.2.model) (k'.1.model, k'.2.model)
    ⟨k, hk, rfl⟩ ⟨k', hk', rfl⟩
  have key : ∀ m', Relation.ReflTransGen (fun a b => Arcs I a ∧ Arcs I b ∧ (a.1 = b.1 ∨ a.2 = b.2))
      (k.1.model, k.2.model) m' → ∀ k' : Cell, matchPair I k'.1 k'.2 → (k'.1.model, k'.2.model) = m' →
      Relation.ReflTransGen (Step I) k k' := by
    intro m' hm'
    induction hm' with
    | refl =>
      intro k' h' e
      exact same k k' hk h' (Or.inl (congrArg Prod.fst e).symm)
    | tail _ hbc ih =>
      intro k' h' e
      obtain ⟨⟨j, hj, ej⟩, _, share⟩ := hbc
      refine (ih j hj ej).trans (same j k' hj h' ?_)
      rcases share with sh | sh
      · exact Or.inl (((congrArg Prod.fst ej).trans sh).trans (congrArg Prod.fst e).symm)
      · exact Or.inr (((congrArg Prod.snd ej).trans sh).trans (congrArg Prod.snd e).symm)
  exact key _ H k' hk' rfl

/-! ## Proved: positivity of every cell, constancy and the assembly -/

theorem disintegrate (P : Measure DirectedPair) [IsFiniteMeasure P] (F G : DirectedPair → Curve)
    (hF : Measurable F) (hG : Measurable G) (K : Curve → Measure Curve) (h : Given P F G K) :
    ∃ κ : Kernel Curve Curve, IsMarkovKernel κ ∧ (∀ᵐ x ∂P.map F, κ x = K x) ∧
      P.map (fun w => (F w, G w)) = (P.map F) ⊗ₘ κ := by
  classical
  obtain ⟨_, _, hKm, hKp, hrect⟩ := h
  set K1 := hKm.mk K with hK1
  have hE : MeasurableSet {x : Curve | K1 x univ = 1} :=
    (Measure.measurable_coe .univ).comp hKm.measurable_mk (measurableSet_singleton 1)
  let κ : Kernel Curve Curve := ⟨fun x => if K1 x univ = 1 then K1 x else Measure.dirac default,
    Measurable.ite hE hKm.measurable_mk measurable_const⟩
  have hκ : IsMarkovKernel κ := ⟨fun x => by
    by_cases h1 : K1 x univ = 1
    · have : κ x = K1 x := if_pos h1
      rw [this]; exact ⟨h1⟩
    · have : κ x = Measure.dirac default := if_neg h1
      rw [this]; infer_instance⟩
  have hae : ∀ᵐ x ∂P.map F, κ x = K x := by
    filter_upwards [hKm.ae_eq_mk, hKp] with x h1 h2
    have h3 : K1 x univ = 1 := by
      rw [show K1 x = K x from h1.symm]; exact h2.measure_univ
    show (if K1 x univ = 1 then K1 x else Measure.dirac default) = K x
    rw [if_pos h3]; exact h1.symm
  refine ⟨κ, hκ, hae, ?_⟩
  refine Measure.ext_prod fun {A B} hA hB => ?_
  rw [Measure.map_apply (hF.prodMk hG) (hA.prod hB), Measure.compProd_apply_prod hA hB]
  show P {w | F w ∈ A ∧ G w ∈ B} = ∫⁻ x in A, κ x B ∂P.map F
  rw [hrect A B hA hB, setLIntegral_map hA (κ.measurable_coe hB) hF]
  refine setLIntegral_congr_fun_ae (hF hA) ?_
  filter_upwards [ae_of_ae_map hF.aemeasurable hae] with w hw _
  rw [hw]

theorem model_mass (μ : Measure Curve) (A : Curve) (h : supportAt μ A) {ε : ℝ} (hε : 0 < ε) :
    0 < μ (Metric.ball A ε) := by
  obtain ⟨T, _, hT, h0⟩ := h ε hε
  refine h0.trans_le (measure_mono fun X hX => ?_)
  rw [Metric.mem_ball, dist_comm]
  exact hT hX

theorem univ_ne (μ : Measure Curve) (A : Curve) (h : supportAt μ A) : μ ≠ 0 := by
  intro h0
  have := model_mass μ A h one_pos
  rw [h0] at this
  simp at this

/-- A positive cell gives mass to first paths near the first model, and to second paths near the second. -/
theorem marginal_pos (P : Measure DirectedPair) (I : AnnularCut) (M : Bool → Ribbon → Measure Curve)
    (hM : matchSupport P I M) (k : Cell) (hk : matchPair I k.1 k.2) (hpos : Positive P (cellSet I k))
    {ε : ℝ} (hε : 0 < ε) :
    0 < P (Metric.ball k.1.model ε ×ˢ univ) ∧ 0 < P (univ ×ˢ Metric.ball k.2.model ε) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hM.2.2 k.1 k.2 hk
  have h := h5 hpos
  have hne : ∀ E : Set DirectedPair, (M false k.1).prod (M true k.2) E ≠ 0 → 0 < P E := by
    intro E hE
    refine pos_iff_ne_zero.2 fun h0 => hE (h.2 ?_)
    exact le_antisymm ((Measure.restrict_le_self E).trans h0.le) zero_le
  have u1 : (M false k.1) univ ≠ 0 := Measure.measure_univ_ne_zero.2 (univ_ne _ _ h3)
  have u2 : (M true k.2) univ ≠ 0 := Measure.measure_univ_ne_zero.2 (univ_ne _ _ h4)
  refine ⟨hne _ ?_, hne _ ?_⟩
  · rw [Measure.prod_prod]
    exact mul_ne_zero (model_mass _ _ h3 hε).ne' u2
  · rw [Measure.prod_prod]
    exact mul_ne_zero u1 (model_mass _ _ h4 hε).ne'

theorem full_set (P : Measure DirectedPair) (I : AnnularCut) (hx : ∀ᵐ x ∂P, I.crossing x) :
    ∃ G : Set DirectedPair, MeasurableSet G ∧ (∀ x ∈ G, I.crossing x) ∧ ∀ᵐ x ∂P, x ∈ G := by
  refine ⟨(toMeasurable P {x | ¬ I.crossing x})ᶜ, (measurableSet_toMeasurable _ _).compl, fun x h => ?_, ?_⟩
  · by_contra h0
    exact h (subset_toMeasurable _ _ h0)
  · rw [ae_iff]
    have : {x : DirectedPair | ¬x ∈ (toMeasurable P {x | ¬ I.crossing x})ᶜ}
        = toMeasurable P {x | ¬ I.crossing x} := by
      ext x; simp
    rw [this, measure_toMeasurable]
    exact ae_iff.1 hx

/-- IG.tex 34945-35135: a common event of positive mass reaches some pair of disjoint ribbons. All the
probability of the argument is here; the topology is in `deformation`, `near` and `cross`.
(A countable cover of all crossings by cells alone is FALSE: paths which touch lie in no pair of disjoint ribbons.) -/
theorem reaches (P : Measure DirectedPair) (I : AnnularCut) (M : Bool → Ribbon → Measure Curve)
    (hP : IsProbabilityMeasure P) (hI : I.marked) (hs : I.separated) (hr : ∀ s, IsPreconnected (I.receive s))
    (hx : ∀ᵐ x ∂P, I.crossing x) (hM : matchSupport P I M)
    (f g : Curve → ℝ) (hf : Measurable f) (hg : Measurable g) (hfg : ∀ᵐ x ∂P, f x.1 = g x.2)
    (S : Set ℝ) (hS : MeasurableSet S) (hpos : 0 < P {x | f x.1 ∈ S}) :
    ∃ k : Cell, matchPair I k.1 k.2 ∧ Positive P ({x | f x.1 ∈ S} ∩ cellSet I k) := by
  classical
  obtain ⟨level, hlow, C, hC, hCm, hfit⟩ := deformation I hI hs hr
  obtain ⟨K1, hK1, hK1s⟩ := hM.1
  obtain ⟨κ1, _, hae1, hdis1⟩ := disintegrate P Prod.snd Prod.fst measurable_snd measurable_fst K1 hK1
  obtain ⟨K2, hK2, hK2s⟩ := hM.2.1
  obtain ⟨κ2, _, hae2, hdis2⟩ := disintegrate P Prod.fst Prod.snd measurable_fst measurable_snd K2 hK2
  have hdis2' : P = (P.map Prod.fst) ⊗ₘ κ2 := by
    rw [← hdis2]; exact Measure.map_id.symm
  have R1 : ∀ W : Set DirectedPair, MeasurableSet W → (∀ᵐ x ∂P, x ∈ W) →
      ∀ᵐ Y ∂P.map Prod.snd, ∀ᵐ X ∂κ1 Y, (X, Y) ∈ W := by
    intro W hW h
    have hsw : MeasurableSet (Prod.swap ⁻¹' W : Set (Curve × Curve)) := measurable_swap hW
    have : ∀ᵐ z ∂(P.map Prod.snd) ⊗ₘ κ1, z ∈ Prod.swap ⁻¹' W := by
      rw [← hdis1]
      refine (ae_map_iff (measurable_snd.prodMk measurable_fst).aemeasurable hsw).2 ?_
      filter_upwards [h] with x hx using hx
    exact (Measure.ae_compProd_iff hsw).1 this
  have R2 : ∀ W : Set DirectedPair, MeasurableSet W → (∀ᵐ x ∂P, x ∈ W) →
      ∀ᵐ X ∂P.map Prod.fst, ∀ᵐ Y ∂κ2 X, (X, Y) ∈ W := by
    intro W hW h
    rw [hdis2'] at h
    exact (Measure.ae_compProd_iff hW).1 h
  have s1 : ∀ᵐ Y ∂P.map Prod.snd, ∀ X, I.crossing (X,Y) → supportAt (κ1 Y) X := by
    filter_upwards [hae1, hK1s] with Y h1 h2 X hX
    rw [h1]; exact h2 X hX
  have s2 : ∀ᵐ X ∂P.map Prod.fst, ∀ Y, I.crossing (X,Y) → supportAt (κ2 X) Y := by
    filter_upwards [hae2, hK2s] with X h1 h2 Y hY
    rw [h1]; exact h2 Y hY
  have pick : ∀ (μ : Measure Curve) (A : Curve), supportAt μ A → ∀ ε > 0, ∀ Q : Curve → Prop,
      (∀ᵐ B ∂μ, Q B) → ∃ B, A.fd B < ε ∧ Q B := by
    intro μ A h ε hε Q hQ
    by_contra h0
    push Not at h0
    refine (model_mass μ A h hε).ne' (measure_mono_null (fun B hB => ?_) (ae_iff.1 hQ))
    rw [Metric.mem_ball, dist_comm] at hB
    exact h0 B hB
  have transfer : ∀ (F : DirectedPair → Curve), Measurable F → ∀ Q : Curve → Prop,
      (∀ᵐ A ∂P.map F, Q A) → ∃ H : Set Curve, MeasurableSet H ∧ (∀ A ∈ H, Q A) ∧ ∀ᵐ x ∂P, F x ∈ H := by
    intro F hF Q hQ
    refine ⟨(toMeasurable (P.map F) {A | ¬ Q A})ᶜ, (measurableSet_toMeasurable _ _).compl, fun A h => ?_, ?_⟩
    · by_contra h0
      exact h (subset_toMeasurable _ _ h0)
    · refine ae_of_ae_map hF.aemeasurable (compl_mem_ae_iff.2 ?_)
      rw [measure_toMeasurable]; exact ae_iff.1 hQ
  obtain ⟨G0, hG0, hG0c, hG0ae⟩ := full_set P I hx
  set G : Set DirectedPair := G0 ∩ {x | f x.1 = g x.2} with hGdef
  have hG : MeasurableSet G :=
    hG0.inter (measurableSet_eq_fun (hf.comp measurable_fst) (hg.comp measurable_snd))
  have hGae : ∀ᵐ x ∂P, x ∈ G := by
    filter_upwards [hG0ae, hfg] with x h1 h2 using ⟨h1, h2⟩
  set E : Set DirectedPair := G ∩ {x | f x.1 ∈ S} with hEdef
  have hE : P E ≠ 0 := by
    have : P E = P {x | f x.1 ∈ S} := by
      refine measure_congr ?_
      filter_upwards [hGae] with x h
      exact propext ⟨fun a => a.2, fun a => ⟨h, a⟩⟩
    rw [this]; exact hpos.ne'
  set L : ℕ → Set DirectedPair := fun n => E ∩ {x | level x.1 x.2 = n} with hLdef
  have hex : ∃ n, P (L n) ≠ 0 := by
    by_contra h
    push Not at h
    refine hE (measure_mono_null (fun x hx => ?_) (measure_iUnion_null h))
    exact mem_iUnion.2 ⟨level x.1 x.2, hx, rfl⟩
  have hm : Nat.find hex = 0 := by
    by_contra hm0
    set m := Nat.find hex with hmdef
    have hlt : P (E ∩ {x | level x.1 x.2 < m}) = 0 := by
      have h : ∀ n : Fin m, P (L n) = 0 := fun n => by
        by_contra h
        exact Nat.find_min hex n.2 h
      refine measure_mono_null (fun x hx => ?_) (measure_iUnion_null h)
      exact mem_iUnion.2 ⟨⟨level x.1 x.2, hx.2⟩, hx.1, rfl⟩
    set T := toMeasurable P (E ∩ {x | level x.1 x.2 < m}) with hTdef
    have hT : MeasurableSet T := measurableSet_toMeasurable _ _
    have hTae : ∀ᵐ x ∂P, x ∈ Tᶜ := compl_mem_ae_iff.2 (by rw [measure_toMeasurable]; exact hlt)
    obtain ⟨H, hH, hHQ, hHae⟩ := transfer Prod.fst measurable_fst
      (fun X => (∀ Y, I.crossing (X,Y) → supportAt (κ2 X) Y) ∧ ∀ᵐ Y ∂κ2 X, (X,Y) ∈ G ∧ (X,Y) ∈ Tᶜ)
      (by filter_upwards [s2, R2 G hG hGae, R2 _ hT.compl hTae] with X a b c using ⟨a, b.and c⟩)
    have h3 := ae_of_ae_map measurable_snd.aemeasurable
      (R1 (G ∩ Prod.fst ⁻¹' H) (hG.inter (measurable_fst hH))
        (by filter_upwards [hGae, hHae] with x a b using ⟨a, b⟩))
    have hnull : ∀ᵐ x ∂P, x ∉ L m := by
      filter_upwards [ae_of_ae_map measurable_snd.aemeasurable s1, h3] with x h1 h3 hxL
      obtain ⟨⟨hxG, hxS⟩, hlev⟩ := hxL
      have hlev' : level x.1 x.2 = m := hlev
      obtain ⟨X', hX', δ, hδ, hl⟩ := hlow x.1 x.2 (hG0c _ hxG.1) (by rw [hlev']; omega)
      obtain ⟨X'', hd, hG'', hH''⟩ := pick _ _ (h1 X' hX') δ hδ _ h3
      obtain ⟨hQs, hQ⟩ := hHQ X'' hH''
      obtain ⟨Y', hY', η, hη, hl2⟩ := hl X'' hd (hG0c _ hG''.1)
      obtain ⟨Y'', hd2, hgG, hnT⟩ := pick _ _ (hQs Y' hY') η hη _ hQ
      refine hnT (subset_toMeasurable _ _ ⟨⟨hgG, ?_⟩, ?_⟩)
      · have a : f X'' = g x.2 := hG''.2
        have b : f x.1 = g x.2 := hxG.2
        show f X'' ∈ S
        rw [a, ← b]; exact hxS
      · show level X'' Y'' < m
        rw [← hlev']
        exact hl2 Y'' hd2 (hG0c _ hgG.1)
    exact Nat.find_spec hex (measure_eq_zero_iff_ae_notMem.2 hnull)
  have h0 : P (L 0) ≠ 0 := hm ▸ Nat.find_spec hex
  have hcell : ∃ k ∈ C, P (L 0 ∩ {x | lands I k.1 false x.1 ∧ I.crossing (x.1, k.2.model)}) ≠ 0 := by
    by_contra h
    push Not at h
    refine h0 (measure_mono_null (fun x hxL => ?_) ((measure_biUnion_null_iff hC).2 h))
    obtain ⟨k, hk, hkx⟩ := hfit x.1 x.2 (hG0c _ hxL.1.1.1) hxL.2
    exact mem_biUnion hk ⟨hxL, hkx⟩
  obtain ⟨k, hk, hkpos⟩ := hcell
  have hmk := hCm k hk
  obtain ⟨ε, hε, hn1⟩ := near_first I k.1 k.2 hmk
  obtain ⟨δ, hδ, hn2⟩ := near_second I k.1 k.2 hmk
  set T : Set DirectedPair := E ∩ (Metric.ball k.1.model ε ×ˢ Metric.ball k.2.model δ) with hTdef
  have hT : MeasurableSet T :=
    (hG.inter ((hf.comp measurable_fst) hS)).inter
      (Metric.isOpen_ball.measurableSet.prod Metric.isOpen_ball.measurableSet)
  refine ⟨k, hmk, T, hT, ?_, pos_iff_ne_zero.2 fun hT0 => hkpos ?_⟩
  · rintro ⟨X, Y⟩ ⟨⟨hxG, hxS⟩, h1, h2⟩
    rw [Metric.mem_ball, dist_comm] at h1 h2
    exact ⟨hxS, hn1 X Y (hG0c _ hxG.1) h1, hn2 X Y (hG0c _ hxG.1) h2⟩
  have hTae : ∀ᵐ x ∂P, x ∈ Tᶜ := compl_mem_ae_iff.2 hT0
  obtain ⟨H, hH, hHQ, hHae⟩ := transfer Prod.snd measurable_snd
    (fun Y => (∀ X, I.crossing (X,Y) → supportAt (κ1 Y) X) ∧ ∀ᵐ X ∂κ1 Y, (X,Y) ∈ G ∧ (X,Y) ∈ Tᶜ)
    (by filter_upwards [s1, R1 G hG hGae, R1 _ hT.compl hTae] with Y a b c using ⟨a, b.and c⟩)
  have h3 := ae_of_ae_map measurable_fst.aemeasurable
    (R2 (G ∩ Prod.snd ⁻¹' H) (hG.inter (measurable_snd hH))
      (by filter_upwards [hGae, hHae] with x a b using ⟨a, b⟩))
  have hnull : ∀ᵐ x ∂P, x ∉ L 0 ∩ {x | lands I k.1 false x.1 ∧ I.crossing (x.1, k.2.model)} := by
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable s2, h3] with x h2 h3 hxL
    obtain ⟨⟨⟨hxG, hxS⟩, _⟩, hland, hcr⟩ := hxL
    obtain ⟨Y'', hd, hG'', hH''⟩ := pick _ _ (h2 _ hcr) δ hδ _ h3
    obtain ⟨hQs, hQ⟩ := hHQ Y'' hH''
    have hY := hn2 x.1 Y'' (hG0c _ hG''.1) hd
    have hc := cross_second I hI hs k.1 k.2 hmk x.1 Y'' hY (hG0c _ hG''.1)
    obtain ⟨X'', hd2, hgG, hnT⟩ := pick _ _ (hQs _ hc) ε hε _ hQ
    refine hnT ⟨⟨hgG, ?_⟩, ?_, ?_⟩
    · have a : f X'' = g Y'' := hgG.2
      have b : f x.1 = g Y'' := hG''.2
      show f X'' ∈ S
      rw [a, ← b]; exact hxS
    · show X'' ∈ Metric.ball k.1.model ε
      rw [Metric.mem_ball, dist_comm]; exact hd2
    · show Y'' ∈ Metric.ball k.2.model δ
      rw [Metric.mem_ball, dist_comm]; exact hd
  exact measure_eq_zero_iff_ae_notMem.2 hnull

/-- The first ribbon stays, the second one changes. -/
theorem step_first (P : Measure DirectedPair) (I : AnnularCut) (M : Bool → Ribbon → Measure Curve)
    (hP : IsProbabilityMeasure P) (hI : I.marked) (hs : I.separated) (hx : ∀ᵐ x ∂P, I.crossing x)
    (hM : matchSupport P I M) (B C C' : Ribbon) (h : matchPair I B C) (h' : matchPair I B C')
    (hpos : Positive P (cellSet I (B, C))) : Positive P (cellSet I (B, C')) := by
  obtain ⟨ε, hε, hn1⟩ := near_first I B C' h'
  obtain ⟨δ, hδ, hn2⟩ := near_second I B C' h'
  have hT := (marginal_pos P I M hM (B, C) h hpos hε).1
  obtain ⟨K, hK, hKs⟩ := hM.2.1
  obtain ⟨κ, hκ, hae, hdis⟩ := disintegrate P Prod.fst Prod.snd measurable_fst measurable_snd K hK
  have hdis' : P = (P.map Prod.fst) ⊗ₘ κ := by
    rw [← hdis]
    exact Measure.map_id.symm
  obtain ⟨G, hG, hGc, hGae⟩ := full_set P I hx
  have hG2 : ∀ᵐ X ∂P.map Prod.fst, ∀ᵐ Y ∂κ X, (X, Y) ∈ G := by
    rw [hdis'] at hGae
    exact (Measure.ae_compProd_iff hG).1 hGae
  have hmass : ∀ᵐ X ∂P.map Prod.fst, X ∈ Metric.ball B.model ε → 0 < κ X (Metric.ball C'.model δ) := by
    filter_upwards [hG2, hae, hKs] with X h1 h2 h3 hX
    obtain ⟨Y, hY⟩ := h1.exists
    have hXY := hGc _ hY
    have hl : lands I B false X := hn1 X Y hXY (by
      rw [Metric.mem_ball, dist_comm] at hX
      exact hX)
    have hc := cross_first I hI hs B C' h' X Y hl hXY
    rw [h2]
    exact model_mass _ _ (h3 _ hc) hδ
  set H := G ∩ (Metric.ball B.model ε ×ˢ Metric.ball C'.model δ) with hH
  have hHm : MeasurableSet H :=
    hG.inter (Metric.isOpen_ball.measurableSet.prod Metric.isOpen_ball.measurableSet)
  refine ⟨H, hHm, ?_, ?_⟩
  · rintro ⟨X, Y⟩ ⟨h1, h2, h3⟩
    have hXY := hGc _ h1
    rw [Metric.mem_ball, dist_comm] at h2 h3
    exact ⟨hn1 X Y hXY h2, hn2 X Y hXY h3⟩
  · have h1 : P H = P (Metric.ball B.model ε ×ˢ Metric.ball C'.model δ) := by
      refine measure_congr ?_
      filter_upwards [hGae] with x hxG
      exact propext ⟨fun a => a.2, fun a => ⟨hxG, a⟩⟩
    rw [h1, hdis', Measure.compProd_apply_prod Metric.isOpen_ball.measurableSet Metric.isOpen_ball.measurableSet]
    have hA : 0 < (P.map Prod.fst) (Metric.ball B.model ε) := by
      rw [Measure.map_apply measurable_fst Metric.isOpen_ball.measurableSet, ← prod_univ]
      exact hT
    rw [setLIntegral_pos_iff (κ.measurable_coe Metric.isOpen_ball.measurableSet)]
    refine hA.trans_le (measure_mono_ae ?_)
    filter_upwards [hmass] with X hX hXb
    exact ⟨(hX hXb).ne', hXb⟩

/-- The second ribbon stays, the first one changes. -/
theorem step_second (P : Measure DirectedPair) (I : AnnularCut) (M : Bool → Ribbon → Measure Curve)
    (hP : IsProbabilityMeasure P) (hI : I.marked) (hs : I.separated) (hx : ∀ᵐ x ∂P, I.crossing x)
    (hM : matchSupport P I M) (B B' C : Ribbon) (h : matchPair I B C) (h' : matchPair I B' C)
    (hpos : Positive P (cellSet I (B, C))) : Positive P (cellSet I (B', C)) := by
  obtain ⟨ε, hε, hn1⟩ := near_first I B' C h'
  obtain ⟨δ, hδ, hn2⟩ := near_second I B' C h'
  have hT := (marginal_pos P I M hM (B, C) h hpos hδ).2
  obtain ⟨K, hK, hKs⟩ := hM.1
  obtain ⟨κ, hκ, hae, hdis⟩ := disintegrate P Prod.snd Prod.fst measurable_snd measurable_fst K hK
  obtain ⟨G, hG, hGc, hGae⟩ := full_set P I hx
  have hsw : MeasurableSet (Prod.swap ⁻¹' G : Set (Curve × Curve)) := measurable_swap hG
  have hG2 : ∀ᵐ Y ∂P.map Prod.snd, ∀ᵐ X ∂κ Y, (X, Y) ∈ G := by
    have : ∀ᵐ z ∂(P.map Prod.snd) ⊗ₘ κ, z ∈ Prod.swap ⁻¹' G := by
      rw [← hdis]
      refine (ae_map_iff (measurable_snd.prodMk measurable_fst).aemeasurable hsw).2 ?_
      filter_upwards [hGae] with x hxG using hxG
    exact (Measure.ae_compProd_iff hsw).1 this
  have hmass : ∀ᵐ Y ∂P.map Prod.snd, Y ∈ Metric.ball C.model δ → 0 < κ Y (Metric.ball B'.model ε) := by
    filter_upwards [hG2, hae, hKs] with Y h1 h2 h3 hY
    obtain ⟨X, hX⟩ := h1.exists
    have hXY := hGc _ hX
    have hl : lands I C true Y := hn2 X Y hXY (by
      rw [Metric.mem_ball, dist_comm] at hY
      exact hY)
    have hc := cross_second I hI hs B' C h' X Y hl hXY
    rw [h2]
    exact model_mass _ _ (h3 _ hc) hε
  set H := G ∩ (Metric.ball B'.model ε ×ˢ Metric.ball C.model δ) with hH
  have hHm : MeasurableSet H :=
    hG.inter (Metric.isOpen_ball.measurableSet.prod Metric.isOpen_ball.measurableSet)
  refine ⟨H, hHm, ?_, ?_⟩
  · rintro ⟨X, Y⟩ ⟨h1, h2, h3⟩
    have hXY := hGc _ h1
    rw [Metric.mem_ball, dist_comm] at h2 h3
    exact ⟨hn1 X Y hXY h2, hn2 X Y hXY h3⟩
  · have h1 : P H = P (Prod.swap ⁻¹' (Metric.ball C.model δ ×ˢ Metric.ball B'.model ε)) := by
      refine measure_congr ?_
      filter_upwards [hGae] with x hxG
      exact propext ⟨fun a => ⟨a.2.2, a.2.1⟩, fun a => ⟨hxG, a.2, a.1⟩⟩
    have h2 : P (Prod.swap ⁻¹' (Metric.ball C.model δ ×ˢ Metric.ball B'.model ε))
        = ((P.map Prod.snd) ⊗ₘ κ) (Metric.ball C.model δ ×ˢ Metric.ball B'.model ε) := by
      rw [← hdis, Measure.map_apply (measurable_snd.prodMk measurable_fst)
        (Metric.isOpen_ball.measurableSet.prod Metric.isOpen_ball.measurableSet)]
      rfl
    rw [h1, h2, Measure.compProd_apply_prod Metric.isOpen_ball.measurableSet Metric.isOpen_ball.measurableSet]
    have hA : 0 < (P.map Prod.snd) (Metric.ball C.model δ) := by
      rw [Measure.map_apply measurable_snd Metric.isOpen_ball.measurableSet, ← univ_prod]
      exact hT
    rw [setLIntegral_pos_iff (κ.measurable_coe Metric.isOpen_ball.measurableSet)]
    refine hA.trans_le (measure_mono_ae ?_)
    filter_upwards [hmass] with Y hY hYb
    exact ⟨(hY hYb).ne', hYb⟩

theorem constant_on_cell (P : Measure DirectedPair) (M : Bool → Ribbon → Measure Curve) (I : AnnularCut)
    (hM : matchSupport P I M) (f g : Curve → ℝ) (hfg : ∀ᵐ x ∂P, f x.1 = g x.2) (k : Cell)
    (hk : matchPair I k.1 k.2) (hpos : Positive P (cellSet I k)) :
    ∃ c, (∀ᵐ x ∂P.restrict (cellSet I k), f x.1 = c) ∧
      (∀ᵐ a ∂M false k.1, f a = c) ∧ ∀ᵐ b ∂M true k.2, g b = c := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hM.2.2 k.1 k.2 hk
  have h : Equivalent (P.restrict (cellSet I k)) ((M false k.1).prod (M true k.2)) := h5 hpos
  have := h1
  have := h2
  have : (ae (M false k.1)).NeBot := ae_neBot.2 (univ_ne _ _ h3)
  have : (ae (M true k.2)).NeBot := ae_neBot.2 (univ_ne _ _ h4)
  have hfg' : ∀ᵐ x ∂(M false k.1).prod (M true k.2), f x.1 = g x.2 := h.2.ae_le (ae_restrict_of_ae hfg)
  have h6 : ∀ᵐ a ∂M false k.1, ∀ᵐ b ∂M true k.2, f a = g b := Measure.ae_ae_of_ae_prod hfg'
  obtain ⟨a0, ha0⟩ := h6.exists
  have hf0 : ∀ᵐ a ∂M false k.1, f a = f a0 := by
    filter_upwards [h6] with a ha
    obtain ⟨b, hb1, hb2⟩ := (ha.and ha0).exists
    exact hb1.trans hb2.symm
  have hg0 : ∀ᵐ b ∂M true k.2, g b = f a0 := by
    filter_upwards [ha0] with b hb using hb.symm
  refine ⟨f a0, ?_, hf0, hg0⟩
  have h7 : ∀ᵐ x ∂(M false k.1).prod (M true k.2), f x.1 = f a0 := Measure.quasiMeasurePreserving_fst.ae hf0
  exact h.1.ae_le h7

theorem second_half (P : Measure DirectedPair) (I : AnnularCut) (M : Bool → Ribbon → Measure Curve)
    (hP : IsProbabilityMeasure P) (hI : I.marked) (hs : I.separated) (hr : ∀ s, IsPreconnected (I.receive s))
    (hx : ∀ᵐ x ∂P, I.crossing x) (hM : matchSupport P I M) :
    (∀ F, commonVariable P F → ∃ c, ∀ᵐ x ∂P, F x = c) ∧
      ∀ B C, matchPair I B C → Positive P {x | lands I B false x.1 ∧ lands I C true x.2} := by
  have hstep : ∀ k k', Step I k k' → Positive P (cellSet I k) → Positive P (cellSet I k') := by
    rintro ⟨B, C⟩ ⟨B', C'⟩ ⟨h, h', e | e⟩ hpos
    · obtain rfl : B = B' := e
      exact step_first P I M hP hI hs hx hM B C C' h h' hpos
    · obtain rfl : C = C' := e
      exact step_second P I M hP hI hs hx hM B B' C h h' hpos
  have hchain : ∀ k k', Relation.ReflTransGen (Step I) k k' → Positive P (cellSet I k) →
      Positive P (cellSet I k') := by
    intro k k' h
    induction h with
    | refl => exact id
    | tail _ h ih => exact fun a => hstep _ _ h (ih a)
  have hall : ∀ k : Cell, matchPair I k.1 k.2 → Positive P (cellSet I k) := by
    intro k hk
    have h0 : 0 < P {x : DirectedPair | (fun _ : Curve => (0 : ℝ)) x.1 ∈ (univ : Set ℝ)} := by simp
    obtain ⟨k0, hk0, W, hW, hsub, h1⟩ := reaches P I M hP hI hs hr hx hM (fun _ => 0) (fun _ => 0)
      measurable_const measurable_const (ae_of_all _ fun _ => rfl) univ .univ h0
    exact hchain k0 k (connected I hI hs hr k0 k hk0 hk) ⟨W, hW, fun x hxW => (hsub hxW).2, h1⟩
  refine ⟨fun F hF => ?_, fun B C h => hall (B, C) h⟩
  obtain ⟨⟨_, f, hf, hfF⟩, ⟨_, g, hg, hgF⟩, _⟩ := hF
  have hfg : ∀ᵐ x ∂P, f x.1 = g x.2 := by
    filter_upwards [hfF, hgF] with x a b
    exact a.trans b.symm
  have hcell : ∀ k : Cell, matchPair I k.1 k.2 → ∃ c, (∀ᵐ x ∂P.restrict (cellSet I k), f x.1 = c) ∧
      (∀ᵐ a ∂M false k.1, f a = c) ∧ ∀ᵐ b ∂M true k.2, g b = c :=
    fun k hk => constant_on_cell P M I hM f g hfg k hk (hall k hk)
  choose! c hc using hcell
  have hadj : ∀ k k', Step I k k' → c k = c k' := by
    rintro ⟨B, C⟩ ⟨B', C'⟩ ⟨h, h', e | e⟩
    · obtain rfl : B = B' := e
      obtain ⟨_, _, h3, _, _⟩ := hM.2.2 B C h
      have : (ae (M false B)).NeBot := ae_neBot.2 (univ_ne _ _ h3)
      obtain ⟨a, u, v⟩ := ((hc (B, C) h).2.1.and (hc (B, C') h').2.1).exists
      exact u.symm.trans v
    · obtain rfl : C = C' := e
      obtain ⟨_, _, _, h4, _⟩ := hM.2.2 B C h
      have : (ae (M true C)).NeBot := ae_neBot.2 (univ_ne _ _ h4)
      obtain ⟨b, u, v⟩ := ((hc (B, C) h).2.2.and (hc (B', C) h').2.2).exists
      exact u.symm.trans v
  have hsame : ∀ k k', Relation.ReflTransGen (Step I) k k' → c k = c k' := by
    intro k k' h
    induction h with
    | refl => rfl
    | tail _ h ih => exact ih.trans (hadj _ _ h)
  have h0 : 0 < P {x : DirectedPair | f x.1 ∈ (univ : Set ℝ)} := by simp
  obtain ⟨k0, hk0, _⟩ := reaches P I M hP hI hs hr hx hM f g hf hg hfg univ .univ h0
  refine ⟨c k0, ?_⟩
  have key : ∀ᵐ x ∂P, f x.1 = c k0 := by
    rw [ae_iff]
    by_contra hne
    obtain ⟨k, hk, W, hW, hsub, h1⟩ := reaches P I M hP hI hs hr hx hM f g hf hg hfg {c k0}ᶜ
      (measurableSet_singleton _).compl (pos_iff_ne_zero.2 hne)
    have h2 : c k0 = c k := hsame _ _ (connected I hI hs hr k0 k hk0 hk)
    have h3 := (hc k hk).1
    rw [← h2, ae_iff] at h3
    have h4 : P W ≤ (P.restrict (cellSet I k)) W := by
      have := Measure.le_restrict_apply (μ := P) (cellSet I k) W
      rwa [inter_eq_left.2 fun x hxW => (hsub hxW).2] at this
    have h5 : (P.restrict (cellSet I k)) W = 0 :=
      le_antisymm ((measure_mono fun x hxW => (hsub hxW).1).trans h3.le) zero_le
    exact h1.ne' (le_antisymm (h4.trans h5.le) zero_le)
  filter_upwards [key, hfF] with x a b
  exact b.symm.trans a

end IGBlueprint.Lib.N77_4Second
end
end Second

end N77_4Second

section EdgeAngle

/-! The edge angle of a marked cut: `diskLift` has a limit at every height of the outer edge,
`edgeAngle` is strictly increasing, and the receivers are connected and relatively open.
The proofs are by igx-s3. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

namespace AnnularCut

open Metric

private theorem mem_ring {I : AnnularCut} {w : ℂ} (hw : w ∈ I.openStrip) :
    Complex.exp (w - (I.modulus : ℂ)) ∈ ring I.modulus := by
  have h : ‖Complex.exp (w - (I.modulus : ℂ))‖ = Real.exp (w.re - I.modulus) := by
    rw [Complex.norm_exp]
    simp
  refine ⟨?_, ?_⟩
  · rw [h]
    exact Real.exp_lt_exp.2 (by linarith [hw.1])
  · rw [h]
    exact Real.exp_lt_one_iff.2 (by linarith [hw.2])

private theorem zero_mem_fill (I : AnnularCut) (hI : I.marked) : pt 0 ∈ I.fill := by
  obtain ⟨e, hgen, hstub, -⟩ := hI.2.2.2.2.2.2.2.1
  have hg := hgen I.time
  set f : ℝ → Sph := fun t => if t ≤ 0 then pt 0 else pt (e.η (I.time + Real.log t)) with hf
  have hcont : ContinuousOn f unitInterval := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · subst h0
      have hf0 : f 0 = pt 0 := by simp [hf]
      rw [ContinuousWithinAt, hf0]
      have h1 : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (pt 0)) := by
        have h2 : Tendsto (fun t : ℝ => I.time + Real.log t) (𝓝[>] (0 : ℝ)) atBot :=
          tendsto_atBot_add_const_left _ _ Real.tendsto_log_nhdsGT_zero
        have h3 : Tendsto (fun t : ℝ => pt (e.η (I.time + Real.log t))) (𝓝[>] (0 : ℝ)) (𝓝 (pt 0)) :=
          (OnePoint.continuous_coe.tendsto 0).comp (hg.1.comp h2)
        refine h3.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        simp [hf, not_le.2 (show (0 : ℝ) < s from hs)]
      have h4 : unitInterval ⊆ insert (0 : ℝ) (Ioi 0) := fun s hs => by
        rcases eq_or_lt_of_le hs.1 with h | h
        · exact Or.inl h.symm
        · exact Or.inr h
      refine Tendsto.mono_left ?_ (nhdsWithin_mono _ h4)
      rw [nhdsWithin_insert]
      refine Tendsto.sup ?_ h1
      rw [← hf0]
      exact tendsto_pure_nhds f 0
    · have hlog : ContinuousWithinAt (fun s : ℝ => I.time + Real.log s) (Ioc 0 1) t :=
        (continuousAt_const.add (Real.continuousAt_log h0.ne')).continuousWithinAt
      have hmaps : MapsTo (fun s : ℝ => I.time + Real.log s) (Ioc 0 1) (Iic I.time) :=
        fun s hs => by
          have := Real.log_nonpos hs.1.le hs.2
          show I.time + Real.log s ≤ I.time
          linarith
      have h1 : ContinuousWithinAt (fun s : ℝ => pt (e.η (I.time + Real.log s))) (Ioc 0 1) t :=
        OnePoint.continuous_coe.continuousAt.comp_continuousWithinAt
          (ContinuousWithinAt.comp (hg.2.2.1 _ (hmaps ⟨h0, ht.2⟩)) hlog hmaps)
      have h2 : ContinuousWithinAt f (Ioc 0 1) t :=
        h1.congr (fun s hs => by simp [hf, not_le.2 hs.1]) (by simp [hf, not_le.2 h0])
      refine h2.mono_of_mem_nhdsWithin ?_
      refine mem_nhdsWithin.2 ⟨Ioi 0, isOpen_Ioi, h0, fun s hs => ⟨hs.1, hs.2.2⟩⟩
  have h0 : pt 0 ∈ I.stub.trace := by
    have h : I.stub = Curve.ofFun f := hstub
    rw [h, IGBlueprint.Lib.N30_2Trace.trace_ofFun hcont]
    exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [hf]⟩
  intro hc
  exact (connectedComponentIn_subset _ _ hc) h0

private theorem pole_not_mem_region (I : AnnularCut) (hI : I.marked) : pole ∉ I.outer.region := by
  intro h
  have h1 := connectedComponentIn_subset _ _ h
  refine h1 (Or.inl ?_)
  exact ⟨1, ⟨zero_le_one, le_rfl⟩, hI.1.1⟩

/-- What the edge argument needs from `diskLog`. -/
private theorem diskLog_facts (I : AnnularCut) (hI : I.marked) :
    DifferentiableOn ℂ I.diskLog I.openStrip ∧
    (∀ w ∈ I.openStrip, ‖I.diskLog w‖ < 1 ∧ I.diskLog w ≠ 0) ∧
    (∀ w1 ∈ I.openStrip, ∀ w2 ∈ I.openStrip, I.diskLog w1 = I.diskLog w2 →
      Complex.exp (w1 - (I.modulus : ℂ)) = Complex.exp (w2 - (I.modulus : ℂ))) := by
  have hzero := zero_mem_fill I hI
  have hpole := pole_not_mem_region I hI
  have hgood := hI.1
  have hchart0 : I.outer.diskChart (pt 0) = pt 0 := hgood.2.2.1
  have hchart : Extended I.outer.diskChart disc I.outer.region := hgood.2.2.2.1
  have hmap : Extended I.map (pt '' ring I.modulus) I.region := hI.2.2.2.2.1
  obtain ⟨-, -, hbij, -, hdiff⟩ := hchart.1
  obtain ⟨-, -, hbij', -, hdiff'⟩ := hmap.1
  set g : ℂ → ℂ := localCoord I.outer.diskChart with hgdef
  have hpt : ∀ v ∈ D, pt v ∈ disc := fun v hv => ⟨v, hv, rfl⟩
  have hfin : ∀ x ∈ I.outer.region, pt (value x) = x := by
    intro x hx
    induction x using OnePoint.rec with
    | infty => exact absurd hx hpole
    | coe z => rfl
  have hne : ∀ x ∈ I.outer.region, x ≠ pole := fun x hx h => hpole (h ▸ hx)
  have hgpt : ∀ v ∈ D, pt (g v) = I.outer.diskChart (pt v) := fun v hv =>
    hfin _ (hbij.mapsTo (hpt v hv))
  have hginj : InjOn g D := by
    intro a ha b hb hab
    have h : I.outer.diskChart (pt a) = I.outer.diskChart (pt b) := by
      rw [← hgpt a ha, ← hgpt b hb, hab]
    exact OnePoint.coe_injective (hbij.injOn (hpt a ha) (hpt b hb) h)
  have hgd : DifferentiableOn ℂ g D := fun v hv =>
    (hdiff v (hpt v hv) (hne _ (hbij.mapsTo (hpt v hv)))).differentiableWithinAt
  set x : ℂ → Sph := fun w => I.map (pt (Complex.exp (w - (I.modulus : ℂ)))) with hxdef
  have hxr : ∀ w ∈ I.openStrip, x w ∈ I.region := fun w hw =>
    hbij'.mapsTo ⟨_, mem_ring hw, rfl⟩
  have hsurj : ∀ w ∈ I.openStrip, value (x w) ∈ g '' D := by
    intro w hw
    have h1 := (hxr w hw).1
    obtain ⟨p, ⟨v, hv, rfl⟩, hp⟩ := hbij.surjOn h1
    exact ⟨v, hv, by show value (I.outer.diskChart (pt v)) = value (x w); rw [hp]⟩
  have hlog : ∀ w ∈ I.openStrip, I.diskLog w = Function.invFunOn g D (value (x w)) := by
    intro w hw
    have h1 := (hxr w hw).1
    have hex : ∃ p, p ∈ disc ∧ I.outer.diskChart p = x w := by
      obtain ⟨p, hp, h⟩ := hbij.surjOn h1
      exact ⟨p, hp, h⟩
    have hsp := Classical.epsilon_spec hex
    set p := Classical.epsilon (fun p => p ∈ disc ∧ I.outer.diskChart p = x w) with hpdef
    obtain ⟨v, hv, hvp⟩ := hsp.1
    have h2 : I.diskLog w = v := by
      show value (InverseOn I.outer.diskChart disc (pt (value (x w)))) = v
      rw [hfin _ h1]
      show value p = v
      rw [← hvp]
      rfl
    have h3 : g v = value (x w) := by
      show value (I.outer.diskChart (pt v)) = value (x w)
      rw [hvp, hsp.2]
    rw [h2, ← h3]
    exact (hginj.leftInvOn_invFunOn hv).symm
  have hmem : ∀ w ∈ I.openStrip, I.diskLog w ∈ D ∧ g (I.diskLog w) = value (x w) := by
    intro w hw
    rw [hlog w hw]
    exact ⟨Function.invFunOn_mem (hsurj w hw), Function.invFunOn_eq (hsurj w hw)⟩
  refine ⟨?_, ?_, ?_⟩
  · have hinv := IGBlueprint.Lib.N28_2.differentiableOn_invFunOn_ball hgd hginj
    have hf : DifferentiableOn ℂ (fun w => value (x w)) I.openStrip := by
      intro w hw
      have h1 : DifferentiableAt ℂ (localCoord I.map) (Complex.exp (w - (I.modulus : ℂ))) :=
        hdiff' _ ⟨_, mem_ring hw, rfl⟩ (hne _ (hxr w hw).1)
      have h2 : DifferentiableAt ℂ (fun w => Complex.exp (w - (I.modulus : ℂ))) w :=
        (differentiableAt_id.sub_const _).cexp
      exact (h1.comp w h2).differentiableWithinAt
    exact (hinv.comp hf hsurj).congr hlog
  · intro w hw
    refine ⟨by simpa [D] using (hmem w hw).1, fun h0 => ?_⟩
    have h1 := (hmem w hw).2
    rw [h0] at h1
    have h2 : x w = pt 0 := by
      have h3 : pt (g 0) = pt 0 := by
        rw [hgpt 0 (by simp [D]), hchart0]
      rw [← hfin _ (hxr w hw).1, ← h1]
      exact h3
    exact (hxr w hw).2 (by rw [h2]; exact hzero)
  · intro w1 h1 w2 h2 h
    have h3 : value (x w1) = value (x w2) := by
      rw [← (hmem w1 h1).2, ← (hmem w2 h2).2, h]
    have h4 : x w1 = x w2 := by
      rw [← hfin _ (hxr w1 h1).1, ← hfin _ (hxr w2 h2).1, h3]
    exact OnePoint.coe_injective (hbij'.injOn ⟨_, mem_ring h1, rfl⟩ ⟨_, mem_ring h2, rfl⟩ h4)

private theorem isOpen_openStrip (I : AnnularCut) : IsOpen I.openStrip :=
  isOpen_Ioo.preimage Complex.continuous_re

private theorem edge_neBot (I : AnnularCut) (hm : 0 < I.modulus) (y : ℝ) :
    (𝓝[I.openStrip] ((I.modulus : ℂ) + y * Complex.I)).NeBot := by
  refine mem_closure_iff_nhdsWithin_neBot.1 ?_
  have h : I.openStrip = Complex.re ⁻¹' Ioo 0 I.modulus := rfl
  rw [h, Complex.closure_preimage_re, closure_Ioo hm.ne]
  simpa using hm.le

/-- A holomorphic logarithm of a nonvanishing function on the strip, tending to 0 at `modulus`. -/
private theorem exists_strip_log (I : AnnularCut) (hm : 0 < I.modulus)
    (hd : DifferentiableOn ℂ I.diskLog I.openStrip)
    (hne : ∀ w ∈ I.openStrip, I.diskLog w ≠ 0)
    (h1 : Tendsto I.diskLog (𝓝[I.openStrip] (I.modulus : ℂ)) (𝓝 1)) :
    ∃ ζ : ℂ → ℂ, DifferentiableOn ℂ ζ I.openStrip ∧
      (∀ w ∈ I.openStrip, Complex.exp (ζ w) = I.diskLog w) ∧
      Tendsto ζ (𝓝[I.openStrip] (I.modulus : ℂ)) (𝓝 0) := by
  set m := I.modulus with hmdef
  set c : ℂ := (m : ℂ) / π * Complex.I with hc
  have hmpos : (0 : ℝ) < m / π := div_pos hm Real.pi_pos
  set φ : ℂ → ℂ := fun u => (m : ℂ) / 2 + c * Complex.log ((1 + u) / (1 - u)) with hφ
  set ψ : ℂ → ℂ := fun w => (Complex.exp ((w - (m : ℂ) / 2) / c) - 1) /
    (Complex.exp ((w - (m : ℂ) / 2) / c) + 1) with hψ
  have hc0 : c ≠ 0 := by
    rw [hc]
    exact mul_ne_zero (div_ne_zero (by exact_mod_cast hm.ne') (by exact_mod_cast Real.pi_ne_zero))
      Complex.I_ne_zero
  have hden : ∀ u ∈ ball (0 : ℂ) 1, 1 - u ≠ 0 := fun u hu h => by
    have : u = 1 := (sub_eq_zero.1 h).symm
    simp [this] at hu
  have hre : ∀ u ∈ ball (0 : ℂ) 1, 0 < ((1 + u) / (1 - u)).re := by
    intro u hu
    have hu1 : Complex.normSq u < 1 := by
      rw [Complex.normSq_eq_norm_sq]
      have : ‖u‖ < 1 := by simpa using hu
      nlinarith [norm_nonneg u]
    have hpos : 0 < Complex.normSq (1 - u) := Complex.normSq_pos.2 (hden u hu)
    rw [Complex.div_re, ← add_div]
    refine div_pos ?_ hpos
    rw [Complex.normSq_apply] at hu1
    simp only [Complex.add_re, Complex.one_re, Complex.sub_re, Complex.add_im, Complex.one_im,
      Complex.sub_im]
    nlinarith
  have hcim : ∀ z : ℂ, (c * z).re = -(m / π) * z.im := by
    intro z
    have h : c = ((m / π : ℝ) : ℂ) * Complex.I := by
      rw [hc]
      push_cast
      rfl
    rw [h]
    simp [Complex.mul_re]
  have hφmem : ∀ u ∈ ball (0 : ℂ) 1, φ u ∈ I.openStrip := by
    intro u hu
    have harg : |(Complex.log ((1 + u) / (1 - u))).im| < π / 2 := by
      rw [Complex.log_im]
      exact Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (hre u hu))
    have h : (φ u).re = m / 2 - (m / π) * (Complex.log ((1 + u) / (1 - u))).im := by
      simp only [hφ]
      rw [Complex.add_re, hcim]
      simp
      ring
    have h2 : (m / π) * (π / 2) = m / 2 := by
      have := Real.pi_ne_zero
      field_simp
    obtain ⟨ha, hb⟩ := abs_lt.1 harg
    have h3 := mul_lt_mul_of_pos_left hb hmpos
    have h4 := mul_lt_mul_of_pos_left ha hmpos
    rw [mul_neg] at h4
    refine ⟨?_, ?_⟩
    · show 0 < (φ u).re
      linarith
    · show (φ u).re < m
      linarith
  have hφd : DifferentiableOn ℂ φ (ball 0 1) := by
    intro u hu
    have h1' : DifferentiableAt ℂ (fun u : ℂ => (1 + u) / (1 - u)) u :=
      ((differentiableAt_const 1).add differentiableAt_id).div
        ((differentiableAt_const 1).sub differentiableAt_id) (hden u hu)
    have h2' : DifferentiableAt ℂ φ u :=
      ((h1'.clog (Or.inl (hre u hu))).const_mul c).const_add _
    exact h2'.differentiableWithinAt
  have hψ1 : ∀ w ∈ I.openStrip, Complex.exp ((w - (m : ℂ) / 2) / c) + 1 ≠ 0 ∧
      ψ w ∈ ball (0 : ℂ) 1 ∧ φ (ψ w) = w := by
    intro w hw
    set s : ℂ := (w - (m : ℂ) / 2) / c with hs
    have hsim : |s.im| < π / 2 := by
      have h : w.re - m / 2 = -(m / π) * s.im := by
        rw [← hcim, hs, mul_div_cancel₀ _ hc0]
        simp
      have h2 : (m / π) * (π / 2) = m / 2 := by
        have := Real.pi_ne_zero
        field_simp
      have h3 : (m / π) * |s.im| < (m / π) * (π / 2) := by
        rw [h2, ← abs_of_pos hmpos, ← abs_mul, abs_lt]
        have hw1 : 0 < w.re := hw.1
        have hw2 : w.re < m := hw.2
        constructor <;> linarith
      exact lt_of_mul_lt_mul_left h3 hmpos.le
    have hE : 0 < (Complex.exp s).re := by
      rw [Complex.exp_re]
      exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo (abs_lt.1 hsim))
    have h1' : Complex.exp s + 1 ≠ 0 := fun h => by
      have := congrArg Complex.re h
      simp at this
      linarith
    refine ⟨h1', ?_, ?_⟩
    · rw [mem_ball_zero_iff]
      show ‖(Complex.exp s - 1) / (Complex.exp s + 1)‖ < 1
      rw [norm_div, div_lt_one (norm_pos_iff.2 h1')]
      have h : ‖Complex.exp s - 1‖ ^ 2 < ‖Complex.exp s + 1‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
          Complex.normSq_apply]
        simp only [Complex.add_re, Complex.one_re, Complex.sub_re, Complex.add_im, Complex.one_im,
          Complex.sub_im]
        nlinarith
      exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) h
    · have h2' : (1 + ψ w) / (1 - ψ w) = Complex.exp s := by
        have h3 : ψ w = (Complex.exp s - 1) / (Complex.exp s + 1) := rfl
        have h4 : 1 + ψ w = 2 * Complex.exp s / (Complex.exp s + 1) := by
          rw [h3]
          field_simp
          ring
        have h5 : 1 - ψ w = 2 / (Complex.exp s + 1) := by
          rw [h3]
          field_simp
          ring
        rw [h4, h5]
        field_simp
      have h6 : Complex.log (Complex.exp s) = s := by
        obtain ⟨ha, hb⟩ := abs_lt.1 hsim
        exact Complex.log_exp (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      show (m : ℂ) / 2 + c * Complex.log ((1 + ψ w) / (1 - ψ w)) = w
      rw [h2', h6, hs, mul_div_cancel₀ _ hc0]
      ring
  have hψd : DifferentiableOn ℂ ψ I.openStrip := by
    intro w hw
    have h2' : DifferentiableAt ℂ (fun w : ℂ => Complex.exp ((w - (m : ℂ) / 2) / c)) w :=
      ((differentiableAt_id.sub_const _).div_const c).cexp
    exact ((h2'.sub_const 1).div (h2'.add_const 1) (hψ1 w hw).1).differentiableWithinAt
  set a : ℂ := I.diskLog (φ 0) with ha
  have ha0 : a ≠ 0 := hne _ (hφmem 0 (by simp))
  set h : ℂ → ℂ := fun u => I.diskLog (φ u) / a with hh
  have hhd : DifferentiableOn ℂ h (ball 0 1) := (hd.comp hφd hφmem).div_const a
  obtain ⟨L, hLd, -, hL⟩ := IGBlueprint.Lib.N21_3.exists_log_ball hhd
    (fun u hu => div_ne_zero (hne _ (hφmem u hu)) ha0) (div_self ha0)
  set ζ₀ : ℂ → ℂ := fun w => L (ψ w) + Complex.log a with hζ₀
  have hζ₀d : DifferentiableOn ℂ ζ₀ I.openStrip :=
    (hLd.comp hψd (fun w hw => (hψ1 w hw).2.1)).add_const _
  have hexp : ∀ w ∈ I.openStrip, Complex.exp (ζ₀ w) = I.diskLog w := by
    intro w hw
    simp only [hζ₀]
    rw [Complex.exp_add, hL _ (hψ1 w hw).2.1, Complex.exp_log ha0]
    simp only [hh]
    rw [(hψ1 w hw).2.2, div_mul_cancel₀ _ ha0]
  have hbot : (𝓝[I.openStrip] (m : ℂ)).NeBot := by
    simpa [hmdef] using edge_neBot I hm 0
  have hlog : Tendsto (fun w => Complex.log (I.diskLog w)) (𝓝[I.openStrip] (m : ℂ)) (𝓝 0) := by
    simpa using h1.clog (by simp [Complex.slitPlane])
  -- near `modulus` the two logarithms differ by a constant
  have hsl : ∀ᶠ w in 𝓝[I.openStrip] (m : ℂ), I.diskLog w ∈ Complex.slitPlane :=
    h1.eventually (Complex.isOpen_slitPlane.mem_nhds (by simp [Complex.slitPlane]))
  obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhdsWithin_iff.1 hsl
  set S : Set ℂ := ball (m : ℂ) r ∩ I.openStrip with hS
  have hSo : IsOpen S := isOpen_ball.inter (isOpen_openStrip I)
  have hSc : Convex ℝ S := by
    refine (convex_ball _ _).inter ?_
    exact (convex_Ioo 0 I.modulus).linear_preimage Complex.reLm
  have hSn : S ∈ 𝓝[I.openStrip] (m : ℂ) :=
    Filter.inter_mem (nhdsWithin_le_nhds (ball_mem_nhds _ hr)) self_mem_nhdsWithin
  set d : ℂ → ℂ := fun w => ζ₀ w - Complex.log (I.diskLog w) with hddef
  have hdS : DifferentiableOn ℂ d S :=
    (hζ₀d.mono inter_subset_right).sub
      ((hd.mono inter_subset_right).clog (fun w hw => hrsub hw))
  have hdexp : ∀ w ∈ S, Complex.exp (d w) = 1 := by
    intro w hw
    simp only [hddef]
    rw [Complex.exp_sub, hexp w hw.2, Complex.exp_log (hne w hw.2), div_self (hne w hw.2)]
  have hderiv : ∀ w ∈ S, deriv d w = 0 := by
    intro w hw
    have h2' : HasDerivAt d (deriv d w) w :=
      (hdS.differentiableAt (hSo.mem_nhds hw)).hasDerivAt
    have h3 : (fun z => Complex.exp (d z)) =ᶠ[𝓝 w] fun _ => (1 : ℂ) := by
      filter_upwards [hSo.mem_nhds hw] with z hz using hdexp z hz
    have h4 : Complex.exp (d w) * deriv d w = 0 :=
      (h2'.cexp.congr_of_eventuallyEq h3.symm).unique (hasDerivAt_const w (1 : ℂ))
    exact (mul_eq_zero.1 h4).resolve_left (Complex.exp_ne_zero _)
  obtain ⟨w₀, hw₀⟩ := hbot.nonempty_of_mem hSn
  have hconst : ∀ w ∈ S, d w = d w₀ := fun w hw =>
    hSo.is_const_of_deriv_eq_zero hSc.isPreconnected hdS hderiv hw hw₀
  set k : ℂ := d w₀ with hk
  have hk1 : Complex.exp k = 1 := hdexp w₀ hw₀
  refine ⟨fun w => ζ₀ w - k, hζ₀d.sub_const k, fun w hw => ?_, ?_⟩
  · rw [Complex.exp_sub, hexp w hw, hk1, div_one]
  · refine hlog.congr' ?_
    filter_upwards [hSn] with w hw
    have h2' := hconst w hw
    simp only [hddef] at h2'
    linear_combination -h2'

/-- Reflection at the edge: near every height `edgeAngle` increases strictly and `diskLift` has a
limit within the strip. -/
private theorem edge_local (I : AnnularCut) (hI : I.marked) (y₀ : ℝ) :
    StrictMonoOn I.edgeAngle (Ioo (y₀ - min I.modulus 1) (y₀ + min I.modulus 1)) ∧
      ∀ t ∈ Ioo (y₀ - min I.modulus 1) (y₀ + min I.modulus 1), ∃ L : ℂ,
        Tendsto I.diskLift (𝓝[I.openStrip] ((I.modulus : ℂ) + t * Complex.I)) (𝓝 L) := by
  obtain ⟨hd, hbd, hinj⟩ := diskLog_facts I hI
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hfits : I.fits := hI.2.2.2.2.2.2.2.2
  set m := I.modulus with hmdef
  -- the logarithm chosen by `diskLift`
  have hζ : DifferentiableOn ℂ I.diskLift I.openStrip ∧
      (∀ w ∈ I.openStrip, Complex.exp (I.diskLift w) = I.diskLog w) ∧
      Tendsto I.diskLift (𝓝[I.openStrip] (I.modulus : ℂ)) (𝓝 0) :=
    Classical.epsilon_spec (exists_strip_log I hm hd (fun w hw => (hbd w hw).2) hfits.1)
  obtain ⟨hζd, hζe, -⟩ := hζ
  -- the modulus of `diskLog` tends to 1 on the edge
  have hper : ∀ (w : ℂ) (k : ℤ), I.diskLog (w + k * (2 * π * Complex.I)) = I.diskLog w := by
    intro w k
    have h : Complex.exp (w + k * (2 * π * Complex.I) - (I.modulus : ℂ)) =
        Complex.exp (w - (I.modulus : ℂ)) := by
      rw [show w + k * (2 * π * Complex.I) - (I.modulus : ℂ) =
        (w - (I.modulus : ℂ)) + k * (2 * π * Complex.I) by ring, Complex.exp_add,
        Complex.exp_int_mul_two_pi_mul_I, mul_one]
    simp only [diskLog, logPoint, h]
  have hnorm : ∀ y : ℝ, Tendsto (fun w => ‖I.diskLog w‖)
      (𝓝[I.openStrip] ((m : ℂ) + y * Complex.I)) (𝓝 1) := by
    intro y
    set k : ℤ := ⌊y / (2 * π)⌋ with hk
    set y' : ℝ := y - k * (2 * π) with hy'
    have h2π : (0 : ℝ) < 2 * π := Real.two_pi_pos
    have hy0 : 0 ≤ y' := by
      have h := Int.floor_le (y / (2 * π))
      rw [le_div_iff₀ h2π] at h
      rw [hy', hk]
      linarith
    have hy1 : y' < 2 * π := by
      have h := Int.lt_floor_add_one (y / (2 * π))
      rw [div_lt_iff₀ h2π] at h
      rw [hy', hk]
      linarith
    have h' : Tendsto (fun w => ‖I.diskLog w‖)
        (𝓝[I.openStrip] ((m : ℂ) + y' * Complex.I)) (𝓝 1) := by
      rcases eq_or_lt_of_le hy0 with h0 | h0
      · rw [← h0]
        simpa [hmdef] using hfits.1.norm
      · obtain ⟨a, -, ha⟩ := hfits.2.2 y' ⟨h0, hy1⟩
        have h1 : ‖cis a‖ = 1 := by
          rw [cis, Complex.norm_exp_ofReal_mul_I]
        rw [← h1]
        exact ha.norm
    have hsh : Tendsto (fun w : ℂ => w + (-k : ℤ) * (2 * π * Complex.I))
        (𝓝[I.openStrip] ((m : ℂ) + y * Complex.I))
        (𝓝[I.openStrip] ((m : ℂ) + y' * Complex.I)) := by
      have he : (m : ℂ) + y * Complex.I + (-k : ℤ) * (2 * π * Complex.I) =
          (m : ℂ) + y' * Complex.I := by
        rw [hy']
        push_cast
        ring
      rw [← he]
      refine ContinuousWithinAt.tendsto_nhdsWithin
        (continuous_id.add continuous_const).continuousWithinAt ?_
      intro w hw
      have h : (w + (-k : ℤ) * (2 * π * Complex.I)).re = w.re := by
        simp [Complex.mul_re]
      exact ⟨by rw [h]; exact hw.1, by rw [h]; exact hw.2⟩
    refine (h'.comp hsh).congr fun w => ?_
    simp only [Function.comp_apply, hper]
  -- reflection at each edge point
  set δ : ℝ := min m 1 with hδdef
  have hδ : 0 < δ := lt_min hm one_pos
  have hδm : δ ≤ m := min_le_left _ _
  have hδ1 : δ ≤ 1 := min_le_right _ _
  suffices h : StrictMonoOn I.edgeAngle (Ioo (y₀ - δ) (y₀ + δ)) ∧
      ∀ t ∈ Ioo (y₀ - δ) (y₀ + δ), ∃ L : ℂ,
        Tendsto I.diskLift (𝓝[I.openStrip] ((I.modulus : ℂ) + t * Complex.I)) (𝓝 L) from h
  set τ : ℂ → ℂ := fun z => (m : ℂ) + Complex.I * z with hτ
  set Φ : ℂ → ℂ := fun z => -Complex.I * I.diskLift (τ z) with hΦ
  have hτre : ∀ z, (τ z).re = m - z.im := fun z => by simp [hτ, sub_eq_add_neg]
  have hτim : ∀ z, (τ z).im = z.re := fun z => by simp [hτ]
  have hU : ∀ z ∈ ball (y₀ : ℂ) δ ∩ QuantumZipper.H, τ z ∈ I.openStrip := by
    intro z hz
    have h1 : 0 < z.im := hz.2
    have h2 : z.im < m := by
      have h3 : |z.im| ≤ ‖z - (y₀ : ℂ)‖ := by
        simpa using Complex.abs_im_le_norm (z - (y₀ : ℂ))
      have h4 : ‖z - (y₀ : ℂ)‖ < δ := by simpa [dist_eq_norm] using hz.1
      linarith [le_abs_self z.im]
    refine ⟨?_, ?_⟩
    · show 0 < (τ z).re
      rw [hτre]
      linarith
    · show (τ z).re < I.modulus
      rw [hτre, ← hmdef]
      linarith
  have hΦim : ∀ z, (Φ z).im = -(I.diskLift (τ z)).re := fun z => by simp [hΦ]
  have hre : ∀ w ∈ I.openStrip, (I.diskLift w).re = Real.log ‖I.diskLog w‖ := by
    intro w hw
    rw [← hζe w hw, Complex.norm_exp, Real.log_exp]
  have hτd : Differentiable ℂ τ := (differentiable_id.const_mul Complex.I).const_add _
  have hdiff : DifferentiableOn ℂ Φ (ball (y₀ : ℂ) δ ∩ QuantumZipper.H) :=
    (hζd.comp hτd.differentiableOn hU).const_mul _
  have hpos : ∀ z ∈ ball (y₀ : ℂ) δ ∩ QuantumZipper.H, 0 < (Φ z).im := by
    intro z hz
    have h1 := hbd _ (hU z hz)
    rw [hΦim, hre _ (hU z hz)]
    have := Real.log_neg (norm_pos_iff.2 h1.2) h1.1
    linarith
  have hΦinj : InjOn Φ (ball (y₀ : ℂ) δ ∩ QuantumZipper.H) := by
    intro a ha b hb hab
    have h1 : I.diskLift (τ a) = I.diskLift (τ b) := by
      have h2 : -Complex.I ≠ 0 := neg_ne_zero.2 Complex.I_ne_zero
      exact mul_left_cancel₀ h2 hab
    have h3 : I.diskLog (τ a) = I.diskLog (τ b) := by
      rw [← hζe _ (hU a ha), ← hζe _ (hU b hb), h1]
    have h4 := hinj _ (hU a ha) _ (hU b hb) h3
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h4
    have h5 : Complex.I * (a - b) = n * (2 * π * Complex.I) := by
      have h6 : τ a - (m : ℂ) - (τ b - (m : ℂ)) = Complex.I * (a - b) := by
        simp only [hτ]
        ring
      rw [← h6, hn]
      ring
    have h7 : a - b = n * (2 * π) := by
      refine mul_left_cancel₀ Complex.I_ne_zero ?_
      rw [h5]
      ring
    have h8 : ‖a - b‖ < 2 := by
      have h9 : ‖a - (y₀ : ℂ)‖ < δ := by simpa [dist_eq_norm] using ha.1
      have h10 : ‖b - (y₀ : ℂ)‖ < δ := by simpa [dist_eq_norm] using hb.1
      have h11 := norm_sub_le (a - (y₀ : ℂ)) (b - (y₀ : ℂ))
      rw [sub_sub_sub_cancel_right] at h11
      linarith
    have h12 : n = 0 := by
      by_contra hn0
      have h13 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
      have h14 : ‖a - b‖ = |(n : ℝ)| * (2 * π) := by
        rw [h7]
        simp [abs_of_pos Real.pi_pos]
      nlinarith [Real.pi_gt_three]
    rw [h12] at h7
    exact sub_eq_zero.1 (by simpa using h7)
  have hlim : ∀ t ∈ Ioo (y₀ - δ) (y₀ + δ),
      Tendsto (fun z => (Φ z).im) (𝓝[QuantumZipper.H ∩ ball (y₀ : ℂ) δ] (t : ℂ)) (𝓝 0) := by
    intro t _
    have h1 : Tendsto τ (𝓝[QuantumZipper.H ∩ ball (y₀ : ℂ) δ] (t : ℂ))
        (𝓝[I.openStrip] ((m : ℂ) + t * Complex.I)) := by
      have h2 : τ (t : ℂ) = (m : ℂ) + t * Complex.I := by
        simp only [hτ]
        ring
      rw [← h2]
      refine ContinuousWithinAt.tendsto_nhdsWithin hτd.continuous.continuousWithinAt ?_
      exact fun z hz => hU z ⟨hz.2, hz.1⟩
    have h3 := ((hnorm t).comp h1).log one_ne_zero
    rw [Real.log_one] at h3
    have h4 := h3.neg
    rw [neg_zero] at h4
    refine h4.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [hΦim, hre _ (hU z ⟨hz.2, hz.1⟩)] <;> rfl
  have hlim' : ∀ t ∈ Ioo (y₀ - δ) (y₀ + δ),
      Tendsto (fun z => (Φ z).im) (𝓝[QuantumZipper.H] (t : ℂ)) (𝓝 0) := by
    intro t ht
    have h1 : ball (y₀ : ℂ) δ ∈ 𝓝 (t : ℂ) := by
      refine isOpen_ball.mem_nhds ?_
      rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_lt]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h2 := hlim t ht
    rwa [nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds h1)] at h2
  obtain ⟨g, hgd, hgeq, hgreal, -, hginj⟩ :=
    IGBlueprint.Lib.N27_4.exists_schwarz_inj_extension_of_im_zero hδ hdiff hpos hΦinj hlim'
  have hball : ∀ t ∈ Ioo (y₀ - δ) (y₀ + δ), (t : ℂ) ∈ ball (y₀ : ℂ) δ := by
    intro t ht
    rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hgat : ∀ t ∈ Ioo (y₀ - δ) (y₀ + δ), DifferentiableAt ℂ g (t : ℂ) := fun t ht =>
    hgd.differentiableAt (isOpen_ball.mem_nhds (hball t ht))
  set e : ℝ → ℝ := fun t => (g (t : ℂ)).re with he
  have hed : ∀ t ∈ Ioo (y₀ - δ) (y₀ + δ), HasDerivAt e (deriv g (t : ℂ)).re t := fun t ht =>
    (hgat t ht).hasDerivAt.real_of_complex
  have hder : ∀ t ∈ Ioo (y₀ - δ) (y₀ + δ), 0 ≤ (deriv g (t : ℂ)).re := by
    intro t ht
    set v : ℝ → ℝ := fun s => (g ((t : ℂ) + s * Complex.I)).im with hv
    have h1 : HasDerivAt (fun s : ℝ => (t : ℂ) + s * Complex.I) Complex.I 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I).const_add (t : ℂ)
    have h2 : HasDerivAt g (deriv g (t : ℂ)) ((t : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) := by
      simpa using (hgat t ht).hasDerivAt
    have h3 : HasDerivAt v (deriv g (t : ℂ) * Complex.I).im 0 :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (h2.comp (0 : ℝ) h1)
    have h4 : (deriv g (t : ℂ) * Complex.I).im = (deriv g (t : ℂ)).re := by simp
    rw [h4] at h3
    have h5 := h3.tendsto_slope_zero_right
    refine ge_of_tendsto h5 ?_
    have h6 : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), (t : ℂ) + s * Complex.I ∈ ball (y₀ : ℂ) δ := by
      refine nhdsWithin_le_nhds (h1.continuousAt.preimage_mem_nhds ?_)
      simpa using isOpen_ball.mem_nhds (hball t ht)
    filter_upwards [h6, self_mem_nhdsWithin] with s hs hs0
    have hs' : (0 : ℝ) < s := hs0
    have h7 : (t : ℂ) + s * Complex.I ∈ ball (y₀ : ℂ) δ ∩ QuantumZipper.H :=
      ⟨hs, show 0 < ((t : ℂ) + s * Complex.I).im by simpa using hs'⟩
    have h8 : 0 < v s := by
      show 0 < (g ((t : ℂ) + s * Complex.I)).im
      rw [hgeq h7]
      exact hpos _ h7
    have h9 : v 0 = 0 := by
      show (g ((t : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)).im = 0
      simpa using hgreal (t : ℂ) (hball t ht) (by simp)
    show 0 ≤ s⁻¹ • (v (0 + s) - v 0)
    rw [zero_add, h9, sub_zero, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 hs'.le) h8.le
  have hemono : MonotoneOn e (Ioo (y₀ - δ) (y₀ + δ)) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioo _ _)
      (fun t ht => (hed t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hed t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => hder t (interior_subset ht))
  have heinj : InjOn e (Ioo (y₀ - δ) (y₀ + δ)) := by
    intro a ha b hb hab
    have h1 : g (a : ℂ) = g (b : ℂ) := by
      refine Complex.ext hab ?_
      rw [hgreal _ (hball a ha) (by simp), hgreal _ (hball b hb) (by simp)]
    exact_mod_cast hginj (hball a ha) (hball b hb) h1
  have hesm : StrictMonoOn e (Ioo (y₀ - δ) (y₀ + δ)) := fun a ha b hb hab =>
    lt_of_le_of_ne (hemono ha hb hab.le) fun h => hab.ne (heinj ha hb h)
  -- the limit of `diskLift` on the edge
  have hedge : ∀ t ∈ Ioo (y₀ - δ) (y₀ + δ), Tendsto I.diskLift (𝓝[I.openStrip] ((I.modulus : ℂ) +
      t * Complex.I))
        (𝓝 (Complex.I * g (t : ℂ))) := by
      intro t ht
      set κ : ℂ → ℂ := fun w => -Complex.I * (w - (m : ℂ)) with hκ
      have hκt : κ ((m : ℂ) + t * Complex.I) = (t : ℂ) := by
        simp only [hκ]
        linear_combination -(t : ℂ) * Complex.I_mul_I
      have hτκ : ∀ w, τ (κ w) = w := fun w => by
        simp only [hτ, hκ]
        linear_combination -(w - (m : ℂ)) * Complex.I_mul_I
      have hκc : Continuous κ := continuous_const.mul (continuous_id.sub continuous_const)
      have h2 : Tendsto (fun w => Complex.I * g (κ w))
          (𝓝[I.openStrip] ((m : ℂ) + t * Complex.I)) (𝓝 (Complex.I * g (t : ℂ))) := by
        have h3 : Tendsto κ (𝓝[I.openStrip] ((m : ℂ) + t * Complex.I)) (𝓝 (t : ℂ)) := by
          have h := (hκc.tendsto ((m : ℂ) + t * Complex.I)).mono_left
            (nhdsWithin_le_nhds (s := I.openStrip))
          rwa [hκt] at h
        exact ((hgat t ht).continuousAt.tendsto.comp h3).const_mul _
      refine h2.congr' ?_
      have h4 : ∀ᶠ w in 𝓝[I.openStrip] ((m : ℂ) + t * Complex.I), κ w ∈ ball (y₀ : ℂ) δ := by
        refine nhdsWithin_le_nhds (hκc.continuousAt.preimage_mem_nhds ?_)
        rw [hκt]
        exact isOpen_ball.mem_nhds (hball t ht)
      filter_upwards [h4, self_mem_nhdsWithin] with w hw hws
      have h5 : κ w ∈ ball (y₀ : ℂ) δ ∩ QuantumZipper.H := by
        refine ⟨hw, ?_⟩
        have h6 : (κ w).im = m - w.re := by simp [hκ]
        show 0 < (κ w).im
        rw [h6]
        have h7 : w.re < m := hws.2
        linarith
      rw [hgeq h5]
      simp only [hΦ, hτκ]
      linear_combination -(I.diskLift w) * Complex.I_mul_I
  -- `edgeAngle` is `e`
  have heq : ∀ t ∈ Ioo (y₀ - δ) (y₀ + δ), I.edgeAngle t = e t := by
    intro t ht
    have hbot := edge_neBot I hm t
    have h1 := hedge t ht
    show (limUnder (𝓝[I.openStrip] ((I.modulus : ℂ) + t * Complex.I)) I.diskLift).im = e t
    rw [h1.limUnder_eq]
    simp [he]
  refine ⟨fun a ha b hb hab => ?_, fun t ht => ⟨_, hedge t ht⟩⟩
  rw [heq a ha, heq b hb]
  exact hesm ha hb hab

theorem exists_edge_limit (I : AnnularCut) (hI : I.marked) (y : ℝ) : ∃ L : ℂ,
    Tendsto I.diskLift (𝓝[I.openStrip] ((I.modulus : ℂ) + y * Complex.I)) (𝓝 L) := by
  have hδ : 0 < min I.modulus 1 := lt_min hI.2.2.2.1 one_pos
  exact (edge_local I hI y).2 y ⟨by linarith, by linarith⟩

theorem edgeAngle_mono (I : AnnularCut) (hI : I.marked) : StrictMono I.edgeAngle := by
  set δ : ℝ := min I.modulus 1 with hδdef
  have hδ : 0 < δ := lt_min hI.2.2.2.1 one_pos
  have hlocal : ∀ y₀ : ℝ, StrictMonoOn I.edgeAngle (Ioo (y₀ - δ) (y₀ + δ)) := fun y₀ =>
    (edge_local I hI y₀).1
  intro a b hab
  obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / δ)
  have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (div_nonneg (by linarith) hδ.le) hn
  set s : ℝ := (b - a) / n with hs
  have hs0 : 0 < s := div_pos (by linarith) hn0
  have hsδ : s < δ := by
    rw [hs, div_lt_iff₀ hn0]
    rw [div_lt_iff₀ hδ] at hn
    linarith
  have hstep : ∀ x : ℝ, I.edgeAngle x < I.edgeAngle (x + s) := fun x =>
    hlocal x ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hmono : StrictMono (fun k : ℕ => I.edgeAngle (a + k * s)) := by
    refine strictMono_nat_of_lt_succ fun k => ?_
    have h : a + ((k + 1 : ℕ) : ℝ) * s = (a + k * s) + s := by
      push_cast
      ring
    simp only [h]
    exact hstep _
  have hn1 : 0 < n := by exact_mod_cast hn0
  have h := hmono hn1
  have h2 : a + (n : ℝ) * s = b := by
    rw [hs, mul_div_cancel₀ _ hn0.ne']
    ring
  simpa [h2] using h

theorem edgeAngle_continuous (I : AnnularCut) (hI : I.marked) : Continuous I.edgeAngle := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  set line : ℝ → ℂ := fun y => (I.modulus : ℂ) + y * Complex.I with hline
  have hlc : Continuous line :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hsub : range line ⊆ closure I.openStrip := by
    rintro w ⟨y, rfl⟩
    have h : I.openStrip = Complex.re ⁻¹' Ioo 0 I.modulus := rfl
    rw [h, Complex.closure_preimage_re, closure_Ioo hm.ne]
    simp [hline, hm.le]
  have hlim : ∀ w ∈ range line, ∃ L : ℂ, Tendsto I.diskLift (𝓝[I.openStrip] w) (𝓝 L) := by
    rintro w ⟨y, rfl⟩
    exact exists_edge_limit I hI y
  exact Complex.continuous_im.comp
    ((continuousOn_extendFrom hsub hlim).comp_continuous hlc (fun y => mem_range_self y))

theorem receive_connected (I : AnnularCut) (hI : I.marked) (s : Bool) :
    IsPreconnected (I.receive s) := by
  set J : Set ℝ := {y | I.edgeAngle y - fullTurn * I.outer.offsets s ∈ I.outer.receivers s} with hJ
  have h : I.receive s = (fun y : ℝ => pt ((I.modulus : ℂ) + y * Complex.I)) '' J := by
    ext z
    constructor
    · rintro ⟨⟨w, hw, rfl⟩, hz⟩
      have hw' : (I.modulus : ℂ) + w.im * Complex.I = w := by
        have h1 : w.re = I.modulus := hw
        rw [← h1]
        exact Complex.re_add_im w
      exact ⟨w.im, hz, by simp only [hw']⟩
    · rintro ⟨y, hy, rfl⟩
      refine ⟨⟨_, by simp, rfl⟩, ?_⟩
      have h1 : (value (pt ((I.modulus : ℂ) + y * Complex.I))).im = y := by
        show ((I.modulus : ℂ) + y * Complex.I).im = y
        simp
      rw [h1]
      exact hy
  rw [h]
  have hmono : Monotone (fun y => I.edgeAngle y - fullTurn * I.outer.offsets s) := fun a b hab =>
    sub_le_sub_right ((edgeAngle_mono I hI).monotone hab) _
  have hJc : J.OrdConnected := (ordConnected_Ioo : (I.outer.receivers
      s).OrdConnected).preimage_mono hmono
  exact hJc.isPreconnected.image _ (OnePoint.continuous_coe.comp
    (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))).continuousOn

theorem receive_relOpen (I : AnnularCut) (hI : I.marked) (s : Bool) :
    ∃ O : Region, IsOpen O ∧ I.receive s = O ∩ I.oneEdge := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hcont : Continuous I.edgeAngle := edgeAngle_continuous I hI
  set J : Set ℝ := {y | I.edgeAngle y - fullTurn * I.outer.offsets s ∈ I.outer.receivers s} with hJ
  have hJo : IsOpen J :=
    (isOpen_Ioo : IsOpen (I.outer.receivers s)).preimage (hcont.sub continuous_const)
  refine ⟨pt '' (Complex.im ⁻¹' J),
    OnePoint.isOpenEmbedding_coe.isOpenMap _ (hJo.preimage Complex.continuous_im), ?_⟩
  ext z
  constructor
  · rintro ⟨⟨w, hw, rfl⟩, hz⟩
    exact ⟨⟨w, hz, rfl⟩, ⟨w, hw, rfl⟩⟩
  · rintro ⟨⟨w, hw, rfl⟩, ⟨w', hw', h⟩⟩
    exact ⟨⟨w', hw', h⟩, hw⟩

end AnnularCut

end IGBlueprint

end
end EdgeAngle

section Trim

/-! Node 78.2: a ribbon in the strip is exhausted by ribbons whose inner disks stay away from the part of the far
edge outside the receiver, and whose flanks lie on the base and the receiver. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open IGBlueprint IGBlueprint.AnnularCut

namespace IGBlueprint.Lib.N78_2Trim

/-- A bounded part of the plane at distance more than `1/(n+1)` from `K`. -/
def coreSet (K : Set ℂ) (n : ℕ) : Region :=
  pt '' (ball (0 : ℂ) (n + 1) ∩ (cthickening (1 / ((n : ℝ) + 1)) K)ᶜ)

theorem isOpen_coreSet (K : Set ℂ) (n : ℕ) : IsOpen (coreSet K n) :=
  OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_ball.inter isClosed_cthickening.isOpen_compl)

theorem coreSet_mono (K : Set ℂ) {n m : ℕ} (h : n ≤ m) : coreSet K n ⊆ coreSet K m := by
  apply image_mono
  refine inter_subset_inter (ball_subset_ball (by gcongr)) (compl_subset_compl.2 (cthickening_mono ?_ _))
  gcongr

theorem closure_coreSet (K : Set ℂ) (n : ℕ) :
    closure (coreSet K n) ⊆ pt '' (closedBall (0 : ℂ) (n + 1) ∩ (thickening (1 / ((n : ℝ) + 1)) K)ᶜ) := by
  apply closure_minimal
  · apply image_mono
    exact inter_subset_inter ball_subset_closedBall (compl_subset_compl.2 (thickening_subset_cthickening _ _))
  · exact (((isCompact_closedBall _ _).inter_right isOpen_thickening.isClosed_compl).image
      OnePoint.continuous_coe).isClosed

theorem exists_coreSet {K : Set ℂ} (hK : IsClosed K) {T : Set Sph} (hT : IsCompact T)
    (h : ∀ x ∈ T, ∃ z, x = pt z ∧ z ∉ K) : ∃ n0 : ℕ, ∀ n, n0 ≤ n → T ⊆ coreSet K n := by
  have hr : T ⊆ range ((↑) : ℂ → OnePoint ℂ) := fun x hx => by
    obtain ⟨z, hz, -⟩ := h x hx
    exact ⟨z, hz.symm⟩
  have hT' : IsCompact (((↑) : ℂ → OnePoint ℂ) ⁻¹' T) :=
    OnePoint.isOpenEmbedding_coe.isInducing.isCompact_preimage' hT hr
  have hd : Disjoint (((↑) : ℂ → OnePoint ℂ) ⁻¹' T) K := by
    refine disjoint_left.2 fun z hz hzK => ?_
    obtain ⟨w, hw, hwK⟩ := h _ hz
    obtain rfl : z = w := OnePoint.coe_injective hw
    exact hwK hzK
  obtain ⟨δ, hδ, hdis⟩ := hd.exists_cthickenings hT' hK
  obtain ⟨r, hr'⟩ := hT'.isBounded.subset_ball (0 : ℂ)
  obtain ⟨n0, hn0⟩ := exists_nat_gt (max r (1 / δ))
  refine ⟨n0, fun n hn x hx => ?_⟩
  obtain ⟨z, rfl⟩ := hr hx
  have hn' : (n0 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨z, ⟨?_, fun hz => ?_⟩, rfl⟩
  · refine ball_subset_ball ?_ (hr' hx)
    linarith [le_max_left r (1 / δ)]
  · have h1 : 1 / δ < (n : ℝ) + 1 := by linarith [le_max_right r (1 / δ)]
    have h2 : 1 / ((n : ℝ) + 1) ≤ δ := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_lt_iff₀ hδ] at h1
      linarith
    exact disjoint_left.1 hdis (self_subset_cthickening (((↑) : ℂ → OnePoint ℂ) ⁻¹' T) hx)
      (cthickening_mono h2 _ hz)

variable (I : AnnularCut) (s : Bool)

/-- The closure of the part of the far edge outside the receiver, seen in the plane. -/
def gapSet : Set ℂ := pt ⁻¹' closure (I.oneEdge \ I.receive s)

theorem isClosed_gapSet : IsClosed (gapSet I s) :=
  isClosed_closure.preimage OnePoint.continuous_coe

/-- `Z` with its inner disk cut down to `coreSet` and its flanks cut to the base and the receiver. -/
def trimmed (Z : Ribbon) (n : ℕ) : Ribbon :=
  { Z with inner := Z.inner ∩ coreSet (gapSet I s) n, endFlanks := Z.endFlanks ∩ (I.base ∪ I.receive s) }

theorem not_gap_of_not_oneEdge {z : ℂ} (h : pt z ∉ I.oneEdge) : z ∉ gapSet I s := by
  intro hz
  have hc : IsClosed (I.oneEdge ∪ {pole}) := by
    have e : (I.oneEdge ∪ {pole})ᶜ = pt '' {w : ℂ | w.re ≠ I.modulus} := by
      ext x
      induction x using OnePoint.rec with
      | infty =>
        constructor
        · intro hx
          exact absurd (Or.inr rfl) hx
        · rintro ⟨w, -, hw⟩
          exact absurd hw (OnePoint.coe_ne_infty w)
      | coe a =>
        constructor
        · intro hx
          exact ⟨a, fun ha => hx (Or.inl ⟨a, ha, rfl⟩), rfl⟩
        · rintro ⟨w, hw, hwa⟩ (⟨v, hv, hva⟩ | hp)
          · have e1 : w = a := OnePoint.coe_injective hwa
            have e2 : v = a := OnePoint.coe_injective hva
            subst e1 e2
            exact hw hv
          · exact OnePoint.coe_ne_infty a hp
    refine isOpen_compl_iff.1 ?_
    rw [e]
    exact OnePoint.isOpenEmbedding_coe.isOpenMap _
      (isOpen_ne.preimage Complex.continuous_re)
  rcases closure_minimal (sdiff_subset.trans subset_union_left) hc hz with h1 | h1
  · exact h h1
  · exact OnePoint.coe_ne_infty z h1

theorem not_gap_of_receive (hrel : ∃ O : Region, IsOpen O ∧ I.receive s = O ∩ I.oneEdge) {z : ℂ}
    (h : pt z ∈ I.receive s) : z ∉ gapSet I s := by
  intro hz
  obtain ⟨O, hO, e⟩ := hrel
  have h1 : pt z ∈ O := by
    rw [e] at h
    exact h.1
  obtain ⟨x, hxO, hx1, hx2⟩ := mem_closure_iff.1 hz O hO h1
  exact hx2 (by rw [e]; exact ⟨hxO, hx1⟩)

theorem not_oneEdge_of_lt {A : Curve} (h : A.firstTime I.oneEdge = 1) {t : ℝ} (ht : t ∈ unitInterval)
    (ht1 : t < 1) : A.run t ∉ I.oneEdge := by
  intro hA
  have hb : BddBelow (insert (1 : ℝ) {t ∈ unitInterval | A.run t ∈ I.oneEdge}) := by
    refine ⟨0, fun x hx => ?_⟩
    rcases hx with rfl | hx
    · exact zero_le_one
    · exact hx.1.1
  have : A.firstTime I.oneEdge ≤ t := csInf_le hb (mem_insert_of_mem _ ⟨ht, hA⟩)
  linarith

/-- A landing curve of `Z` stays in one of the sets `coreSet`. -/
theorem trace_core (hrel : ∃ O : Region, IsOpen O ∧ I.receive s = O ∩ I.oneEdge) (Z : Ribbon) (hZ : Z.valid)
    (hflank : Z.endFlanks ⊆ I.base ∪ I.oneEdge) (hsub : Z.outer ⊆ I.strip) (A : Curve)
    (hstart : A.start = Z.entry) (htrace : A.openTrace ⊆ Z.inner ∪ Z.endFlanks)
    (hA : trueLanding I.oneEdge (I.receive s) A) :
    ∃ n0 : ℕ, ∀ n, n0 ≤ n → A.trace ⊆ coreSet (gapSet I s) n := by
  have hcl : ∀ x : Sph, x ∈ Z.outer ∨ x ∈ Z.endFlanks → x ∉ I.oneEdge →
      ∃ z, x = pt z ∧ z ∉ gapSet I s := by
    intro x hx hxe
    have : ∃ z, x = pt z := by
      rcases hx with hx | hx
      · obtain ⟨z, -, hz⟩ := hsub hx
        exact ⟨z, hz.symm⟩
      · rcases hflank hx with ⟨z, -, hz⟩ | ⟨z, -, hz⟩ <;> exact ⟨z, hz.symm⟩
    obtain ⟨z, rfl⟩ := this
    exact ⟨z, rfl, not_gap_of_not_oneEdge I s hxe⟩
  have hcore : ∀ x ∈ closure Z.inner, x ∈ Z.outer ∨ x ∈ Z.endFlanks := by
    intro x hx
    by_cases h : x ∈ Z.endFlanks
    · exact Or.inr h
    · exact Or.inl (hZ.2.2.1 ⟨hx, h⟩)
  have hentry : Z.entry ∈ closure Z.inner := by
    obtain ⟨-, -, -, -, -, hms, -, hmo⟩ := hZ
    have h0 : (0 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
      rw [closure_Ioo zero_ne_one]
      exact left_mem_Icc.2 zero_le_one
    have := map_mem_closure (N17_2Window.continuous_run Z.model) h0
      (fun t ht => hmo ⟨t, ht, rfl⟩ : MapsTo Z.model.run (Ioo 0 1) Z.inner)
    exact hms ▸ this
  refine exists_coreSet (isClosed_gapSet I s)
    (isCompact_Icc.image (N17_2Window.continuous_run A)) ?_
  rintro x ⟨t, ht, rfl⟩
  rcases eq_or_lt_of_le ht.2 with h1 | h1
  · have hf : A.run t ∈ I.receive s := by
      rw [h1]
      exact hA.1
    obtain ⟨z, -, hz⟩ := hf.1
    refine ⟨z, hz.symm, not_gap_of_receive I s hrel ?_⟩
    rw [hz]
    exact hf
  · have hne := not_oneEdge_of_lt I hA.2.2 ht h1
    refine hcl _ ?_ hne
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · have e : A.run t = Z.entry := by
        rw [← h0]
        exact hstart
      rw [e]
      exact hcore _ hentry
    · rcases htrace ⟨t, ⟨h0, h1⟩, rfl⟩ with h | h
      · exact hcore _ (subset_closure h)
      · exact Or.inr h

theorem sBall_sub_of_open {O : Set Sph} (hO : IsOpen O) {y : Sph} (hy : y ∈ O) : ∃ δ > 0, sBall y δ ⊆ O := by
  letI := CurveBorel.sphMetric
  obtain ⟨δ, hδ, h⟩ := Metric.isOpen_iff.1 hO y hy
  refine ⟨δ, hδ, fun z hz => h ?_⟩
  rw [Metric.mem_ball, dist_comm]
  exact lt_of_le_of_lt (CurveBorel.dist_le_sdist y z) hz

/-- The exhaustion: all but the flank clause of `ribbonFull`, and the landing events. -/
theorem exists_trim (hrel : ∃ O : Region, IsOpen O ∧ I.receive s = O ∩ I.oneEdge) (Z : Ribbon) (hZ : Z.valid)
    (hopen : IsOpen Z.inner) (hflank : Z.endFlanks ⊆ I.base ∪ I.oneEdge)
    (hm : trueLanding I.oneEdge (I.receive s) Z.model) (hsub : Z.outer ⊆ I.strip) :
    ∃ N : ℕ → Ribbon,
      (∀ n, (N n).valid ∧ IsOpen (N n).inner ∧ (N n).inner ⊆ Z.inner ∧ (N n).outer = Z.outer ∧
        (N n).chart = Z.chart ∧ (N n).entry = Z.entry ∧ (N n).exit = Z.exit ∧ (N n).model = Z.model ∧
        (N n).endFlanks ⊆ Z.endFlanks ∧ (N n).endFlanks ⊆ I.base ∪ I.receive s) ∧
      (∀ n, (∀ᶠ u in 𝓝[half] (pt 0) ⊔ 𝓝[half] pole, Z.chart u ∈ Z.inner) →
        ∀ᶠ u in 𝓝[half] (pt 0) ⊔ 𝓝[half] pole, Z.chart u ∈ (N n).inner) ∧
      (∀ n (R : Region) (ε : ℝ), 0 < ε →
        (∀ᶠ t in 𝓝[>] (0 : ℝ), connectedComponentIn (sBall Z.entry ε \ R) (Z.model.run t) ⊆ Z.inner) →
        (∀ᶠ t in 𝓝[<] (1 : ℝ), connectedComponentIn (sBall Z.exit ε \ R) (Z.model.run t) ⊆ Z.inner) →
        ∃ δ > 0,
          (∀ᶠ t in 𝓝[>] (0 : ℝ), connectedComponentIn (sBall Z.entry δ \ R) (Z.model.run t) ⊆ (N n).inner) ∧
          (∀ᶠ t in 𝓝[<] (1 : ℝ), connectedComponentIn (sBall Z.exit δ \ R) (Z.model.run t) ⊆ (N n).inner)) ∧
      (∀ A : Curve, A.start = Z.entry → A.openTrace ⊆ Z.inner ∪ Z.endFlanks →
        trueLanding I.oneEdge (I.receive s) A → ∃ n, A.openTrace ⊆ (N n).inner ∪ (N n).endFlanks) := by
  have hv := hZ
  obtain ⟨hc, hio, hcl, hfr, hms, hmst, hmf, hmo⟩ := hv
  obtain ⟨n0, hn0⟩ := trace_core I s hrel Z hZ hflank hsub Z.model hmst (hmo.trans subset_union_left) hm
  have htr : ∀ n, Z.model.trace ⊆ coreSet (gapSet I s) (n0 + n) := fun n => hn0 _ (Nat.le_add_right _ _)
  have hen : ∀ n, Z.entry ∈ coreSet (gapSet I s) (n0 + n) := fun n =>
    htr n ⟨0, ⟨le_rfl, zero_le_one⟩, hmst⟩
  have hex : ∀ n, Z.exit ∈ coreSet (gapSet I s) (n0 + n) := fun n =>
    htr n ⟨1, ⟨zero_le_one, le_rfl⟩, hmf⟩
  refine ⟨fun n => trimmed I s Z (n0 + n), fun n => ?_, fun n hev => ?_, fun n R ε hε h0 h1 => ?_,
    fun A hstart htrace hA => ?_⟩
  · refine ⟨⟨hc, inter_subset_left.trans hio, ?_, inter_subset_left.trans hfr, hms, hmst, hmf, ?_⟩,
      hopen.inter (isOpen_coreSet _ _), inter_subset_left, rfl, rfl, rfl, rfl, rfl, inter_subset_left,
      inter_subset_right⟩
    · rintro x ⟨hx, hxf⟩
      by_cases h : x ∈ Z.endFlanks
      · exfalso
        obtain ⟨z, hz, rfl⟩ := closure_coreSet _ _ (closure_mono inter_subset_right hx)
        rcases hflank h with hb | he
        · exact hxf ⟨h, Or.inl hb⟩
        · by_cases hr : pt z ∈ I.receive s
          · exact hxf ⟨h, Or.inr hr⟩
          · exact hz.2 (self_subset_thickening (by positivity) _ (subset_closure ⟨he, hr⟩))
      · exact hcl ⟨closure_mono inter_subset_left hx, h⟩
    · rintro x ⟨t, ht, rfl⟩
      exact ⟨hmo ⟨t, ht, rfl⟩, htr n ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩⟩
  · have hchart : ContinuousOn Z.chart (closure half) := hc.1.2
    have key : ∀ p : Sph, p ∈ closure half → Z.chart p ∈ coreSet (gapSet I s) (n0 + n) →
        ∀ᶠ u in 𝓝[half] p, Z.chart u ∈ coreSet (gapSet I s) (n0 + n) := fun p hp h =>
      ((hchart p hp).mono subset_closure).eventually_mem ((isOpen_coreSet _ _).mem_nhds h)
    have a := key _ N17_2Chart.pt_zero_mem (hc.2.1.symm ▸ hen n)
    have b := key _ N17_2Chart.pole_mem (hc.2.2.symm ▸ hex n)
    exact hev.and (eventually_sup.2 ⟨a, b⟩)
  · obtain ⟨a, ha, ha'⟩ := sBall_sub_of_open (isOpen_coreSet _ _) (hen n)
    obtain ⟨b, hb, hb'⟩ := sBall_sub_of_open (isOpen_coreSet _ _) (hex n)
    have key : ∀ (p : Sph) (c δ : ℝ) (x : Sph), δ ≤ ε → δ ≤ c →
        sBall p c ⊆ coreSet (gapSet I s) (n0 + n) → connectedComponentIn (sBall p ε \ R) x ⊆ Z.inner →
        connectedComponentIn (sBall p δ \ R) x ⊆ Z.inner ∩ coreSet (gapSet I s) (n0 + n) := by
      intro p c δ x hδε hδc hsubp h
      refine subset_inter ((connectedComponentIn_mono x ?_).trans h)
        ((connectedComponentIn_subset _ _).trans (sdiff_subset.trans (fun y hy => hsubp ?_)))
      · exact sdiff_subset_sdiff_left fun y hy => lt_of_lt_of_le hy hδε
      · exact lt_of_lt_of_le hy hδc
    refine ⟨min ε (min a b), lt_min hε (lt_min ha hb), h0.mono fun t ht => ?_, h1.mono fun t ht => ?_⟩
    · exact key _ a _ _ (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _)) ha' ht
    · exact key _ b _ _ (min_le_left _ _) ((min_le_right _ _).trans (min_le_right _ _)) hb' ht
  · obtain ⟨n1, hn1⟩ := trace_core I s hrel Z hZ hflank hsub A hstart htrace hA
    refine ⟨n1, ?_⟩
    rintro x ⟨t, ht, rfl⟩
    have htI : t ∈ unitInterval := ⟨ht.1.le, ht.2.le⟩
    rcases htrace ⟨t, ht, rfl⟩ with h | h
    · exact Or.inl ⟨h, hn1 _ (Nat.le_add_left _ _) ⟨t, htI, rfl⟩⟩
    · rcases hflank h with hb | he
      · exact Or.inr ⟨h, Or.inl hb⟩
      · exact absurd he (not_oneEdge_of_lt I hA.2.2 htI ht.2)

end IGBlueprint.Lib.N78_2Trim

end
end Trim

section Root

-- module text of igx-s3 (board2/s3/clock/Lands.lean 4cb2a2a35d54), inlined until it is pushed
section QL

/-! 78.2: the landing event is measurable. The end flanks may be any subset of two lines. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.QLands
open IGBlueprint

local instance : BorelSpace Sph := ⟨rfl⟩
local instance : MetricSpace Sph := IGBlueprint.Lib.CurveBorel.sphMetric

theorem continuous_run' (A : Curve) : Continuous A.run := by
  have e : A.run = IccExtend zero_le_one (fun u : unitInterval => A.rep u) := by
    funext t
    unfold Curve.run IccExtend
    simp only [Function.comp]
    by_cases h : t ∈ unitInterval
    · rw [dif_pos h, projIcc_of_mem zero_le_one h]
    · rw [dif_neg h]
      by_cases h0 : t < 0
      · rw [if_pos h0, projIcc_of_le_left zero_le_one h0.le]
        rfl
      · have h1 : 1 ≤ t := by
          by_contra h1
          exact h ⟨not_lt.1 h0, (not_le.1 h1).le⟩
        rw [if_neg h0, projIcc_of_right_le zero_le_one h1]
        rfl
  rw [e]
  exact (map_continuous _).Icc_extend'

theorem ordConnected_sigmaCompact {S : Set ℝ} (hS : S.OrdConnected) : IsSigmaCompact S := by
  set D : Set ℝ := range (fun q : ℚ => (q : ℝ)) ∪ {sInf S, sSup S} with hD
  have hDc : D.Countable := (countable_range _).union ((countable_singleton _).insert _)
  set P : Set (ℝ × ℝ) := {p | p ∈ D ×ˢ D ∧ p.1 ∈ S ∧ p.2 ∈ S} with hP
  have hPc : P.Countable := (hDc.prod hDc).mono fun p hp => hp.1
  have e : S = ⋃ p ∈ P, Icc p.1 p.2 := by
    apply Subset.antisymm
    · intro x hx
      have lo : ∃ a ∈ D, a ∈ S ∧ a ≤ x := by
        by_cases h : ∃ y ∈ S, y < x
        · obtain ⟨y, hy, hyx⟩ := h
          obtain ⟨q, h1, h2⟩ := exists_rat_btwn hyx
          exact ⟨q, Or.inl ⟨q, rfl⟩, hS.out hy hx ⟨h1.le, h2.le⟩, h2.le⟩
        · push Not at h
          have : sInf S = x := IsLeast.csInf_eq ⟨hx, h⟩
          exact ⟨x, Or.inr (Or.inl this.symm), hx, le_rfl⟩
      have hi : ∃ b ∈ D, b ∈ S ∧ x ≤ b := by
        by_cases h : ∃ y ∈ S, x < y
        · obtain ⟨y, hy, hxy⟩ := h
          obtain ⟨q, h1, h2⟩ := exists_rat_btwn hxy
          exact ⟨q, Or.inl ⟨q, rfl⟩, hS.out hx hy ⟨h1.le, h2.le⟩, h1.le⟩
        · push Not at h
          have : sSup S = x := IsGreatest.csSup_eq ⟨hx, h⟩
          exact ⟨x, Or.inr (Or.inr this.symm), hx, le_rfl⟩
      obtain ⟨a, haD, haS, hax⟩ := lo
      obtain ⟨b, hbD, hbS, hxb⟩ := hi
      exact mem_biUnion (x := (a, b)) ⟨⟨haD, hbD⟩, haS, hbS⟩ ⟨hax, hxb⟩
    · exact iUnion₂_subset fun p hp => hS.out hp.2.1 hp.2.2
  rw [e]
  exact isSigmaCompact_biUnion hPc fun p _ => isCompact_Icc.isSigmaCompact

theorem measurableSet_disjoint_window {a b : ℝ} (hab : a ≤ b) {K : Set Sph} (hK : IsCompact K) :
    MeasurableSet {A : Curve | Disjoint (A.run '' Icc a b) K} := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp
  have hrun : ∀ s : ℝ, Measurable fun c : Curve => c.run s := fun s => IGBlueprint.Lib.N1_1.measurable_run s
  set T : Set ℝ := insert a (insert b (range (fun q : ℚ => (q : ℝ)) ∩ Icc a b)) with hT
  have hTc : T.Countable := (((countable_range _).mono inter_subset_left).insert _).insert _
  have hTI : T ⊆ Icc a b :=
    insert_subset (left_mem_Icc.2 hab) (insert_subset (right_mem_Icc.2 hab) inter_subset_right)
  have hcl : Icc a b ⊆ closure T := by
    rcases hab.lt_or_eq with h | h
    · have h1 : Ioo a b ⊆ closure (Ioo a b ∩ range (fun q : ℚ => (q : ℝ))) :=
        Rat.denseRange_cast.open_subset_closure_inter isOpen_Ioo
      have h2 : Ioo a b ∩ range (fun q : ℚ => (q : ℝ)) ⊆ T := fun x hx =>
        Or.inr (Or.inr ⟨hx.2, Ioo_subset_Icc_self hx.1⟩)
      rw [← closure_Ioo h.ne]
      exact closure_minimal (h1.trans (closure_mono h2)) isClosed_closure
    · subst h
      rw [Icc_self]
      exact singleton_subset_iff.2 (subset_closure (mem_insert _ _))
  have e : {A : Curve | Disjoint (A.run '' Icc a b) K} =
      ⋃ m : ℕ, ⋂ s ∈ T, {A : Curve | 1 / ((m : ℝ) + 1) ≤ infDist (A.run s) K} := by
    ext A
    simp only [mem_setOf_eq, mem_iUnion, mem_iInter]
    constructor
    · intro h
      obtain ⟨x, hx, hm⟩ := (isCompact_Icc (a := a) (b := b)).exists_isMinOn (nonempty_Icc.2 hab)
        ((continuous_infDist_pt K).comp (continuous_run' A)).continuousOn
      have hpos : 0 < infDist (A.run x) K :=
        (hK.isClosed.notMem_iff_infDist_pos hne).1 (Set.disjoint_left.1 h (mem_image_of_mem _ hx))
      obtain ⟨m, hm'⟩ := exists_nat_one_div_lt hpos
      exact ⟨m, fun s hs => hm'.le.trans (hm (hTI hs))⟩
    · rintro ⟨m, hm⟩
      rw [Set.disjoint_left]
      rintro _ ⟨x, hx, rfl⟩ hxK
      have h1 : closure T ⊆ {s | 1 / ((m : ℝ) + 1) ≤ infDist (A.run s) K} :=
        closure_minimal hm (isClosed_le continuous_const ((continuous_infDist_pt K).comp (continuous_run' A)))
      have h2 : 1 / ((m : ℝ) + 1) ≤ infDist (A.run x) K := h1 (hcl hx)
      rw [infDist_zero_of_mem hxK] at h2
      exact absurd h2 (not_le.2 (by positivity))
  rw [e]
  exact MeasurableSet.iUnion fun m => MeasurableSet.biInter hTc fun s _ =>
    measurableSet_le measurable_const ((continuous_infDist_pt K).measurable.comp (hrun s))

theorem measurableSet_disjoint_windows {ι : Type} [Countable ι] {a b : ι → ℝ} (hab : ∀ i, a i ≤ b i)
    {S : Set ℝ} (hS : S = ⋃ i, Icc (a i) (b i)) {Z : Set Sph} (hZ : IsSigmaCompact Z) :
    MeasurableSet {A : Curve | Disjoint (A.run '' S) Z} := by
  obtain ⟨K, hK, rfl⟩ := hZ
  have e : {A : Curve | Disjoint (A.run '' S) (⋃ n, K n)} =
      ⋂ n, ⋂ i, {A : Curve | Disjoint (A.run '' Icc (a i) (b i)) (K n)} := by
    ext A
    simp only [hS, image_iUnion, disjoint_iUnion_left, disjoint_iUnion_right, mem_setOf_eq, mem_iInter]
  rw [e]
  exact MeasurableSet.iInter fun n => MeasurableSet.iInter fun i => measurableSet_disjoint_window (hab i) (hK n)

theorem Ioo_windows : Ioo (0 : ℝ) 1 = ⋃ n : ℕ, Icc (1 / ((n : ℝ) + 3)) (1 - 1 / ((n : ℝ) + 3)) := by
  ext x
  simp only [mem_iUnion]
  constructor
  · intro hx
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min hx.1 (sub_pos.2 hx.2))
    have h3 : 1 / ((n : ℝ) + 3) ≤ 1 / ((n : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) (by linarith)
    refine ⟨n, ?_, ?_⟩
    · linarith [min_le_left x (1 - x)]
    · linarith [min_le_right x (1 - x)]
  · rintro ⟨n, hn⟩
    have : 0 < 1 / ((n : ℝ) + 3) := by positivity
    exact ⟨this.trans_le hn.1, by linarith [hn.2]⟩

theorem Ico_windows : Ico (0 : ℝ) 1 = ⋃ n : ℕ, Icc (0 : ℝ) (1 - 1 / ((n : ℝ) + 1)) := by
  ext x
  simp only [mem_iUnion]
  constructor
  · intro hx
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hx.2)
    exact ⟨n, hx.1, by linarith⟩
  · rintro ⟨n, hn⟩
    have : 0 < 1 / ((n : ℝ) + 1) := by positivity
    exact ⟨hn.1, by linarith [hn.2]⟩

theorem one_div_window (n : ℕ) : 1 / ((n : ℝ) + 3) ≤ 1 - 1 / ((n : ℝ) + 3) := by
  have : 1 / ((n : ℝ) + 3) ≤ 1 / 3 := one_div_le_one_div_of_le (by positivity) (by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith)
  linarith

theorem measurableSet_openTrace_sub {C : Set Sph} (hC : IsClosed C) :
    MeasurableSet {A : Curve | A.openTrace ⊆ C} := by
  have e : {A : Curve | A.openTrace ⊆ C} =
      ⋂ s ∈ range (fun q : ℚ => (q : ℝ)) ∩ Ioo (0 : ℝ) 1, {A : Curve | A.run s ∈ C} := by
    ext A
    simp only [mem_iInter, mem_setOf_eq]
    constructor
    · exact fun h s hs => h (mem_image_of_mem _ hs.2)
    · rintro h _ ⟨x, hx, rfl⟩
      have h1 : Ioo (0 : ℝ) 1 ⊆ closure (Ioo (0 : ℝ) 1 ∩ range (fun q : ℚ => (q : ℝ))) :=
        Rat.denseRange_cast.open_subset_closure_inter isOpen_Ioo
      have h2 : closure (Ioo (0 : ℝ) 1 ∩ range (fun q : ℚ => (q : ℝ))) ⊆ A.run ⁻¹' C :=
        closure_minimal (fun s hs => h s ⟨hs.2, hs.1⟩) (hC.preimage (continuous_run' A))
      exact h2 (h1 hx)
  rw [e]
  exact MeasurableSet.biInter ((countable_range _).mono inter_subset_left) fun s _ =>
    (IGBlueprint.Lib.N1_1.measurable_run s) hC.measurableSet

theorem line_sigmaCompact (m : ℝ) : IsSigmaCompact (pt '' {z : ℂ | z.re = m}) := by
  have e : {z : ℂ | z.re = m} = ⋃ n : ℕ, {z : ℂ | z.re = m} ∩ closedBall 0 n := by
    rw [← inter_iUnion, iUnion_closedBall_nat, inter_univ]
  rw [e, image_iUnion]
  refine isSigmaCompact_iUnion _ fun n => ?_
  refine (IsCompact.image ?_ OnePoint.continuous_coe).isSigmaCompact
  exact (isCompact_closedBall (0 : ℂ) n).inter_left (isClosed_eq Complex.continuous_re continuous_const)

/-- The event of landing, for flanks which are an arbitrary subset of the two lines `re = 0` and `re = m`. -/
theorem measurableSet_landing {m : ℝ} {z0 : Sph} {V W F J E : Set Sph} (hE : E = pt '' {z : ℂ | z.re = m})
    (hV : IsOpen V) (hW : IsOpen W) (hVW : V ⊆ W) (hVF : closure V \ F ⊆ W) (hFW : Disjoint F W)
    (hFR : F ⊆ pt '' {z : ℂ | z.re = 0} ∪ E) (hz0 : z0 ∈ closure V) (hJm : MeasurableSet J) (hJE : J ⊆ E) :
    MeasurableSet {A : Curve | A.start = z0 ∧ A.openTrace ⊆ V ∪ F ∧
      (A.finish ∈ J ∧ J ⊆ E ∧ A.firstTime E = 1)} := by
  have hEs : IsSigmaCompact E := hE ▸ line_sigmaCompact m
  set ℓ : ℝ → Sph := fun y => pt ((y : ℂ) * Complex.I) with hℓ
  have hℓc : Continuous ℓ := OnePoint.continuous_coe.comp (Complex.continuous_ofReal.mul continuous_const)
  have hℓR : range ℓ = pt '' {z : ℂ | z.re = 0} := by
    apply Subset.antisymm
    · rintro _ ⟨y, rfl⟩
      exact ⟨_, by simp, rfl⟩
    · rintro _ ⟨z, hz, rfl⟩
      refine ⟨z.im, ?_⟩
      have hz' : z.re = 0 := hz
      have : (z.im : ℂ) * Complex.I = z := by apply Complex.ext <;> simp [hz']
      show pt _ = pt z
      rw [this]
  have hpole : pole ∉ F := by
    intro h
    rcases hFR h with ⟨z, -, hz⟩ | h1
    · exact OnePoint.coe_ne_infty z hz
    · rw [hE] at h1
      obtain ⟨z, -, hz⟩ := h1
      exact OnePoint.coe_ne_infty z hz
  set C := closure V with hC
  set G : Set ℝ := (ℓ ⁻¹' C)ᶜ with hG
  have hGo : IsOpen G := (isClosed_closure.preimage hℓc).isOpen_compl
  set F0 : Set ℝ := ℓ ⁻¹' F with hF0
  set P : ℝ → Prop := fun y => ∀ y', y ≤ y' → Icc y y' ⊆ G → y' ∈ F0 with hP
  set Q : ℝ → Prop := fun y => ∀ y', y' ≤ y → Icc y' y ⊆ G → y' ∈ F0 with hQ
  set M : Set ℝ := {y | y ∈ G ∧ ¬ P y ∧ ¬ Q y} with hM
  have hMs : IsSigmaCompact M := by
    have e : M = ⋃ q ∈ {q : ℚ | (q : ℝ) ∈ G}, M ∩ connectedComponentIn G (q : ℝ) := by
      apply Subset.antisymm
      · intro y hy
        have hyc : y ∈ connectedComponentIn G y := mem_connectedComponentIn hy.1
        obtain ⟨q, hq⟩ : ∃ q : ℚ, (q : ℝ) ∈ connectedComponentIn G y :=
          Rat.denseRange_cast.exists_mem_open (hGo.connectedComponentIn) ⟨y, hyc⟩
        have hqG : (q : ℝ) ∈ G := connectedComponentIn_subset G y hq
        refine mem_biUnion (x := q) hqG ⟨hy, ?_⟩
        rw [← connectedComponentIn_eq hq]
        exact hyc
      · exact iUnion₂_subset fun q _ => inter_subset_left
    rw [e]
    refine isSigmaCompact_biUnion (to_countable _) fun q _ => ordConnected_sigmaCompact ⟨?_⟩
    rintro a ⟨ha, hac⟩ b ⟨hb, hbc⟩ x hx
    have hcc : (connectedComponentIn G (q : ℝ)).OrdConnected := isPreconnected_connectedComponentIn.ordConnected
    have hxc := hcc.out hac hbc hx
    have hxG := connectedComponentIn_subset _ _ hxc
    have hsub : ∀ u ∈ connectedComponentIn G (q : ℝ), ∀ v ∈ connectedComponentIn G (q : ℝ), Icc u v ⊆ G :=
      fun u hu v hv => (hcc.out hu hv).trans (connectedComponentIn_subset _ _)
    refine ⟨⟨hxG, fun h => hb.2.1 fun y' hy' hI => ?_, fun h => ha.2.2 fun y' hy' hI => ?_⟩, hxc⟩
    · refine h y' (hx.2.trans hy') fun z hz => ?_
      rcases le_total z b with h1 | h1
      · exact hsub x hxc b hbc ⟨hz.1, h1⟩
      · exact hI ⟨h1, hz.2⟩
    · refine h y' (hy'.trans hx.1) fun z hz => ?_
      rcases le_total a z with h1 | h1
      · exact hsub a hac x hxc ⟨h1, hz.2⟩
      · exact hI ⟨hz.1, h1⟩
  set K : Set Sph := C ∪ (range ℓ ∪ {pole}) with hK
  have hKc : IsClosed K := by
    have h1 : IsClosed (range ℓ ∪ {pole}) := by
      have e : range ℓ ∪ {pole} = (pt '' {z : ℂ | z.re ≠ 0})ᶜ := by
        rw [hℓR]
        ext p
        induction p using OnePoint.rec with
        | infty =>
          refine iff_of_true (Or.inr rfl) ?_
          rintro ⟨z, -, hz⟩
          exact OnePoint.coe_ne_infty z hz
        | coe z =>
          constructor
          · rintro (⟨w, hw, h⟩ | h)
            · rintro ⟨v, hv, h'⟩
              have e1 := OnePoint.coe_injective h
              have e2 := OnePoint.coe_injective h'
              exact hv (by rw [e2, ← e1]; exact hw)
            · exact absurd h (OnePoint.coe_ne_infty z)
          · intro h
            refine Or.inl ⟨z, ?_, rfl⟩
            by_contra h0
            exact h ⟨z, h0, rfl⟩
      rw [e]
      exact (OnePoint.isOpenEmbedding_coe.isOpenMap _
        (isOpen_ne_fun Complex.continuous_re continuous_const)).isClosed_compl
    exact isClosed_closure.union h1
  set Z : Set Sph := (W ∩ Vᶜ) ∪ ℓ '' M ∪ ({pole} \ C) with hZ
  have hZs : IsSigmaCompact Z := by
    have s1 : IsSigmaCompact (W ∩ Vᶜ) := by
      have h1 : IsSigmaCompact W := by
        obtain ⟨T, hTc, -, hTe⟩ : ∃ T : ℕ → Set Sph, (∀ n, IsClosed (T n)) ∧ Monotone T ∧ ⋃ n, T n = W := by
          obtain ⟨T, h1, -, h2, h3⟩ := hW.exists_iUnion_isClosed
          exact ⟨T, h1, h3, h2⟩
        rw [← hTe]
        exact isSigmaCompact_iUnion _ fun n => (hTc n).isCompact.isSigmaCompact
      obtain ⟨T, hT, rfl⟩ := h1
      rw [iUnion_inter]
      exact isSigmaCompact_iUnion _ fun n => ((hT n).inter_right hV.isClosed_compl).isSigmaCompact
    have s2 : IsSigmaCompact (ℓ '' M) := hMs.image hℓc
    have s3 : IsSigmaCompact ({pole} \ C : Set Sph) :=
      ((subsingleton_singleton.anti sdiff_subset : ({pole} \ C : Set Sph).Subsingleton).finite.isCompact).isSigmaCompact
    have un : ∀ X Y : Set Sph, IsSigmaCompact X → IsSigmaCompact Y → IsSigmaCompact (X ∪ Y) := by
      intro X Y hX hY
      rw [union_eq_iUnion]
      exact isSigmaCompact_iUnion _ fun b => by cases b <;> assumption
    exact un _ _ (un _ _ s1 s2) s3
  -- the event in measurable form
  have key : ∀ A : Curve, A.start = z0 → Disjoint (A.openTrace) E →
      (A.openTrace ⊆ V ∪ F ↔ Disjoint A.openTrace Z ∧ A.openTrace ⊆ K) := by
    intro A hA hAE
    constructor
    · intro h
      refine ⟨Set.disjoint_left.2 ?_, fun x hx => ?_⟩
      swap
      · rcases h hx with h1 | h1
        · exact Or.inl (subset_closure h1)
        · rcases hFR h1 with h2 | h2
          · exact Or.inr (Or.inl (hℓR ▸ h2))
          · exact absurd h2 (Set.disjoint_left.1 hAE hx)
      rintro x hx ((⟨hxW, hxV⟩ | ⟨y, hy, rfl⟩) | ⟨hxp, hxC⟩)
      · rcases h hx with h1 | h1
        · exact hxV h1
        · exact Set.disjoint_left.1 hFW h1 hxW
      · obtain ⟨t, ht, hty⟩ := hx
        have hyC : ℓ y ∉ C := hy.1
        have hrun := continuous_run' A
        set S : Set ℝ := Icc 0 t ∩ A.run ⁻¹' C with hS
        have hSc : IsClosed S := isClosed_Icc.inter (isClosed_closure.preimage hrun)
        have h0S : (0 : ℝ) ∈ S := ⟨left_mem_Icc.2 ht.1.le, by
          show A.run 0 ∈ C
          have : A.run 0 = z0 := hA
          rw [this]
          exact hz0⟩
        have hSb : BddAbove S := ⟨t, fun s hs => hs.1.2⟩
        set α := sSup S with hα
        have hαS : α ∈ S := hSc.csSup_mem ⟨0, h0S⟩ hSb
        have hαt : α < t := lt_of_le_of_ne hαS.1.2 fun e => by
          have h1 : A.run α ∈ C := hαS.2
          rw [e, hty] at h1
          exact hyC h1
        have hout : ∀ s ∈ Ioc α t, A.run s ∉ C := fun s hs hc =>
          not_le.2 hs.1 (le_csSup hSb ⟨⟨hαS.1.1.trans hs.1.le, hs.2⟩, hc⟩)
        set Y : ℝ → ℝ := fun s => (value (A.run s)).im with hY
        have hval : ∀ y0 : ℝ, value (ℓ y0) = (y0 : ℂ) * Complex.I := fun y0 => rfl
        have hYs : ∀ s ∈ Ioc α t, ℓ (Y s) = A.run s ∧ Y s ∈ F0 ∧ Y s ∈ G := by
          intro s hs
          have hsI : s ∈ Ioo (0 : ℝ) 1 := ⟨hαS.1.1.trans_lt hs.1, hs.2.trans_lt ht.2⟩
          have hso : A.run s ∈ A.openTrace := mem_image_of_mem _ hsI
          have hsF : A.run s ∈ F := by
            rcases h hso with h1 | h1
            · exact absurd (subset_closure h1) (hout s hs)
            · exact h1
          have hsR : A.run s ∈ range ℓ := by
            rcases hFR hsF with h2 | h2
            · exact hℓR ▸ h2
            · exact absurd h2 (Set.disjoint_left.1 hAE hso)
          obtain ⟨y0, hy0⟩ := hsR
          have e1 : Y s = y0 := by
            simp only [hY, ← hy0, hval]
            simp
          rw [e1]
          refine ⟨hy0, ?_, ?_⟩
          · show ℓ y0 ∈ F
            rw [hy0]
            exact hsF
          · show ℓ y0 ∉ C
            rw [hy0]
            exact hout s hs
        have hYc : ContinuousOn Y (Ioc α t) := by
          intro s hs
          have hne : A.run s ≠ pole := by
            rw [← (hYs s hs).1]
            exact OnePoint.coe_ne_infty _
          obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 hne
          have hv : ContinuousAt value (A.run s) := by
            rw [← hw]
            exact OnePoint.continuousAt_coe.2 (by exact continuousAt_id)
          exact (Complex.continuous_im.continuousAt.comp (hv.comp hrun.continuousAt)).continuousWithinAt
        have htI : t ∈ Ioc α t := ⟨hαt, le_rfl⟩
        have hYt : Y t = y := by
          simp only [hY, hty, hval]
          simp
        obtain ⟨y1, h1, h1G, h1F⟩ : ∃ y1, y ≤ y1 ∧ Icc y y1 ⊆ G ∧ y1 ∉ F0 := by
          have := hy.2.1
          simp only [hP, not_forall] at this
          obtain ⟨y1, a, b, c⟩ := this
          exact ⟨y1, a, b, c⟩
        obtain ⟨y2, h2, h2G, h2F⟩ : ∃ y2, y2 ≤ y ∧ Icc y2 y ⊆ G ∧ y2 ∉ F0 := by
          have := hy.2.2
          simp only [hQ, not_forall] at this
          obtain ⟨y2, a, b, c⟩ := this
          exact ⟨y2, a, b, c⟩
        have hbox : ∀ s ∈ Ioc α t, Y s ∈ Icc y2 y1 := by
          intro s hs
          have hsub : Icc s t ⊆ Ioc α t := fun u hu => ⟨hs.1.trans_le hu.1, hu.2⟩
          have hcont := hYc.mono hsub
          constructor
          · by_contra hlt
            have hm : y2 ∈ Icc (Y s) (Y t) := ⟨(not_le.1 hlt).le, hYt ▸ h2⟩
            obtain ⟨u, hu, e⟩ := intermediate_value_Icc hs.2 hcont hm
            exact h2F (e ▸ (hYs u (hsub hu)).2.1)
          · by_contra hlt
            have hm : y1 ∈ Icc (Y t) (Y s) := ⟨hYt ▸ h1, (not_le.1 hlt).le⟩
            obtain ⟨u, hu, e⟩ := intermediate_value_Icc' hs.2 hcont hm
            exact h1F (e ▸ (hYs u (hsub hu)).2.1)
        set sn : ℕ → ℝ := fun n => α + (t - α) / ((n : ℝ) + 1) with hsn
        have hsnI : ∀ n, sn n ∈ Ioc α t := by
          intro n
          have h3 : 0 < t - α := sub_pos.2 hαt
          have h4 : (1 : ℝ) ≤ (n : ℝ) + 1 := by
            have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
            linarith
          have h5 : (t - α) / ((n : ℝ) + 1) ≤ t - α := div_le_self h3.le h4
          have h6 : 0 < (t - α) / ((n : ℝ) + 1) := div_pos h3 (by positivity)
          constructor <;> simp only [hsn] <;> linarith
        have hsnlim : Tendsto sn atTop (𝓝 α) := by
          have h3 : Tendsto (fun n : ℕ => (t - α) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
          simpa using h3.const_add α
        obtain ⟨ys, hys, φ, hφ, hlim⟩ := (isCompact_Icc (a := y2) (b := y1)).tendsto_subseq
          (x := fun n => Y (sn n)) fun n => hbox _ (hsnI n)
        have hysG : ys ∈ G := by
          rcases le_total ys y with h3 | h3
          · exact h2G ⟨hys.1, h3⟩
          · exact h1G ⟨h3, hys.2⟩
        have e1 : Tendsto (fun n => ℓ (Y (sn (φ n)))) atTop (𝓝 (ℓ ys)) := (hℓc.tendsto ys).comp hlim
        have e2 : Tendsto (fun n => ℓ (Y (sn (φ n)))) atTop (𝓝 (A.run α)) := by
          refine ((hrun.tendsto α).comp (hsnlim.comp hφ.tendsto_atTop)).congr fun n => ?_
          exact (hYs _ (hsnI (φ n))).1.symm
        have e3 := tendsto_nhds_unique e1 e2
        exact hysG (show ℓ ys ∈ C from e3 ▸ hαS.2)
      · have hp : x = pole := hxp
        rcases h hx with h1 | h1
        · exact hxC (subset_closure h1)
        · exact hpole (hp ▸ h1)
    · rintro ⟨hZd, hKs⟩ x hx
      by_cases hxW : x ∈ W
      · exact Or.inl (by_contra fun hxV => Set.disjoint_left.1 hZd hx (Or.inl (Or.inl ⟨hxW, hxV⟩)))
      by_cases hxC : x ∈ C
      · exact Or.inr (by_contra fun hxF => hxW (hVF ⟨hxC, hxF⟩))
      rcases hKs hx with h1 | ⟨y, rfl⟩ | h1
      · exact absurd h1 hxC
      · have hyG : y ∈ G := hxC
        have hyM : y ∉ M := fun h => Set.disjoint_left.1 hZd hx (Or.inl (Or.inr (mem_image_of_mem _ h)))
        refine Or.inr ?_
        by_cases hPy : P y
        · exact hPy y le_rfl (by rw [Icc_self]; exact singleton_subset_iff.2 hyG)
        by_cases hQy : Q y
        · exact hQy y le_rfl (by rw [Icc_self]; exact singleton_subset_iff.2 hyG)
        exact (hyM ⟨hyG, hPy, hQy⟩).elim
      · exact (Set.disjoint_left.1 hZd hx (Or.inr ⟨h1, hxC⟩)).elim
  have hfirst : ∀ A : Curve, A.firstTime E = 1 ↔ Disjoint (A.run '' Ico 0 1) E := by
    intro A
    have hbdd : BddBelow (insert 1 {t ∈ unitInterval | A.run t ∈ E}) :=
      ⟨0, fun x hx => by
        rcases hx with rfl | hx
        · exact zero_le_one
        · exact hx.1.1⟩
    constructor
    · intro h
      rw [Set.disjoint_left]
      rintro _ ⟨s, hs, rfl⟩ hsE
      have h1 : A.firstTime E ≤ s := csInf_le hbdd (mem_insert_of_mem _ ⟨⟨hs.1, hs.2.le⟩, hsE⟩)
      rw [h] at h1
      exact absurd hs.2 (not_lt.2 h1)
    · intro h
      refine le_antisymm (csInf_le hbdd (mem_insert _ _)) (le_csInf ⟨1, mem_insert _ _⟩ fun s hs => ?_)
      rcases hs with rfl | hs
      · exact le_rfl
      · by_contra h1
        exact Set.disjoint_left.1 h (mem_image_of_mem _ ⟨hs.1.1, not_le.1 h1⟩) hs.2
  have e : {A : Curve | A.start = z0 ∧ A.openTrace ⊆ V ∪ F ∧ (A.finish ∈ J ∧ J ⊆ E ∧ A.firstTime E = 1)} =
      {A | A.start = z0} ∩ {A | A.finish ∈ J} ∩ {A | Disjoint (A.run '' Ico 0 1) E} ∩
        {A | Disjoint (A.run '' Ioo 0 1) Z} ∩ {A | A.openTrace ⊆ K} := by
    ext A
    have ho : Disjoint (A.run '' Ico 0 1) E → Disjoint A.openTrace E := fun h =>
      h.mono_left (image_mono Ioo_subset_Ico_self)
    constructor
    · rintro ⟨h1, h2, h3, -, h5⟩
      have h6 := (hfirst A).1 h5
      have h7 := (key A h1 (ho h6)).1 h2
      exact ⟨⟨⟨⟨h1, h3⟩, h6⟩, h7.1⟩, h7.2⟩
    · rintro ⟨⟨⟨⟨h1, h3⟩, h6⟩, h7⟩, h8⟩
      exact ⟨h1, (key A h1 (ho h6)).2 ⟨h7, h8⟩, h3, hJE, (hfirst A).2 h6⟩
  rw [e]
  refine ((((?_ : MeasurableSet {A : Curve | A.start = z0}).inter ?_).inter ?_).inter ?_).inter
    (measurableSet_openTrace_sub hKc)
  · exact (IGBlueprint.Lib.N1_1.measurable_run 0) (measurableSet_singleton z0)
  · exact (IGBlueprint.Lib.N1_1.measurable_run 1) hJm
  · exact measurableSet_disjoint_windows (fun n => by
      have : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      linarith) Ico_windows hEs
  · exact measurableSet_disjoint_windows one_div_window Ioo_windows hZs

end IGBlueprint.QLands

end

end QL

/-!
# Node 78.2: the two conditional rules fix the joint crossing law

Root. The law `R = (P + Q)/2` obeys the same rules, so by the second half of 77.4 its common variables are constant.
The density of `P` with respect to `R` is such a variable. OPEN on `crossingKernel`: `chamber_one`, `word_law`
(they give `kernel_unique`), `kernel_support`, `kernel_local`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Root782
open IGBlueprint IGBlueprint.AnnularCut
attribute [-instance] IGBlueprint.curveTopology

/-! ### Measure theory: two conditional laws -/

section Gibbs
variable {α β : Type} [MeasurableSpace α] [MeasurableSpace β]

/-- A disintegration along the first coordinate is a composition product. -/
theorem eq_compProd [Nonempty β] {R : Measure (α × β)} [IsFiniteMeasure R] {K : α → Measure β}
    (h : Given R Prod.fst Prod.snd K) :
    ∃ κ : Kernel α β, IsMarkovKernel κ ∧ (∀ᵐ a ∂R.map Prod.fst, κ a = K a) ∧ R = R.map Prod.fst ⊗ₘ κ := by
  classical
  obtain ⟨-, -, hK, hKp, hrect⟩ := h
  obtain ⟨b0⟩ := ‹Nonempty β›
  have mK : Measurable (hK.mk K) := hK.measurable_mk
  have mset : MeasurableSet {a | hK.mk K a univ = 1} :=
    ((Measure.measurable_coe MeasurableSet.univ).comp mK) (measurableSet_singleton 1)
  let κ : Kernel α β := ⟨fun a => if hK.mk K a univ = 1 then hK.mk K a else Measure.dirac b0,
    Measurable.ite mset mK measurable_const⟩
  have hκ : IsMarkovKernel κ := ⟨fun a => ⟨by
    change (if hK.mk K a univ = 1 then hK.mk K a else Measure.dirac b0) univ = 1
    split_ifs with h
    · exact h
    · exact measure_univ⟩⟩
  have hae : ∀ᵐ a ∂R.map Prod.fst, κ a = K a := by
    filter_upwards [hK.ae_eq_mk, hKp] with a ha hp
    change (if hK.mk K a univ = 1 then hK.mk K a else Measure.dirac b0) = K a
    rw [← ha, if_pos hp.measure_univ]
  refine ⟨κ, hκ, hae, ?_⟩
  refine Measure.ext_prod fun {A B} hA hB => ?_
  rw [Measure.compProd_apply_prod hA hB]
  have e : A ×ˢ B = {ω : α × β | ω.1 ∈ A ∧ ω.2 ∈ B} := rfl
  rw [e, hrect A B hA hB, setLIntegral_map hA (Kernel.measurable_coe κ hB) measurable_fst]
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hae] with ω hω
  rw [hω]

/-- Gibbs on a rectangle: both conditional laws equivalent to fixed references. -/
theorem equivalent_rect [Nonempty β] {R : Measure (α × β)} [IsFiniteMeasure R] {K : α → Measure β}
    {L : β → Measure α}
    (hK : Given R Prod.fst Prod.snd K) (hL : Given R Prod.snd Prod.fst L)
    {S : Set α} {T : Set β} (hS : MeasurableSet S) (hT : MeasurableSet T)
    (M : Measure α) (N : Measure β) [IsFiniteMeasure M] [IsFiniteMeasure N]
    (h1 : ∀ᵐ x ∂R.map Prod.fst, x ∈ S → Equivalent ((K x).restrict T) N)
    (h2 : ∀ᵐ y ∂R.map Prod.snd, y ∈ T → Equivalent ((L y).restrict S) M)
    (hpos : 0 < R (S ×ˢ T)) : Equivalent (R.restrict (S ×ˢ T)) (M.prod N) := by
  obtain ⟨κ, hκ, hae, hR⟩ := eq_compProd hK
  set μ := R.map Prod.fst with hμ
  set ν := R.map Prod.snd with hν
  have h1' : ∀ᵐ a ∂μ, a ∈ S → Equivalent ((κ a).restrict T) N := by
    filter_upwards [h1, hae] with a ha e hs
    rw [e]; exact ha hs
  have rectK : ∀ E, MeasurableSet E → R E = ∫⁻ a, κ a (Prod.mk a ⁻¹' E) ∂μ := fun E hE =>
    (congrArg (fun m : Measure (α × β) => m E) hR).trans (Measure.compProd_apply hE)
  have mL : ∀ A, MeasurableSet A → AEMeasurable (fun y => L y A) ν := fun A hA =>
    (Measure.measurable_coe hA).comp_aemeasurable hL.2.2.1
  have rectL : ∀ A B, MeasurableSet A → MeasurableSet B → R (A ×ˢ B) = ∫⁻ y in B, L y A ∂ν := by
    intro A B hA hB
    have e : A ×ˢ B = {ω : α × β | ω.2 ∈ B ∧ ω.1 ∈ A} := by
      ext ω; exact and_comm
    rw [e, hL.2.2.2.2 B A hB hA, hν, Measure.restrict_map measurable_snd hB,
      lintegral_map' _ measurable_snd.aemeasurable]
    rw [← Measure.restrict_map measurable_snd hB]
    exact (mL A hA).restrict
  have N0 : N ≠ 0 := by
    intro h0
    have : R (S ×ˢ T) = 0 := by
      rw [rectK _ (hS.prod hT)]
      refine (lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left (hS.prod hT))).2 ?_
      filter_upwards [h1'] with a ha
      by_cases hs : a ∈ S
      · rw [Set.mk_preimage_prod_right hs]
        have z := (ha hs).1
        rw [h0, Measure.absolutelyContinuous_zero_iff] at z
        exact Measure.restrict_eq_zero.1 z
      · rw [Set.mk_preimage_prod_right_eq_empty hs]; simp
    exact hpos.ne' this
  have M0 : M ≠ 0 := by
    intro h0
    have : R (S ×ˢ T) = 0 := by
      rw [rectL S T hS hT]
      refine (lintegral_eq_zero_iff' (mL S hS).restrict).2 ?_
      filter_upwards [(ae_restrict_iff' hT).2 h2] with y hy
      have z := hy.1
      rw [h0, Measure.absolutelyContinuous_zero_iff] at z
      exact Measure.restrict_eq_zero.1 z
    exact hpos.ne' this
  have νT : ν.restrict T ≠ 0 := by
    intro h0
    have h0' : ν T = 0 := Measure.restrict_eq_zero.1 h0
    have : R (S ×ˢ T) = 0 := by
      rw [rectL S T hS hT, setLIntegral_measure_zero _ _ h0']
    exact hpos.ne' this
  have KT : ∀ᵐ a ∂μ, a ∈ S → κ a T ≠ 0 := by
    filter_upwards [h1'] with a ha hs h0
    have z := (ha hs).2
    rw [Measure.restrict_eq_zero.2 h0, Measure.absolutelyContinuous_zero_iff] at z
    exact N0 z
  have μM : μ.restrict S ≪ M := by
    refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
    rw [Measure.restrict_apply hA]
    have h0' : M (A ∩ S) = 0 := measure_mono_null inter_subset_left h0
    have z : R ((A ∩ S) ×ˢ T) = 0 := by
      rw [rectL _ T (hA.inter hS) hT]
      refine (lintegral_eq_zero_iff' (mL _ (hA.inter hS)).restrict).2 ?_
      filter_upwards [(ae_restrict_iff' hT).2 h2] with y hy
      have w := hy.1 h0'
      rwa [Measure.restrict_apply (hA.inter hS), inter_assoc, inter_self] at w
    rw [rectK _ ((hA.inter hS).prod hT),
      lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left ((hA.inter hS).prod hT))] at z
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [z, KT] with a za ka hm
    rw [Set.mk_preimage_prod_right hm] at za
    exact ka hm.2 za
  have Mμ : M ≪ μ.restrict S := by
    refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
    rw [Measure.restrict_apply hA] at h0
    have z : R ((A ∩ S) ×ˢ T) = 0 := by
      refine measure_mono_null (t := Prod.fst ⁻¹' (A ∩ S)) (fun x hx => hx.1) ?_
      rwa [hμ, Measure.map_apply measurable_fst (hA.inter hS)] at h0
    rw [rectL _ T (hA.inter hS) hT, lintegral_eq_zero_iff' (mL _ (hA.inter hS)).restrict] at z
    have : (ae (ν.restrict T)).NeBot := ae_neBot.2 νT
    obtain ⟨y, zy, hy⟩ := (z.and ((ae_restrict_iff' hT).2 h2)).exists
    refine hy.2 ?_
    rw [Measure.restrict_apply hA]
    exact zy
  have MS : M Sᶜ = 0 := Mμ (by rw [Measure.restrict_apply hS.compl]; simp)
  have NT : N Tᶜ = 0 := by
    have : μ.restrict S ≠ 0 := by
      intro h0
      rw [h0, Measure.absolutelyContinuous_zero_iff] at Mμ
      exact M0 Mμ
    have : (ae (μ.restrict S)).NeBot := ae_neBot.2 this
    obtain ⟨a, ha⟩ := ((ae_restrict_iff' hS).2 h1').exists
    exact ha.2 (by rw [Measure.restrict_apply hT.compl]; simp)
  have off : (M.prod N) (S ×ˢ T)ᶜ = 0 := by
    have e : (S ×ˢ T)ᶜ = Sᶜ ×ˢ (univ : Set β) ∪ (univ : Set α) ×ˢ Tᶜ := by
      rw [Set.compl_prod_eq_union]
    rw [e]
    exact measure_union_null (by rw [Measure.prod_prod, MS, zero_mul])
      (by rw [Measure.prod_prod, NT, mul_zero])
  have key : ∀ E, MeasurableSet E → (R.restrict (S ×ˢ T) E = 0 ↔ M.prod N E = 0) := by
    intro E hE
    have hE' : MeasurableSet (E ∩ S ×ˢ T) := hE.inter (hS.prod hT)
    rw [Measure.restrict_apply hE, ← measure_inter_conull (s := E) off, rectK _ hE',
      lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hE'), Measure.measure_prod_null hE']
    set E' := E ∩ S ×ˢ T with hdef
    have sec : ∀ a, Prod.mk a ⁻¹' E' ⊆ T := fun a b hb => hb.2.2
    have none : ∀ a ∉ S, Prod.mk a ⁻¹' E' = ∅ := fun a ha =>
      eq_empty_of_forall_notMem fun b hb => ha hb.2.1
    have step : (∀ᵐ a ∂μ, κ a (Prod.mk a ⁻¹' E') = 0) ↔ ∀ᵐ a ∂μ.restrict S, N (Prod.mk a ⁻¹' E') = 0 := by
      rw [ae_restrict_iff' hS]
      constructor <;> intro h <;> filter_upwards [h, h1'] with a ha e
      · intro hs
        refine (e hs).2 ?_
        rw [Measure.restrict_eq_self _ (sec a)]; exact ha
      · by_cases hs : a ∈ S
        · have := (e hs).1 (ha hs)
          rwa [Measure.restrict_eq_self _ (sec a)] at this
        · rw [none a hs, measure_empty]
    exact step.trans ⟨fun h => Mμ.ae_le h, fun h => μM.ae_le h⟩
  exact ⟨Measure.AbsolutelyContinuous.mk fun E hE h => (key E hE).2 h,
    Measure.AbsolutelyContinuous.mk fun E hE h => (key E hE).1 h⟩

/-- A kernel which is the disintegration of two laws is the disintegration of their mean. -/
theorem given_mean {X Y Ω : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Ω]
    (P Q : Measure Ω) (F : Ω → X) (G : Ω → Y) (K : X → Measure Y) (hF : Measurable F)
    (hP : Given P F G K) (hQ : Given Q F G K) :
    Given ((2⁻¹ : ℝ≥0∞) • P + (2⁻¹ : ℝ≥0∞) • Q) F G K := by
  have emap : ((2⁻¹ : ℝ≥0∞) • P + (2⁻¹ : ℝ≥0∞) • Q).map F
      = (2⁻¹ : ℝ≥0∞) • P.map F + (2⁻¹ : ℝ≥0∞) • Q.map F := by
    rw [Measure.map_add _ _ hF, Measure.map_smul, Measure.map_smul]
    all_goals exact hF.aemeasurable
  refine ⟨(hP.1.smul_measure _).add_measure (hQ.1.smul_measure _),
    (hP.2.1.smul_measure _).add_measure (hQ.2.1.smul_measure _), ?_, ?_, ?_⟩
  · rw [emap]; exact (hP.2.2.1.smul_measure _).add_measure (hQ.2.2.1.smul_measure _)
  · rw [emap]
    exact ae_add_measure_iff.2 ⟨Measure.ae_smul_measure hP.2.2.2.1 _, Measure.ae_smul_measure hQ.2.2.2.1 _⟩
  · intro A B hA hB
    rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, hP.2.2.2.2 A B hA hB,
      hQ.2.2.2.2 A B hA hB, Measure.restrict_add, Measure.restrict_smul, Measure.restrict_smul,
      lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure]

theorem given_swap {P : Measure (α × β)} {L : β → Measure α} (h : Given P Prod.snd Prod.fst L) :
    Given (P.map Prod.swap) Prod.fst Prod.snd L := by
  have m1 : (P.map Prod.swap).map Prod.fst = P.map Prod.snd := by
    rw [Measure.map_map measurable_fst measurable_swap]; rfl
  refine ⟨measurable_fst.aemeasurable, measurable_snd.aemeasurable, m1 ▸ h.2.2.1, m1 ▸ h.2.2.2.1,
    fun A B hA hB => ?_⟩
  have mset : MeasurableSet {ω : β × α | ω.1 ∈ A ∧ ω.2 ∈ B} := (hA.preimage measurable_fst).inter
    (hB.preimage measurable_snd)
  rw [Measure.map_apply measurable_swap mset]
  refine (h.2.2.2.2 A B hA hB).trans ?_
  have mk : AEMeasurable (fun b => L b B) (P.map Prod.snd) :=
    (Measure.measurable_coe hB).comp_aemeasurable h.2.2.1
  have a1 : ∫⁻ ω in Prod.snd ⁻¹' A, L ω.2 B ∂P = ∫⁻ b in A, L b B ∂P.map Prod.snd := by
    rw [Measure.restrict_map measurable_snd hA, lintegral_map' _ measurable_snd.aemeasurable]
    rw [← Measure.restrict_map measurable_snd hA]; exact mk.restrict
  have a2 : ∫⁻ ω in Prod.fst ⁻¹' A, L ω.1 B ∂P.map Prod.swap
      = ∫⁻ b in A, L b B ∂(P.map Prod.swap).map Prod.fst := by
    rw [Measure.restrict_map measurable_fst hA, lintegral_map' _ measurable_fst.aemeasurable]
    rw [← Measure.restrict_map measurable_fst hA, m1]; exact mk.restrict
  rw [a1, a2, m1]

theorem eq_withDensity [Nonempty β] (P R : Measure (α × β)) [IsFiniteMeasure P] [IsFiniteMeasure R]
    {K : α → Measure β} (hP : Given P Prod.fst Prod.snd K) (hR : Given R Prod.fst Prod.snd K) (h : P ≪ R) :
    P = R.withDensity (fun x => (P.map Prod.fst).rnDeriv (R.map Prod.fst) x.1) := by
  obtain ⟨κ, hκ, haeP, eP⟩ := eq_compProd hP
  obtain ⟨κ', hκ', haeR, eR⟩ := eq_compProd hR
  set μ := P.map Prod.fst with hμ
  set ρ := R.map Prod.fst with hρ
  have hμρ : μ ≪ ρ := h.map measurable_fst
  have e1 : μ ⊗ₘ κ = μ ⊗ₘ κ' := Measure.compProd_congr (by
    filter_upwards [haeP, hμρ.ae_le haeR] with a x y
    rw [x, y])
  have g := Measure.measurable_rnDeriv μ ρ
  refine Measure.ext_prod fun {A B} hA hB => ?_
  have lhs : P (A ×ˢ B) = ∫⁻ a in A, κ' a B ∂μ := by
    refine (congrArg (fun m : Measure (α × β) => m (A ×ˢ B)) (eP.trans e1)).trans ?_
    exact Measure.compProd_apply_prod hA hB
  have rhs : R.withDensity (fun x => μ.rnDeriv ρ x.1) (A ×ˢ B)
      = ∫⁻ a in A, μ.rnDeriv ρ a * κ' a B ∂ρ := by
    rw [withDensity_apply _ (hA.prod hB)]
    refine (congrArg (fun m : Measure (α × β) => ∫⁻ x in A ×ˢ B, μ.rnDeriv ρ x.1 ∂m) eR).trans ?_
    rw [Measure.setLIntegral_compProd (f := fun x : α × β => μ.rnDeriv ρ x.1) (g.comp measurable_fst) hA hB]
    simp only [setLIntegral_const]
  rw [lhs, rhs, setLIntegral_rnDeriv_mul hμρ (Kernel.measurable_coe κ' hB).aemeasurable hA]

/-- Two laws with one pair of kernels, and their mean: if every bounded variable of the mean which either coordinate
recovers is constant, the two laws are equal. -/
theorem eq_of_common [Nonempty α] [Nonempty β] (P Q : Measure (α × β)) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (K : α → Measure β) (L : β → Measure α)
    (hPK : Given P Prod.fst Prod.snd K) (hQK : Given Q Prod.fst Prod.snd K)
    (hPL : Given P Prod.snd Prod.fst L) (hQL : Given Q Prod.snd Prod.fst L)
    (hc : ∀ F : α × β → ℝ, Recovers ((2⁻¹ : ℝ≥0∞) • P + (2⁻¹ : ℝ≥0∞) • Q) Prod.fst F →
      Recovers ((2⁻¹ : ℝ≥0∞) • P + (2⁻¹ : ℝ≥0∞) • Q) Prod.snd F →
      (∃ M, ∀ᵐ x ∂((2⁻¹ : ℝ≥0∞) • P + (2⁻¹ : ℝ≥0∞) • Q), |F x| ≤ M) →
      ∃ c, ∀ᵐ x ∂((2⁻¹ : ℝ≥0∞) • P + (2⁻¹ : ℝ≥0∞) • Q), F x = c) : P = Q := by
  set R := (2⁻¹ : ℝ≥0∞) • P + (2⁻¹ : ℝ≥0∞) • Q with hR
  have hRp : IsProbabilityMeasure R := ⟨by simp [hR, ENNReal.inv_two_add_inv_two]⟩
  have gK : Given R Prod.fst Prod.snd K := given_mean P Q _ _ K measurable_fst hPK hQK
  have gL : Given R Prod.snd Prod.fst L := given_mean P Q _ _ L measurable_snd hPL hQL
  have PR : P ≤ (2 : ℝ≥0∞) • R := by
    rw [hR, smul_add, smul_smul, smul_smul, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top,
      one_smul, one_smul]
    exact Measure.le_add_right le_rfl
  have PaR : P ≪ R := Measure.absolutelyContinuous_of_le_smul PR
  set f1 := (P.map Prod.fst).rnDeriv (R.map Prod.fst) with hf1
  set f2 := ((P.map Prod.swap).map Prod.fst).rnDeriv ((R.map Prod.swap).map Prod.fst) with hf2
  have mf1 : Measurable f1 := Measure.measurable_rnDeriv _ _
  have mf2 : Measurable f2 := Measure.measurable_rnDeriv _ _
  have e1 : P = R.withDensity (fun x => f1 x.1) := eq_withDensity P R hPK gK PaR
  have e2 : P.map Prod.swap = (R.map Prod.swap).withDensity (fun x => f2 x.1) :=
    eq_withDensity (P.map Prod.swap) (R.map Prod.swap) (given_swap hPL) (given_swap gL)
      (PaR.map measurable_swap)
  have d1 : P.rnDeriv R =ᵐ[R] fun x => f1 x.1 := by
    conv_lhs => rw [e1]
    exact Measure.rnDeriv_withDensity R (mf1.comp measurable_fst)
  have d2 : (P.map Prod.swap).rnDeriv (R.map Prod.swap) =ᵐ[R.map Prod.swap] fun x => f2 x.1 := by
    conv_lhs => rw [e2]
    exact Measure.rnDeriv_withDensity _ (mf2.comp measurable_fst)
  have d3 := (MeasurableEquiv.prodComm (α := α) (β := β)).measurableEmbedding.rnDeriv_map P R
  have e12 : ∀ᵐ x ∂R, f1 x.1 = f2 x.2 := by
    filter_upwards [d1, ae_of_ae_map measurable_swap.aemeasurable d2, d3] with x a b c
    rw [← a, ← c]
    exact b
  have b2 : ∀ᵐ x ∂R, f1 x.1 ≤ 2 := by
    have : ∀ᵐ a ∂R.map Prod.fst, f1 a ≤ 2 := by
      refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite mf1 fun s hs _ => ?_
      refine (Measure.setLIntegral_rnDeriv_le s).trans ?_
      rw [setLIntegral_const, Measure.map_apply measurable_fst hs, Measure.map_apply measurable_fst hs]
      exact PR _
    exact ae_of_ae_map measurable_fst.aemeasurable this
  obtain ⟨c, hcst⟩ := hc (fun x => (f1 x.1).toReal)
    ⟨measurable_fst.aemeasurable, fun a => (f1 a).toReal, mf1.ennreal_toReal, ae_of_all _ fun _ => rfl⟩
    ⟨measurable_snd.aemeasurable, fun b => (f2 b).toReal, mf2.ennreal_toReal, by
      filter_upwards [e12] with x hx
      rw [hx]⟩
    ⟨2, by
      filter_upwards [b2] with x hx
      rw [abs_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.toReal_mono ENNReal.ofNat_ne_top hx⟩
  have econst : (fun x : α × β => f1 x.1) =ᵐ[R] fun _ => ENNReal.ofReal c := by
    filter_upwards [hcst, b2] with x hx hb
    rw [← hx, ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofNat_ne_top hb)]
  have PcR : P = ENNReal.ofReal c • R := by
    conv_lhs => rw [e1]
    rw [withDensity_congr_ae econst, withDensity_const]
  have c1 : ENNReal.ofReal c = 1 := by
    have := congrArg (fun m : Measure (α × β) => m univ) PcR
    simpa [measure_univ] using this.symm
  have PR' : P = R := by rw [c1, one_smul] at PcR; exact PcR
  refine Measure.ext fun s _ => ?_
  have h : (2⁻¹ : ℝ≥0∞) * P s + 2⁻¹ * P s = 2⁻¹ * P s + 2⁻¹ * Q s := by
    rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
    have := congrArg (fun m : Measure (α × β) => m s) PR'
    simpa [hR] using this
  have half : (2⁻¹ : ℝ≥0∞) ≠ 0 := ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top
  have half' : (2⁻¹ : ℝ≥0∞) ≠ ⊤ := ENNReal.inv_ne_top.2 two_ne_zero
  rw [ENNReal.add_right_inj (ENNReal.mul_ne_top half' (measure_ne_top _ _))] at h
  exact (ENNReal.mul_right_inj half half').1 h

end Gibbs

/-! ### The three OPEN facts on the crossing kernel -/

/-- OPEN (planar). The chambers that reach the far edge have one domain and one entrance. The others are the pockets
closed before it (the set `S` of the kernel). -/
theorem last_chamber (I : AnnularCut) (hI : I.marked) (hs : I.separated) (A X : Curve) (s : Bool)
    (h : I.crossing (if s then (A, X) else (X, A))) (D D' : Chamber) (hD : D ∈ I.disks A s) (hD' : D' ∈ I.disks A s)
    (e : (closure D.U ∩ I.oneEdge).Nonempty) (e' : (closure D'.U ∩ I.oneEdge).Nonempty) :
    D.U = D'.U ∧ D.enter = D'.enter := by
  sorry

/-- OPEN (planar). Every moving path passes that entrance, strictly before the far edge. -/
theorem passes (I : AnnularCut) (hI : I.marked) (hs : I.separated) (A B : Curve) (s : Bool)
    (hB : I.ordered (if s then (A, B) else (B, A))) (D : Chamber) (hD : D ∈ I.disks A s)
    (e : (closure D.U ∩ I.oneEdge).Nonempty) : D.enter ∈ B.trace ∧ D.enter ∉ I.oneEdge := by
  sorry

/-- OPEN. The pieces in the pockets fix the law of the moving path up to the last entrance. -/
theorem past_determined (I : AnnularCut) (p : PairParameters) (hI : I.marked) (hs : I.separated) (A : Curve) (s : Bool)
    (ν ν' : Measure Curve) [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']
    (hord : ∀ᵐ B ∂ν, I.ordered (if s then (A, B) else (B, A)))
    (hord' : ∀ᵐ B ∂ν', I.ordered (if s then (A, B) else (B, A)))
    (hS : let S := {D ∈ I.disks A s | Disjoint (closure D.U) I.oneEdge}
      ∃ G : Chamber → Curve → HField,
        (∀ D ∈ S, HasLawOn ν (fun B => ((D.piece B).map (InverseOn D.chart (closure half)), G D B))
          (paired p.q (word p s I A D))) ∧
        iIndepFun (fun D : S => fun B => (D.val.piece B, G D.val B)) ν)
    (hS' : let S := {D ∈ I.disks A s | Disjoint (closure D.U) I.oneEdge}
      ∃ G : Chamber → Curve → HField,
        (∀ D ∈ S, HasLawOn ν' (fun B => ((D.piece B).map (InverseOn D.chart (closure half)), G D B))
          (paired p.q (word p s I A D))) ∧
        iIndepFun (fun D : S => fun B => (D.val.piece B, G D.val B)) ν')
    (D : Chamber) (hD : D ∈ I.disks A s) (e : (closure D.U ∩ I.oneEdge).Nonempty) :
    ν.map (fun B => B.through {D.enter}) = ν'.map (fun B => B.through {D.enter}) := by
  sorry

/-- the planar facts about a chamber that reaches the far edge (hypotheses of word_law) -/
def ChamberFacts (I : AnnularCut) (A : Curve) (s : Bool) (C : Chamber) : Prop :=
  C.leave ∈ I.oneEdge ∧
  (∀ x t : ℝ, C.chart (realPt x) ∈ I.oneEdge → 1 ≤ t → C.chart (realPt (t * x)) ∈ I.oneEdge) ∧
  (s = false → C.enter = I.start false → ∀ σ : Side, ∃ x : ℝ, 0 ≤ σ.sign * x ∧
    C.chart (realPt x) = pt ((I.nearestBase A σ : ℂ) * Complex.I)) ∧
  pole ∉ closure C.U

/-- OPEN (planar). The chart and marks of a chamber that reaches the far edge. -/
theorem chamber_facts (I : AnnularCut) (hI : I.marked) (hs : I.separated) (A X : Curve) (s : Bool)
    (h : I.crossing (if s then (A, X) else (X, A))) (D : Chamber) (hD : D ∈ I.disks A s)
    (e : (closure D.U ∩ I.oneEdge).Nonempty) : ChamberFacts I A s D := by
  sorry

/-- OPEN. All admissible last chambers and terminal words give one law up to `oneEdge` (independence of the target). -/
theorem word_law (I : AnnularCut) (p : PairParameters) (hp : p.good) (hI : I.marked) (hs : I.separated)
    (hm : I.outer.matched p) (A X : Curve) (s : Bool) (h : I.crossing (if s then (A, X) else (X, A)))
    (D D' : Chamber) (hD : D ∈ I.disks A s) (hD' : D' ∈ I.disks A s)
    (e : (closure D.U ∩ I.oneEdge).Nonempty) (e' : (closure D'.U ∩ I.oneEdge).Nonempty) (w w' : Word)
    (hw : terminalWord p s I A D w) (hw' : terminalWord p s I A D' w')
    (hU : D.U = D'.U) (hen : D.enter = D'.enter) (f : ChamberFacts I A s D) (f' : ChamberFacts I A s D') :
    (inChart D.chart (chordal p.q w)).map (fun B => B.through I.oneEdge)
      = (inChart D'.chart (chordal p.q w')).map (fun B => B.through I.oneEdge) := by
  sorry

/-- Conditioning on the path up to its own start conditions on nothing. -/
theorem law_of_given_start (ν F : Measure Curve) [IsProbabilityMeasure ν] (z : Sph)
    (hB : ∀ᵐ B ∂ν, B.Simple ∧ B.start = z)
    (h : Given ν (fun B => B.through {z}) (fun B => B.after (B.through {z})) (fun _ => F)) : ν = F := by
  have e : ∀ᵐ B ∂ν, B.after (B.through {z}) = B := by
    filter_upwards [hB] with B hB
    have t0 : B.firstTime {z} = 0 := by
      refine le_antisymm (csInf_le ⟨0, ?_⟩ (mem_insert_of_mem _ ⟨⟨le_rfl, zero_le_one⟩, hB.2⟩))
        (IGBlueprint.Lib.N2_9.firstTime_nonneg _ _)
      rintro x (rfl | hx)
      · exact zero_le_one
      · exact hx.1.1
    rw [IGBlueprint.Lib.N14_1.after_through_simple hB.1, t0, IGBlueprint.Lib.N1_1.part_zero_one]
  refine Measure.ext fun T hT => ?_
  have r := h.2.2.2.2 univ T MeasurableSet.univ hT
  rw [preimage_univ, setLIntegral_univ, lintegral_const, measure_univ, mul_one] at r
  rw [← r]
  refine measure_congr ?_
  filter_upwards [e] with B hB
  change (B ∈ T) = (B.through {z} ∈ univ ∧ B.after (B.through {z}) ∈ T)
  simp [hB]

/-- A simple path through `z`, conditioned on its part up to `z`, is the joint of that part and the conditional rest. -/
theorem law_of_given_past (ν F : Measure Curve) [IsProbabilityMeasure ν] (z : Sph)
    (hB : ∀ᵐ B ∂ν, B.Simple ∧ z ∈ B.trace ∧ B.start ≠ z ∧ B.finish ≠ z)
    (h : Given ν (fun B => B.through {z}) (fun B => B.after (B.through {z})) (fun _ => F)) :
    ν = ((ν.map (fun B => B.through {z})).prod F).map (fun q => q.1.join q.2) := by
  obtain ⟨hX, hY, -, hF, f⟩ := h
  have : IsProbabilityMeasure (ν.map (fun B => B.through {z})) := (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance
  have : IsProbabilityMeasure F := by
    obtain ⟨x, hx⟩ := hF.exists
    exact hx
  have pr : ν.map (fun B => (B.through {z}, B.after (B.through {z})))
      = (ν.map (fun B => B.through {z})).prod F := by
    refine (Measure.prod_eq fun S T hS hT => ?_).symm
    rw [Measure.map_apply_of_aemeasurable (hX.prodMk hY) (hS.prod hT), Measure.map_apply_of_aemeasurable hX hS]
    refine (f S T hS hT).trans ?_
    rw [setLIntegral_const, mul_comm]
  have j : ∀ᵐ B ∂ν, (B.through {z}).join (B.after (B.through {z})) = B := by
    filter_upwards [hB] with B ⟨hs, hz, h0, h1⟩
    rw [IGBlueprint.Lib.N14_1.after_through_simple hs]
    obtain ⟨t, ht, e⟩ := hz
    have one : {x ∈ unitInterval | B.run x ∈ ({z} : Set Sph)} = {t} := by
      ext x
      constructor
      · rintro ⟨hx, h⟩
        exact hs hx ht ((h : B.run x = z).trans e.symm)
      · rintro rfl
        exact ⟨ht, e⟩
    have τ : B.firstTime {z} = t := by
      unfold IGBlueprint.Curve.firstTime
      rw [one]
      refine le_antisymm (csInf_le ⟨0, ?_⟩ (mem_insert_of_mem _ rfl)) (le_csInf ⟨1, mem_insert _ _⟩ ?_)
      · rintro x (rfl | rfl)
        exacts [zero_le_one, ht.1]
      · rintro x (rfl | rfl)
        exacts [ht.2, le_rfl]
    have hmem : B.firstTime {z} ∈ unitInterval := by rwa [τ]
    have hr : B.run (B.firstTime {z}) = z := by rw [τ]; exact e
    have h01 : B.firstTime {z} ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨hmem.1.lt_of_ne fun c => h0 ?_, hmem.2.lt_of_ne fun c => h1 ?_⟩
      · rw [← hr, ← c]; rfl
      · rw [← hr, c]; rfl
    exact IGBlueprint.Lib.N1_1J.join_part B h01
      (IGBlueprint.Lib.N1_1.Lc_pos_of_ne fun c => zero_ne_one (hs ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ c)) (by rw [hr]; exact fun c => h1 c.symm)
  rw [← pr, AEMeasurable.map_map_of_aemeasurable
    (IGBlueprint.Lib.CurveMeas.measurable_join.aemeasurable) (hX.prodMk hY)]
  exact (Measure.map_id.symm.trans (Measure.map_congr (by filter_upwards [j] with B hB using hB.symm)))

/-- The chamber description fixes the law. -/
theorem kernel_unique (I : AnnularCut) (p : PairParameters) (hp : p.good) (hI : I.marked) (hs : I.separated)
    (hm : I.outer.matched p) (A : Curve) (s : Bool) (J J' : Measure Curve)
    (h : I.crossingKernel p A s J) (h' : I.crossingKernel p A s J') : J = J' := by
  obtain ⟨ν, hν, hS, ⟨D, hD, he, w, hw, hcond⟩, -, hord, hpos, hJ⟩ := h
  obtain ⟨ν', hν', hS', ⟨D', hD', he', w', hw', hcond'⟩, -, hord', -, hJ'⟩ := h'
  obtain ⟨B, -, hB⟩ := nonempty_of_measure_ne_zero hpos.ne'
  obtain ⟨hU, hen⟩ := last_chamber I hI hs A B s hB D D' hD hD' he he'
  have ww := word_law I p hp hI hs hm A B s hB D D' hD hD' he he' w w' hw hw' hU hen
    (chamber_facts I hI hs A B s hB D hD he) (chamber_facts I hI hs A B s hB D' hD' he')
  have past := past_determined I p hI hs A s ν ν' hord hord' hS hS' D hD he
  dsimp only at hcond hcond'
  rw [← hen, ← ww] at hcond'
  have : ν = ν' := by
    by_cases hz : D.enter = I.start s
    · have side : ∀ μ : Measure Curve, (∀ᵐ B ∂μ, I.ordered (if s then (A, B) else (B, A))) →
          ∀ᵐ B ∂μ, B.Simple ∧ B.start = D.enter := by
        intro μ hμ
        filter_upwards [hμ] with B hB
        have := hB.1 s
        rw [hz]
        cases s
        · exact ⟨this.1, this.2.1⟩
        · exact ⟨this.1, this.2.1⟩
      rw [law_of_given_start ν _ _ (side ν hord) hcond, law_of_given_start ν' _ _ (side ν' hord') hcond']
    · have good : ∀ μ : Measure Curve, (∀ᵐ B ∂μ, I.ordered (if s then (A, B) else (B, A))) →
          ∀ᵐ B ∂μ, B.Simple ∧ D.enter ∈ B.trace ∧ B.start ≠ D.enter ∧ B.finish ≠ D.enter := by
        intro μ hμ
        filter_upwards [hμ] with B hB
        have q := passes I hI hs A B s hB D hD he
        have t : B.Simple ∧ B.start = I.start s ∧ B.finish ∈ I.oneEdge := by
          have := hB.1 s
          cases s
          · exact ⟨this.1, this.2.1, this.2.2.1⟩
          · exact ⟨this.1, this.2.1, this.2.2.1⟩
        exact ⟨t.1, q.1, fun c => hz (c.symm.trans t.2.1), fun c => q.2 (c ▸ t.2.2)⟩
      rw [law_of_given_past ν _ D.enter (good ν hord) hcond,
        law_of_given_past ν' _ D.enter (good ν' hord') hcond', past]
  rw [hJ, hJ', this]

/-- The THIRD clause of node 77.3 (`S77Support.n77_3` on main), in its frozen words: group L proves it. -/
def Stopped773 : Prop := ∀ q : ℝ, q ∈ Ioo 0 4 →
    ∀ (B : Ribbon) (G U I : Region) (f : SphereMap) (w v : Word),
      B.valid → endsFull B → B.sitsIn f G → w.ready → v.ready →
      IsClosed U → Disjoint U G → (∃ O, IsOpen O ∧ I = O ∩ U ∩ frontier G) → trueLanding U I B.model →
      (∀ᶠ r : ℝ in atTop, ∀ s : Side, B.chart (realPt (s.sign * r)) ∈ U ∨ -2 < w.cum s r) →
      (∀ (s : Side) (r t : ℝ), 0 ≤ r → 0 ≤ t → B.chart (realPt (s.sign * r)) ∈ B.endFlanks →
        B.access f (realPt (s.sign * r)) (realPt (s.sign * t)) → crit q < w.cum s r ∧ w.cum s r = v.cum s t) →
      supportAt (B.stopped U I B.chart q w) B.model ∧
        Equivalent (B.stopped U I B.chart q w) (B.stopped U I f q v)

/-- The side conditions of `Stopped773` for the ribbon `Z` of path `s`, with `U` the closed far edge. -/
def Side773 (I : AnnularCut) (q : ℝ) (s : Bool) (Z : Ribbon) (w : Word) (G : Region) (f : SphereMap) (v : Word) : Prop :=
  Z.valid ∧ endsFull Z ∧ Z.sitsIn f G ∧ w.ready ∧ v.ready ∧ Disjoint (closure I.oneEdge) G ∧
  (∃ O, IsOpen O ∧ I.receive s = O ∩ closure I.oneEdge ∩ frontier G) ∧
  trueLanding (closure I.oneEdge) (I.receive s) Z.model ∧
  (∀ᶠ r : ℝ in atTop, ∀ e : Side, Z.chart (realPt (e.sign * r)) ∈ closure I.oneEdge ∨ -2 < w.cum e r) ∧
  (∀ (e : Side) (r t : ℝ), 0 ≤ r → 0 ≤ t → Z.chart (realPt (e.sign * r)) ∈ Z.endFlanks →
    Z.access f (realPt (e.sign * r)) (realPt (e.sign * t)) → crit q < w.cum e r ∧ w.cum e r = v.cum e t)

/-- The reference law of a ribbon: the chord of `w` in the ribbon's own chart, stopped at the far edge. -/
def refLaw (I : AnnularCut) (q : ℝ) (s : Bool) (Z : Ribbon) (w : Word) : Measure Curve :=
  Z.stopped (closure I.oneEdge) (I.receive s) Z.chart q w

/-- The flanks of `Z` leave the base only into the receiver of path `s`. -/
def Trim (I : AnnularCut) (s : Bool) (Z : Ribbon) : Prop := Z.endFlanks ⊆ I.base ∪ I.receive s

/-- The sub-ribbons `N n` keep the model, chart ends and place of `Z`, are trimmed, and exhaust its landing event. -/
def Exhausts (I : AnnularCut) (s : Bool) (Z : Ribbon) (N : ℕ → Ribbon) : Prop :=
  (∀ n, (N n).valid ∧ ribbonFull (N n) (I.base ∪ I.oneEdge) ∧ (N n).outer ⊆ Z.outer ∧ (N n).model = Z.model ∧
    Trim I s (N n)) ∧ {A | lands I Z s A} = ⋃ n, {A | lands I (N n) s A}

/-- OPEN (planar, conformal; not checked at the corners of the far flank). A ribbon is exhausted by countably many
ribbons whose far flanks lie in the receiver. -/
theorem sub_ribbons (I : AnnularCut) (hI : I.marked) (hs : I.separated) (Z : Ribbon) (s : Bool) (hZ : Z.valid)
    (hR : ribbonFull Z (I.base ∪ I.oneEdge)) (hm : trueLanding I.oneEdge (I.receive s) Z.model)
    (hsub : Z.outer ⊆ I.strip) : ∃ N : ℕ → Ribbon, Exhausts I s Z N := by
  obtain ⟨N, hN, hends, hsec, hexh⟩ := IGBlueprint.Lib.N78_2Trim.exists_trim I s (I.receive_relOpen hI s) Z hZ
    hR.1.1 hR.2.1.2.1 hm hsub
  refine ⟨N, fun n => ?_, ?_⟩
  · obtain ⟨hv, hio, hinner, houter, hchart, hentry, hexit, hmodel, hfl, htrim⟩ := hN n
    refine ⟨hv, ⟨?_, ?_, ?_⟩, houter.le, hmodel, htrim⟩
    · obtain ⟨hopen, hev, hchord⟩ := hR.1
      refine ⟨hio, ?_, ?_⟩
      · rw [hchart]
        exact hends n hev
      · rw [hchart, hmodel]
        exact hchord
    · obtain ⟨-, hflR, ε, hε, h0, h1⟩ := hR.2.1
      obtain ⟨δ, hδ, h0', h1'⟩ := hsec n _ ε hε h0 h1
      refine ⟨hio, hfl.trans hflR, δ, hδ, ?_, ?_⟩
      · rw [hentry, hmodel]
        exact h0'
      · rw [hexit, hmodel]
        exact h1'
    · intro u hu h
      rw [hchart] at h ⊢
      rw [houter]
      exact hR.2.2 u hu (hfl h)
  · ext A
    rw [mem_iUnion]
    constructor
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨n, hn⟩ := hexh A h1 h2 h3
      obtain ⟨-, -, -, -, -, hentry, -⟩ := hN n
      exact ⟨n, h1.trans hentry.symm, hn, h3⟩
    · rintro ⟨n, h1, h2, h3⟩
      obtain ⟨-, -, hinner, -, -, hentry, -, -, hfl, -⟩ := hN n
      exact ⟨h1.trans hentry, h2.trans (union_subset_union hinner hfl), h3⟩

/-- OPEN. One word for each trimmed ribbon, a host chart for it, and the kernel read in the chamber's chart. For a
trimmed ribbon `C` of the second path: if the held path lies in a matched ribbon there are no pockets, the kernel on
the landing event is the chordal law of the last chamber re-marked at `C.exit`, and `C` sits in that chamber. -/
theorem chamber_data (I : AnnularCut) (p : PairParameters) (hp : p.good) (hI : I.marked) (hs : I.separated)
    (hm : I.outer.matched p) : ∃ W : Bool → Ribbon → Word, ∀ B C, matchPair I B C →
      (∀ s : Bool, let Z := if s then C else B
        Trim I s Z → IsFiniteMeasure (refLaw I p.q s Z (W s Z)) ∧ ∃ G f v, Side773 I p.q s Z (W s Z) G f v) ∧
      (Trim I true C → ∀ A J, lands I B false A → I.crossingKernel p A true J →
        ∃ G f v, Side773 I p.q true C (W true C) G f v ∧
          Equivalent (J.restrict {X | lands I C true X}) (C.stopped (closure I.oneEdge) (I.receive true) f p.q v)) ∧
      (Trim I false B → ∀ A J, lands I C true A → I.crossingKernel p A false J →
        ∃ G f v, Side773 I p.q false B (W false B) G f v ∧
          Equivalent (J.restrict {X | lands I B false X}) (B.stopped (closure I.oneEdge) (I.receive false) f p.q v)) := by
  sorry

/-- One finite measure with the null sets of a countable family. -/
theorem mix (m : ℕ → Measure Curve) (hm : ∀ n, IsFiniteMeasure (m n)) :
    ∃ M : Measure Curve, IsFiniteMeasure M ∧ (∀ E, MeasurableSet E → (M E = 0 ↔ ∀ n, m n E = 0)) ∧
      ∀ A, supportAt (m 0) A → supportAt M A := by
  have := hm
  set c : ℕ → ℝ≥0∞ := fun n => (2⁻¹ : ℝ≥0∞)^(n+1) * (1 + m n univ)⁻¹ with hc
  have c0 : ∀ n, c n ≠ 0 := fun n => mul_ne_zero (pow_ne_zero _ (by simp))
    (ENNReal.inv_ne_zero.mpr (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, measure_ne_top _ _⟩))
  have app : ∀ E, MeasurableSet E → Measure.sum (fun n => c n • m n) E = ∑' n, c n * m n E := by
    intro E hE
    rw [Measure.sum_apply _ hE]
    simp only [Measure.smul_apply, smul_eq_mul]
  have zero : ∀ E, MeasurableSet E → (Measure.sum (fun n => c n • m n) E = 0 ↔ ∀ n, m n E = 0) := by
    intro E hE
    rw [app E hE, ENNReal.tsum_eq_zero]
    exact forall_congr' fun n => by simp [c0 n]
  refine ⟨Measure.sum (fun n => c n • m n), ⟨?_⟩, zero, fun A h ε hε => ?_⟩
  · rw [app univ MeasurableSet.univ]
    have le : ∀ n, c n * m n univ ≤ (2⁻¹ : ℝ≥0∞)^(n+1) := by
      intro n
      have h1 : (1 + m n univ)⁻¹ * m n univ ≤ 1 :=
        le_trans (mul_le_mul' le_rfl le_add_self) (ENNReal.inv_mul_le_one _)
      simpa [hc, mul_assoc] using mul_le_mul' (le_refl ((2⁻¹ : ℝ≥0∞)^(n+1))) h1
    refine lt_of_le_of_lt (ENNReal.tsum_le_tsum le) ?_
    rw [ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv]
    exact ENNReal.mul_lt_top (by simp) (by simp)
  · obtain ⟨B, hB, sub, pos⟩ := h ε hε
    refine ⟨B, hB, sub, pos_iff_ne_zero.mpr fun e => pos.ne' ((zero B hB).mp e 0)⟩

/-- Null sets on a union of events are those of the family. -/
theorem equivalent_exhaust (J M : Measure Curve) (m : ℕ → Measure Curve) (L : Set Curve) (Ln : ℕ → Set Curve)
    (hL : L = ⋃ n, Ln n) (hM : ∀ E, MeasurableSet E → (M E = 0 ↔ ∀ n, m n E = 0))
    (h : ∀ n, Equivalent (J.restrict (Ln n)) (m n)) : Equivalent (J.restrict L) M := by
  have key : ∀ E, MeasurableSet E → (J.restrict L E = 0 ↔ ∀ n, J.restrict (Ln n) E = 0) := by
    intro E hE
    simp only [Measure.restrict_apply hE]
    rw [hL, inter_iUnion, measure_iUnion_null_iff]
  refine ⟨Measure.AbsolutelyContinuous.mk fun E hE z => ?_, Measure.AbsolutelyContinuous.mk fun E hE z => ?_⟩
  · exact (key E hE).mpr fun n => (h n).1 ((hM E hE).mp z n)
  · exact (hM E hE).mpr fun n => (h n).2 ((key E hE).mp z n)

/-- OPEN. Full support: every crossing partner of the held path is in the support. -/
theorem kernel_support (I : AnnularCut) (p : PairParameters) (hp : p.good) (hI : I.marked) (hs : I.separated)
    (hm : I.outer.matched p) (h773 : Stopped773) (A : Curve) (s : Bool) (J : Measure Curve) (h : I.crossingKernel p A s J)
    (X : Curve) (hX : I.crossing (if s then (A, X) else (X, A))) : supportAt J X := by
  sorry

/-- Locality: inside a ribbon away from the held path, the law is equivalent to a fixed reference. -/
theorem kernel_local (I : AnnularCut) (p : PairParameters) (hp : p.good) (hI : I.marked) (hs : I.separated)
    (hm : I.outer.matched p) (h773 : Stopped773) :
    ∃ M : Bool → Ribbon → Measure Curve, ∀ B C, matchPair I B C →
      (IsFiniteMeasure (M false B) ∧ IsFiniteMeasure (M true C) ∧
        supportAt (M false B) B.model ∧ supportAt (M true C) C.model) ∧
      (∀ A J, lands I B false A → I.crossingKernel p A true J →
        Equivalent (J.restrict {X | lands I C true X}) (M true C)) ∧
      (∀ A J, lands I C true A → I.crossingKernel p A false J →
        Equivalent (J.restrict {X | lands I B false X}) (M false B)) := by
  classical
  obtain ⟨W, hW⟩ := chamber_data I p hp hI hs hm
  have use : ∀ (s : Bool) (Z : Ribbon) (w : Word) (G : Region) (f : SphereMap) (v : Word),
      Side773 I p.q s Z w G f v → supportAt (refLaw I p.q s Z w) Z.model ∧
        Equivalent (refLaw I p.q s Z w) (Z.stopped (closure I.oneEdge) (I.receive s) f p.q v) := by
    intro s Z w G f v ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩
    exact h773 p.q hp.1 Z G (closure I.oneEdge) (I.receive s) f w v a1 a2 a3 a4 a5 isClosed_closure a6 a7 a8 a9 a10
  let N : Bool → Ribbon → ℕ → Ribbon := fun s Z =>
    if h : ∃ N, Exhausts I s Z N then h.choose else fun _ => Z
  let R : Bool → Ribbon → ℕ → Measure Curve := fun s Z n => refLaw I p.q s (N s Z n) (W s (N s Z n))
  have mixed : ∀ s Z, ∃ M : Measure Curve, (∀ n, IsFiniteMeasure (R s Z n)) → IsFiniteMeasure M ∧
      (∀ E, MeasurableSet E → (M E = 0 ↔ ∀ n, R s Z n E = 0)) ∧ ∀ A, supportAt (R s Z 0) A → supportAt M A := by
    intro s Z
    by_cases h : ∀ n, IsFiniteMeasure (R s Z n)
    · obtain ⟨M, hM⟩ := mix _ h
      exact ⟨M, fun _ => hM⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose M hM using mixed
  refine ⟨M, fun B C h => ?_⟩
  obtain ⟨vB, vC, fB, fC, sub, dis, self, cross⟩ := h
  have sB : B.outer ⊆ I.strip := subset_union_left.trans sub
  have sC : C.outer ⊆ I.strip := subset_union_right.trans sub
  have eB : Exhausts I false B (N false B) := by
    have e := sub_ribbons I hI hs B false vB fB ⟨cross.2.1, fun _ h => h.1, (cross.1.1 false).2.2.2.2.1⟩ sB
    simp only [N, dif_pos e]
    exact e.choose_spec
  have eC : Exhausts I true C (N true C) := by
    have e := sub_ribbons I hI hs C true vC fC ⟨cross.2.2, fun _ h => h.1, (cross.1.1 true).2.2.2.2.1⟩ sC
    simp only [N, dif_pos e]
    exact e.choose_spec
  have pairB : ∀ n, matchPair I (N false B n) C := by
    intro n
    obtain ⟨v, f, o, md, -⟩ := eB.1 n
    exact ⟨v, vC, f, fC, union_subset (o.trans sB) sC, fun j => (dis j).mono_left o,
      fun j hj => ⟨(self j hj).1.mono o (image_mono o), (self j hj).2⟩, by rw [md]; exact cross⟩
  have pairC : ∀ n, matchPair I B (N true C n) := by
    intro n
    obtain ⟨v, f, o, md, -⟩ := eC.1 n
    exact ⟨vB, v, fB, f, union_subset sB (o.trans sC), fun j => (dis j).mono_right (image_mono o),
      fun j hj => ⟨(self j hj).1, (self j hj).2.mono o (image_mono o)⟩, by rw [md]; exact cross⟩
  have hostB : ∀ n, IsFiniteMeasure (R false B n) ∧
      ∃ G f v, Side773 I p.q false (N false B n) (W false (N false B n)) G f v :=
    fun n => (hW _ _ (pairB n)).1 false (eB.1 n).2.2.2.2
  have hostC : ∀ n, IsFiniteMeasure (R true C n) ∧
      ∃ G f v, Side773 I p.q true (N true C n) (W true (N true C n)) G f v :=
    fun n => (hW _ _ (pairC n)).1 true (eC.1 n).2.2.2.2
  have MB := hM false B fun n => (hostB n).1
  have MC := hM true C fun n => (hostC n).1
  have supp : ∀ s Z, Exhausts I s Z (N s Z) →
      (∃ G f v, Side773 I p.q s (N s Z 0) (W s (N s Z 0)) G f v) → supportAt (R s Z 0) Z.model := by
    intro s Z e ⟨G, f, v, k⟩
    have h := (use _ _ _ _ _ _ k).1
    rwa [(e.1 0).2.2.2.1] at h
  refine ⟨⟨MB.1, MC.1, MB.2.2 _ (supp _ _ eB (hostB 0).2), MC.2.2 _ (supp _ _ eC (hostC 0).2)⟩,
    fun A J hA hJ => ?_, fun A J hA hJ => ?_⟩
  · refine equivalent_exhaust J _ _ _ _ eC.2 MC.2.1 fun n => ?_
    obtain ⟨G, f, v, k, e⟩ := (hW _ _ (pairC n)).2.1 (eC.1 n).2.2.2.2 A J hA hJ
    have u := (use _ _ _ _ _ _ k).2
    exact ⟨e.1.trans u.2, u.1.trans e.2⟩
  · refine equivalent_exhaust J _ _ _ _ eB.2 MB.2.1 fun n => ?_
    obtain ⟨G, f, v, k, e⟩ := (hW _ _ (pairB n)).2.2 (eB.1 n).2.2.2.2 A J hA hJ
    have u := (use _ _ _ _ _ _ k).2
    exact ⟨e.1.trans u.2, u.1.trans e.2⟩

/-- Measurability of the landing event (proof of igx-s3). -/
theorem measurableSet_lands (I : AnnularCut) (hI : I.marked) (B : Ribbon) (s : Bool) (hB : B.valid)
    (hR : ribbonFull B (I.base ∪ I.oneEdge)) : MeasurableSet {A | lands I B s A} := by
  have : BorelSpace Sph := ⟨rfl⟩
  obtain ⟨hC, hio, hcl, hfl, -, hst, -, htr⟩ := hB
  have hV : IsOpen B.inner := hR.1.1
  have hW : IsOpen B.outer := hC.1.1.2.1.1
  have hFW : Disjoint B.endFlanks B.outer := Set.disjoint_left.2 fun x hx hxW =>
    (hW.frontier_eq ▸ hfl hx).2 hxW
  have hz0 : B.entry ∈ closure B.inner := by
    have h1 : (0 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
      rw [closure_Ioo zero_ne_one]; exact left_mem_Icc.2 zero_le_one
    have h2 := image_closure_subset_closure_image (IGBlueprint.QLands.continuous_run' B.model)
      (mem_image_of_mem B.model.run h1)
    have h3 : B.model.run 0 = B.entry := hst
    rw [← h3]
    exact closure_mono htr h2
  have hE : MeasurableSet I.oneEdge := by
    obtain ⟨K, hK, hKe⟩ := IGBlueprint.QLands.line_sigmaCompact I.modulus
    rw [show I.oneEdge = ⋃ n, K n from hKe.symm]
    exact MeasurableSet.iUnion fun n => (hK n).isClosed.measurableSet
  obtain ⟨O, hO, hOe⟩ := I.receive_relOpen hI s
  have hJm : MeasurableSet (I.receive s) := by
    rw [hOe]; exact hO.measurableSet.inter hE
  have hJE : I.receive s ⊆ I.oneEdge := by
    rw [hOe]; exact inter_subset_right
  exact IGBlueprint.QLands.measurableSet_landing (m := I.modulus) rfl hV hW hio hcl hFW hR.2.1.2.1
    hz0 hJm hJE


/-! ### Assembly -/

/-- One kernel for both laws. -/
theorem common_kernel (I : AnnularCut) (p : PairParameters) (hp : p.good) (hI : I.marked) (hs : I.separated)
    (hm : I.outer.matched p) (P Q : Measure DirectedPair) (F G : DirectedPair → Curve) (s : Bool)
    (hP : Conditional P F G (fun A => I.crossingKernel p A s))
    (hQ : Conditional Q F G (fun A => I.crossingKernel p A s)) :
    ∃ K, Given P F G K ∧ Given Q F G K ∧ (∀ᵐ A ∂P.map F, I.crossingKernel p A s (K A)) ∧
      ∀ᵐ A ∂Q.map F, I.crossingKernel p A s (K A) := by
  obtain ⟨K1, h1, h1'⟩ := hP
  obtain ⟨K2, h2, h2'⟩ := hQ
  set K : Curve → Measure Curve := fun A => Classical.epsilon (I.crossingKernel p A s) with hK
  have pick : ∀ A J, I.crossingKernel p A s J → J = K A := fun A J h =>
    kernel_unique I p hp hI hs hm A s J (K A) h (Classical.epsilon_spec ⟨J, h⟩)
  have e1 : K1 =ᵐ[P.map F] K := by filter_upwards [h1'] with A hA using pick A _ hA
  have e2 : K2 =ᵐ[Q.map F] K := by filter_upwards [h2'] with A hA using pick A _ hA
  have change : ∀ (R : Measure DirectedPair) (K0 : Curve → Measure Curve), K0 =ᵐ[R.map F] K →
      Given R F G K0 → Given R F G K := by
    intro R K0 e ⟨a, b, c, d, f⟩
    refine ⟨a, b, c.congr e, ?_, fun A B hA hB => ?_⟩
    · filter_upwards [d, e] with x hx hx'
      rwa [← hx']
    · rw [f A B hA hB]
      refine lintegral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [ae_of_ae_map a e] with ω hω
      rw [hω]
  refine ⟨K, change P K1 e1 h1, change Q K2 e2 h2, ?_, ?_⟩
  · filter_upwards [h1', e1] with A hA hA'
    rwa [← hA']
  · filter_upwards [h2', e2] with A hA hA'
    rwa [← hA']

theorem n78_2 (I : AnnularCut) (p : PairParameters) (hp : p.good)
    (hI : I.marked) (hs : I.separated) (hm : I.outer.matched p) (h773 : Stopped773) :
    ∀ P Q : Measure DirectedPair, I.twoRules p P → I.twoRules p Q → P = Q := by
  intro P Q ⟨hPp, hPc, hP2, hP1⟩ ⟨hQp, hQc, hQ2, hQ1⟩
  obtain ⟨K, gPK, gQK, sPK, sQK⟩ := common_kernel I p hp hI hs hm P Q _ _ true hP2 hQ2
  obtain ⟨L, gPL, gQL, sPL, sQL⟩ := common_kernel I p hp hI hs hm P Q _ _ false hP1 hQ1
  refine eq_of_common P Q K L gPK gQK gPL gQL fun F h1 h2 hb => ?_
  set R := (2⁻¹ : ℝ≥0∞) • P + (2⁻¹ : ℝ≥0∞) • Q with hR
  have hRp : IsProbabilityMeasure R := ⟨by
    simp [hR, measure_univ, ENNReal.inv_two_add_inv_two]⟩
  have gRK : Given R Prod.fst Prod.snd K := given_mean P Q _ _ K measurable_fst gPK gQK
  have gRL : Given R Prod.snd Prod.fst L := given_mean P Q _ _ L measurable_snd gPL gQL
  have mapmean : ∀ G : DirectedPair → Curve, Measurable G →
      R.map G = (2⁻¹ : ℝ≥0∞) • P.map G + (2⁻¹ : ℝ≥0∞) • Q.map G := by
    intro G hG
    rw [hR, Measure.map_add _ _ hG, Measure.map_smul, Measure.map_smul]
    all_goals exact hG.aemeasurable
  have both : ∀ (G : DirectedPair → Curve), Measurable G → ∀ q : Curve → Prop,
      (∀ᵐ A ∂P.map G, q A) → (∀ᵐ A ∂Q.map G, q A) → ∀ᵐ A ∂R.map G, q A := by
    intro G hG q a b
    rw [mapmean G hG]
    exact ae_add_measure_iff.2 ⟨Measure.ae_smul_measure a _, Measure.ae_smul_measure b _⟩
  have sRK := both _ measurable_fst (fun A => I.crossingKernel p A true (K A)) sPK sQK
  have sRL := both _ measurable_snd (fun A => I.crossingKernel p A false (L A)) sPL sQL
  have hRc : ∀ᵐ x ∂R, I.crossing x :=
    ae_add_measure_iff.2 ⟨Measure.ae_smul_measure hPc _, Measure.ae_smul_measure hQc _⟩
  obtain ⟨M, hM⟩ := kernel_local I p hp hI hs hm h773
  have hsupp : matchSupport R I M := by
    refine ⟨⟨L, gRL, ?_⟩, ⟨K, gRK, ?_⟩, fun B C hBC => ?_⟩
    · filter_upwards [sRL] with A hA X hX
      exact kernel_support I p hp hI hs hm h773 A false _ hA X hX
    · filter_upwards [sRK] with A hA X hX
      exact kernel_support I p hp hI hs hm h773 A true _ hA X hX
    obtain ⟨⟨f1, f2, s1, s2⟩, loc1, loc2⟩ := hM B C hBC
    refine ⟨f1, f2, s1, s2, fun hpos => ?_⟩
    have mS := measurableSet_lands I hI B false hBC.1 hBC.2.2.1
    have mT := measurableSet_lands I hI C true hBC.2.1 hBC.2.2.2.1
    have e : {x : DirectedPair | lands I B false x.1 ∧ lands I C true x.2}
        = {A | lands I B false A} ×ˢ {A | lands I C true A} := rfl
    rw [e] at hpos ⊢
    refine equivalent_rect gRK gRL mS mT (M false B) (M true C) ?_ ?_ ?_
    · filter_upwards [sRK] with A hA hS
      exact loc1 A _ hS hA
    · filter_upwards [sRL] with A hA hT
      exact loc2 A _ hT hA
    · obtain ⟨E, -, hE, h0⟩ := hpos
      exact h0.trans_le (measure_mono hE)
  have h77 := IGBlueprint.Lib.N77_4Second.second_half R I M hRp hI hs
    (fun s => IGBlueprint.AnnularCut.receive_connected I hI s) hRc hsupp
  exact h77.1 F ⟨h1, h2, hb⟩

end IGBlueprint.Root782

end
end Root

#print axioms IGBlueprint.Root782.sub_ribbons
