import IGBlueprint.Lib.N15_1Gaps
import IGBlueprint.Lib.N17_2Big
import IGBlueprint.S77OrderedData
import IGBlueprint.S77SupportData
import IGBlueprint.Lib.N79_2Edge
import IGBlueprint.Lib.N78_2Chamber1
import IGBlueprint.Lib.N78_2Mark
import IGBlueprint.Lib.N78_2Sits
import IGBlueprint.Lib.N77_4Edge
import IGBlueprint.Lib.N77_4Arc
import IGBlueprint.Lib.N29_1X
import IGBlueprint.Lib.N77_4Narrow
import IGBlueprint.Lib.N77_4Band
import IGBlueprint.Lib.N77_4DeformCover
import IGBlueprint.Lib.N17_2Window
import IGBlueprint.Lib.N4_3Rep
import IGBlueprint.Lib.N27_1PrefixState
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.CurveMeasCore
import IGBlueprint.Lib.N6_3OpeningSegment
import IGBlueprint.Lib.N31_6
import IGBlueprint.Lib.SphereTopology
import IGBlueprint.S76LimitData
import IGBlueprint.S29ConesData
import IGBlueprint.S29BanksData
import IGBlueprint.S30AccessData
import IGBlueprint.S60ShoreData
import IGBlueprint.Lib.N77_2FinCuts
import IGBlueprint.Lib.N29_11FinLine
import IGBlueprint.Lib.N77_4DeformCurve
import IGBlueprint.Lib.N47_2FinRnd
import IGBlueprint.Lib.N59_2FinBase
import IGBlueprint.Lib.N30_2Trace
import IGBlueprint.Walk
import IGBlueprint.Lib.N5_2FinI
import IGBlueprint.Lib.N15_1Simple
import IGBlueprint.Pockets
import IGBlueprint.Lib.N1_2Mark
import IGBlueprint.Lib.N17_2Step
import IGBlueprint.Traversals
import IGBlueprint.Curves
import IGBlueprint.Geometry
import IGBlueprint.Lib.N1_1LiftMeas
import IGBlueprint.Lib.N15_8FinTarget
import IGBlueprint.Lib.N15_8FinReach
import IGBlueprint.Lib.N15_8FinFirst
import IGBlueprint.Lib.N9_4FinLnd
import IGBlueprint.Lib.N8_3FinEnd
import IGBlueprint.Lib.N5_2FiniteSimple
import IGBlueprint.Lib.N11_1FinFinA
import IGBlueprint.Lib.N29_6Plain
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N37_3MC
import IGBlueprint.Lib.N11_3FinStpB
import IGBlueprint.Lib.N8_1FinFit
import IGBlueprint.Lib.N11_1FinFinD
import IGBlueprint.Lib.N7_1Heights
import IGBlueprint.Lib.N5_2FinL
import IGBlueprint.Lib.N61_1B
import IGBlueprint.Lib.N14_1Cum
import IGBlueprint.Lib.N15_1
import IGBlueprint.Lib.N17_1FinScale
import IGBlueprint.Lib.N61_1F
import IGBlueprint.Lib.N61_1U
import IGBlueprint.Lib.N15_3Mirror
import IGBlueprint.Lib.N15_3Up
import IGBlueprint.Lib.N1_1DilStage
import IGBlueprint.Lib.N9_4Mirror
import IGBlueprint.Lib.N60_4FinCvr
import IGBlueprint.Lib.N14_1OpeningMatch
import IGBlueprint.Lib.N14_1Pair
import IGBlueprint.Lib.N28_2AccessBoundary
import IGBlueprint.Lib.N21_3ExtLog
import IGBlueprint.Lib.N27_4_DiskAtlas
import IGBlueprint.Lib.N14_1RecordRead
import IGBlueprint.Lib.N1_1Prefix
import IGBlueprint.Lib.N1_1Join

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

section N78_LastChamber

/-!
# Node 78.2: the chamber which reaches the far edge

Two proper lines `β ≤ γ` cross the strip `0 < re < m` and end in horizontal rays at the heights
`h0 < h1`.  A chamber is a component of the strip cut by both lines which has a disk model.

* `Pocket.unique`: at most one chamber between the two lines reaches the far edge.
* `Pocket.no_later`: if the closure of that chamber contains a common point of the two lines, then
  the two lines have no later common point.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex

namespace IGBlueprint.Lib.N78_LastChamber

open IGBlueprint
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin (Below)

/-- A proper line which ends in the horizontal ray at height `h` beyond `re = m`. -/
structure Bank (m h : ℝ) (β : ℝ → ℂ) : Prop where
  line : ProperLine β
  far : ∀ z : ℂ, m ≤ z.re → (z ∈ range β ↔ z.im = h)
  bdd : ∃ M : ℝ, ∀ t, (β t).im < M ∧ -M < (β t).im

structure Pocket (m h0 h1 : ℝ) (β γ : ℝ → ℂ) (U : Set Sph) : Prop where
  strip : U ⊆ pt '' {z : ℂ | z.re ∈ Ioo 0 m}
  comp : ∀ W : Set ℂ, IsPreconnected W → W ⊆ {z : ℂ | z.re ∈ Ioo 0 m} \ (range β ∪ range γ) →
    (pt '' W ∩ U).Nonempty → pt '' W ⊆ U
  free : ∀ z : ℂ, pt z ∈ U → z ∉ range β ∧ z ∉ range γ
  model : ∃ k : ℂ → Sph, ContinuousOn k (closedBall 0 1) ∧ InjOn k (closedBall 0 1) ∧
    k '' ball 0 1 = U
  heights : ∀ z : ℂ, z.re = m → pt z ∈ closure U → z.im ∈ Icc h0 h1
  reaches : ∃ z : ℂ, z.re = m ∧ pt z ∈ closure U

theorem closed_range {f : ℝ → ℂ} (hf : ProperLine f) : IsClosed (range f) := by
  obtain ⟨hU, hD, -, hcov, -⟩ := hf.sides
  have e : range f = (upSet f ∪ downSet f)ᶜ := by rw [hcov, compl_compl]
  rw [e]
  exact (hU.union hD).isClosed_compl

theorem embedding {f : ℝ → ℂ} (hf : ProperLine f) : IsEmbedding f := by
  have h1 : Tendsto f (cocompact ℝ) (cocompact ℂ) := by
    rw [cocompact_eq_atBot_atTop, ← Metric.cobounded_eq_cocompact,
      ← tendsto_norm_atTop_iff_cobounded, tendsto_sup]
    refine ⟨?_, ?_⟩
    · exact tendsto_atTop_mono (fun t => (neg_le_abs _).trans (abs_re_le_norm (f t)))
        (tendsto_neg_atBot_atTop.comp hf.lo)
    · exact tendsto_atTop_mono (fun t => (le_abs_self _).trans (abs_re_le_norm (f t))) hf.hi
  have h2 : IsProperMap f := isProperMap_iff_tendsto_cocompact.2 ⟨hf.cont, h1⟩
  exact (IsClosedEmbedding.of_continuous_injective_isClosedMap hf.cont hf.inj
    h2.isClosedMap).isEmbedding

theorem mem_up {f : ℝ → ℂ} (hf : ProperLine f) {z : ℂ} {M : ℝ} (hM : ∀ t, (f t).im < M)
    (hv : ∀ ζ : ℂ, ζ.re = z.re → z.im ≤ ζ.im → ζ ∉ range f) : z ∈ upSet f := by
  obtain ⟨-, -, -, -, -, -, ⟨Y, hY⟩, -⟩ := hf.sides
  refine (?_ : ∀ᶠ y : ℝ in atTop, z ∈ connectedComponentIn (range f)ᶜ (y * I))
  filter_upwards [eventually_ge_atTop M, eventually_ge_atTop z.im] with y hy hyz
  set V : Set ℂ := {ζ | ζ.re = z.re ∧ z.im ≤ ζ.im} with hV
  set H : Set ℂ := {ζ | M ≤ ζ.im} with hH
  have cV : Convex ℝ V :=
    (convex_hyperplane reLm.isLinear z.re).inter (convex_halfSpace_im_ge z.im)
  have cH : Convex ℝ H := convex_halfSpace_im_ge M
  have h1 : IsPreconnected (V ∪ H) := by
    refine IsPreconnected.union' ⟨(z.re : ℂ) + max M z.im * I, ?_⟩ cV.isPreconnected
      cH.isPreconnected
    refine ⟨⟨by simp, by simp⟩, by simp [hH]⟩
  have h2 : V ∪ H ⊆ (range f)ᶜ := by
    rintro ζ (h | h)
    · exact hv ζ h.1 h.2
    · rintro ⟨t, rfl⟩
      exact absurd (hM t) (not_lt.2 h)
  exact h1.subset_connectedComponentIn (Or.inr (by simpa [hH] using hy)) h2
    (Or.inl ⟨rfl, le_rfl⟩)

/-- Right of `re = m`, above every point of the line. -/
theorem mem_up_far {f : ℝ → ℂ} (hf : ProperLine f) {m h : ℝ} {M : ℝ} (hM : ∀ t, (f t).im < M)
    (hfar : ∀ ζ ∈ range f, m ≤ ζ.re → ζ.im ≤ h) {z : ℂ} (hz : m ≤ z.re) (hy : h < z.im) :
    z ∈ upSet f :=
  mem_up hf hM fun ζ e1 e2 hζ => absurd (hfar ζ hζ (e1 ▸ hz)) (not_le.2 (hy.trans_le e2))

section Pocket

variable {m h0 h1 : ℝ} {β γ : ℝ → ℂ} {U U' : Set Sph}

theorem preconnected_model (P : Pocket m h0 h1 β γ U) : IsPreconnected U := by
  obtain ⟨k, kc, -, rfl⟩ := P.model
  exact (convex_ball (0 : ℂ) 1).isPreconnected.image _ (kc.mono ball_subset_closedBall)

theorem closure_model {k : ℂ → Sph} (kc : ContinuousOn k (closedBall 0 1))
    (e : k '' ball 0 1 = U) : closure U ⊆ k '' closedBall 0 1 := by
  refine closure_minimal ?_ ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn kc).isClosed
  rw [← e]
  exact image_mono ball_subset_closedBall

theorem image_closed_sub {k : ℂ → Sph} (kc : ContinuousOn k (closedBall 0 1))
    (e : k '' ball 0 1 = U) : k '' closedBall 0 1 ⊆ closure U := by
  have hc : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball _ one_ne_zero
  rw [← e, ← hc]
  exact (hc ▸ kc).image_closure

theorem re_le (P : Pocket m h0 h1 β γ U) {z : ℂ} (hz : pt z ∈ closure U) : z.re ∈ Icc 0 m := by
  have h1 : pt z ∈ closure (pt '' {z : ℂ | z.re ∈ Ioo 0 m}) := closure_mono P.strip hz
  have h2 : z ∈ closure {z : ℂ | z.re ∈ Ioo 0 m} := by
    have e : IsEmbedding pt := OnePoint.isOpenEmbedding_coe.isEmbedding
    rw [e.closure_eq_preimage_closure_image]
    exact h1
  have h3 : closure {z : ℂ | z.re ∈ Ioo 0 m} ⊆ {z : ℂ | z.re ∈ Icc 0 m} :=
    closure_minimal (fun z hz => Ioo_subset_Icc_self hz) (isClosed_Icc.preimage continuous_re)
  exact h3 h2

/-- A boundary point off both lines and inside the strip is not a point of the closure. -/
theorem mem_of_closure (P : Pocket m h0 h1 β γ U) (lb : ProperLine β) (lg : ProperLine γ) {z : ℂ}
    (hz : pt z ∈ closure U) (hs : z.re ∈ Ioo 0 m) (nb : z ∉ range β) (ng : z ∉ range γ) :
    pt z ∈ U := by
  have ho : IsOpen ({z : ℂ | z.re ∈ Ioo 0 m} \ (range β ∪ range γ)) :=
    (isOpen_Ioo.preimage continuous_re).sdiff ((closed_range lb).union (closed_range lg))
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 ho z ⟨hs, fun h => h.elim nb ng⟩
  have hn : pt '' ball z r ∈ 𝓝 (pt z) :=
    (OnePoint.isOpenMap_coe _ isOpen_ball).mem_nhds ⟨z, mem_ball_self hr, rfl⟩
  have h := P.comp _ (convex_ball z r).isPreconnected hb (mem_closure_iff_nhds.1 hz _ hn)
  exact h ⟨z, mem_ball_self hr, rfl⟩

/-- A corner of the far edge is not the only point of the far edge in the closure. -/
theorem interior_height (P : Pocket m h0 h1 β γ U) (hm : 0 < m) (h01 : h0 < h1)
    (lb : ProperLine β) (lg : ProperLine γ) {lam mu : ℝ → ℂ} {hl hmu : ℝ}
    (L : Bank m hl lam) (M : Bank m hmu mu) (ne : hl ≠ hmu) (hcl : hl = h0 ∨ hl = h1)
    (hsplit : range β ∪ range γ = range lam ∪ range mu) {z : ℂ} (zm : z.re = m) (zh : z.im = hl)
    (hz : pt z ∈ closure U) : ∃ w : ℂ, w.re = m ∧ w.im ∈ Ioo h0 h1 ∧ pt w ∈ closure U := by
  by_contra hno
  obtain ⟨k, kc, ki, ke⟩ := P.model
  obtain ⟨x0, hx0, e0⟩ := closure_model kc ke hz
  have zU : pt z ∉ U := fun h => by
    obtain ⟨w, hw, e⟩ := P.strip h
    have : w = z := OnePoint.coe_injective e
    exact absurd (this ▸ hw.2) (by rw [zm]; exact lt_irrefl _)
  have x0s : ‖x0‖ = 1 := by
    refine le_antisymm (by simpa using hx0) (not_lt.1 fun h => zU ?_)
    rw [← e0, ← ke]
    exact mem_image_of_mem _ (by simpa using h)
  set σ : ℝ → ℂ := fun θ => x0 * exp (θ * I) with hσ
  have σn : ∀ θ, ‖σ θ‖ = 1 := fun θ => by
    rw [hσ]; simp only [norm_mul, x0s, norm_exp_ofReal_mul_I, one_mul]
  have σm : ∀ θ, σ θ ∈ closedBall (0 : ℂ) 1 := fun θ => by simp [σn θ]
  have σ0 : σ 0 = x0 := by simp [hσ]
  have σc : Continuous σ := by rw [hσ]; fun_prop
  have kσ : Continuous fun θ => k (σ θ) := kc.comp_continuous σc σm
  have zl : z ∈ range lam := (L.far z (le_of_eq zm.symm)).2 zh
  have zmu : z ∉ range mu := fun h => ne (zh.symm.trans ((M.far z (le_of_eq zm.symm)).1 h))
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1
    ((closed_range M.line).isOpen_compl.inter
      (isOpen_lt (continuous_const (y := (0 : ℝ))) continuous_re)) z
    ⟨zmu, by show (0 : ℝ) < z.re; rw [zm]; exact hm⟩
  set r' := min r (h1 - h0) with hr'
  have r'0 : 0 < r' := lt_min hr (sub_pos.2 h01)
  have hn : ∀ᶠ θ in 𝓝 (0 : ℝ), k (σ θ) ∈ pt '' ball z r' := by
    refine kσ.continuousAt.preimage_mem_nhds ?_
    rw [σ0, e0]
    exact (OnePoint.isOpenMap_coe _ isOpen_ball).mem_nhds ⟨z, mem_ball_self r'0, rfl⟩
  obtain ⟨ε, hε, hε'⟩ := Metric.eventually_nhds_iff.1 hn
  set δ := min (ε / 2) 1 with hδ
  have δ0 : 0 < δ := lt_min (half_pos hε) one_pos
  have hin : ∀ θ ∈ Icc (-δ) δ, ∃ ζ ∈ range lam, pt ζ = k (σ θ) ∧ ζ ∈ ball z r' := by
    intro θ hθ
    have d : dist θ 0 < ε := by
      rw [Real.dist_eq, sub_zero]
      exact ((abs_le.2 hθ).trans (min_le_left _ _)).trans_lt (half_lt_self hε)
    obtain ⟨ζ, hζ, e⟩ := hε' d
    refine ⟨ζ, ?_, e, hζ⟩
    have zc : pt ζ ∈ closure U := e ▸ image_closed_sub kc ke (mem_image_of_mem _ (σm θ))
    have ζmu : ζ ∉ range mu := (hb (ball_subset_ball (min_le_left _ _) hζ)).1
    have ζre : 0 < ζ.re := (hb (ball_subset_ball (min_le_left _ _) hζ)).2
    by_cases hre : ζ.re < m
    · have ζU : pt ζ ∉ U := by
        intro h
        rw [e, ← ke] at h
        obtain ⟨x, hx, ex⟩ := h
        have : x = σ θ := ki (ball_subset_closedBall hx) (σm θ) ex
        rw [this, mem_ball_zero_iff, σn] at hx
        exact lt_irrefl _ hx
      by_contra ζl
      have : ζ ∉ range β ∪ range γ := by
        rw [hsplit]; exact fun h => h.elim ζl ζmu
      exact ζU (mem_of_closure P lb lg zc ⟨ζre, hre⟩ (fun h => this (Or.inl h))
        fun h => this (Or.inr h))
    · have ζm : ζ.re = m := le_antisymm (re_le P zc).2 (not_lt.1 hre)
      have hy := P.heights ζ ζm zc
      by_cases hint : ζ.im ∈ Ioo h0 h1
      · exact absurd ⟨ζ, ζm, hint, zc⟩ hno
      have : ζ.im = hl := by
        have hd : |ζ.im - z.im| < h1 - h0 := by
          have := abs_im_le_norm (ζ - z)
          rw [sub_im] at this
          rw [mem_ball, dist_eq_norm] at hζ
          exact this.trans_lt (hζ.trans_le (min_le_right _ _))
        have ends : ζ.im = h0 ∨ ζ.im = h1 := by
          rcases eq_or_lt_of_le hy.1 with a | a
          · exact Or.inl a.symm
          rcases eq_or_lt_of_le hy.2 with b | b
          · exact Or.inr b
          exact absurd ⟨a, b⟩ hint
        rw [abs_lt, zh] at hd
        rcases ends with a | a <;> rcases hcl with b | b <;> rw [a, b] at hd ⊢
        · linarith [hd.1]
        · linarith [hd.2]
      exact (L.far ζ (le_of_eq ζm.symm)).2 this
  -- the preimages along the line
  let e := (embedding L.line).toHomeomorph
  have hrange : ∀ θ : Icc (-δ) δ, value (k (σ θ.1)) ∈ range lam ∧
      pt (value (k (σ θ.1))) = k (σ θ.1) := by
    intro θ
    obtain ⟨ζ, a, b, -⟩ := hin θ.1 θ.2
    have : value (k (σ θ.1)) = ζ := by rw [← b]; rfl
    rw [this]; exact ⟨a, b⟩
  have vc : Continuous fun θ : Icc (-δ) δ => value (k (σ θ.1)) := by
    have e' : IsEmbedding pt := OnePoint.isOpenEmbedding_coe.isEmbedding
    rw [e'.continuous_iff]
    have : (pt ∘ fun θ : Icc (-δ) δ => value (k (σ θ.1))) = fun θ => k (σ θ.1) :=
      funext fun θ => (hrange θ).2
    rw [this]
    exact kσ.comp continuous_subtype_val
  set τ : Icc (-δ) δ → ℝ := fun θ => e.symm ⟨value (k (σ θ.1)), (hrange θ).1⟩ with hτ
  have τc : Continuous τ := e.symm.continuous.comp (vc.subtype_mk _)
  have τl : ∀ θ, lam (τ θ) = value (k (σ θ.1)) := fun θ => by
    have := e.apply_symm_apply ⟨value (k (σ θ.1)), (hrange θ).1⟩
    exact congrArg Subtype.val this
  set T : ℝ → ℝ := fun θ => τ (projIcc (-δ) δ (by linarith) θ) with hT
  have Tc : Continuous T := τc.comp continuous_projIcc
  have Tv : ∀ θ (hθ : θ ∈ Icc (-δ) δ), T θ = τ ⟨θ, hθ⟩ := fun θ hθ => by
    rw [hT]; simp only [projIcc_of_mem _ hθ]
  have Tl : ∀ θ ∈ Icc (-δ) δ, pt (lam (T θ)) = k (σ θ) := fun θ hθ => by
    rw [Tv θ hθ, τl]; exact (hrange ⟨θ, hθ⟩).2
  have σinj : InjOn σ (Icc (-δ) δ) := by
    intro a ha b hb' hab
    have x0n : x0 ≠ 0 := norm_ne_zero_iff.1 (by rw [x0s]; exact one_ne_zero)
    have h := mul_left_cancel₀ x0n hab
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h
    have him := congrArg Complex.im hn
    simp at him
    have d1 : δ ≤ 1 := min_le_right _ _
    have b1 : |a - b| ≤ 2 := by
      rw [abs_le]; constructor <;> linarith [ha.1, ha.2, hb'.1, hb'.2]
    have n0 : n = 0 := by
      by_contra n0
      have n1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs n0
      have : a - b = n * (2 * Real.pi) := by linarith
      rw [this, abs_mul, abs_of_pos Real.two_pi_pos] at b1
      nlinarith [Real.pi_gt_three]
    rw [n0] at him; simpa using him
  have Tinj : InjOn T (Icc (-δ) δ) := by
    intro a ha b hb' hab
    refine σinj ha hb' (ki (σm a) (σm b) ?_)
    rw [← Tl a ha, ← Tl b hb', hab]
  have T0 : lam (T 0) = z := by
    have h0m : (0 : ℝ) ∈ Icc (-δ) δ := ⟨by linarith, δ0.le⟩
    have := Tl 0 h0m
    rw [σ0, e0] at this
    exact OnePoint.coe_injective this
  have hnb : T '' Icc (-δ) δ ∈ 𝓝 (T 0) := by
    have h0m : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith, δ0⟩
    have l1 : -δ < 0 := h0m.1
    have l2 : (0 : ℝ) < δ := h0m.2
    have m0 : (0 : ℝ) ∈ Icc (-δ) δ := Ioo_subset_Icc_self h0m
    have ml : -δ ∈ Icc (-δ) δ := left_mem_Icc.2 (by linarith)
    have mr : δ ∈ Icc (-δ) δ := right_mem_Icc.2 (by linarith)
    rcases Tc.continuousOn.strictMonoOn_of_injOn_Icc' (by linarith) Tinj with s | s
    · exact mem_of_superset (Icc_mem_nhds (s ml m0 l1) (s m0 mr l2))
        (intermediate_value_Icc (by linarith) Tc.continuousOn)
    · exact mem_of_superset (Icc_mem_nhds (s m0 mr l2) (s ml m0 l1))
        (intermediate_value_Icc' (by linarith) Tc.continuousOn)
  -- points of the far ray next to the corner lie on the arc
  set ray : ℝ → ℂ := fun x => z + x with hray
  have rmem : ∀ x : ℝ, 0 ≤ x → ray x ∈ range lam := fun x hx =>
    (L.far _ (by simp [hray, zm, hx])).2 (by simp [hray, zh])
  have rc : ContinuousOn (fun x => Function.invFun lam (ray x)) (Ici 0) := by
    rw [(embedding L.line).continuousOn_iff]
    refine ContinuousOn.congr (f := ray) (by rw [hray]; fun_prop) fun x hx => ?_
    exact Function.invFun_eq (rmem x hx)
  have r0 : Function.invFun lam (ray 0) = T 0 := by
    refine L.line.inj ?_
    rw [Function.invFun_eq (rmem 0 le_rfl), T0]
    simp [hray]
  have hev : ∀ᶠ x in 𝓝[>] (0 : ℝ), Function.invFun lam (ray x) ∈ T '' Icc (-δ) δ := by
    have h := (rc 0 self_mem_Ici).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    change Tendsto _ _ (𝓝 (Function.invFun lam (ray 0))) at h
    rw [r0] at h
    exact h.eventually_mem hnb
  obtain ⟨x, ⟨θ, hθ, eθ⟩, hx⟩ := (hev.and self_mem_nhdsWithin).exists
  have hx' : (0 : ℝ) < x := hx
  have ex : lam (T θ) = ray x := by rw [eθ]; exact Function.invFun_eq (rmem x hx'.le)
  have : pt (ray x) ∈ closure U := by
    rw [← ex, Tl θ hθ]
    exact image_closed_sub kc ke (mem_image_of_mem _ (σm θ))
  have := (re_le P this).2
  simp [hray, zm] at this
  linarith

/-- Near an inner point of the far segment the chamber fills the half disk. -/
theorem half_disk (P : Pocket m h0 h1 β γ U) (hm : 0 < m) (B : Bank m h0 β) (C : Bank m h1 γ)
    {w : ℂ} (wm : w.re = m) (wi : w.im ∈ Ioo h0 h1) (hw : pt w ∈ closure U) :
    ∃ r > 0, ∀ z ∈ ball w r, z.re < m → pt z ∈ U := by
  have nb : w ∉ range β := fun h => wi.1.ne' ((B.far w wm.ge).1 h)
  have ng : w ∉ range γ := fun h => wi.2.ne ((C.far w wm.ge).1 h)
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1
    (((closed_range B.line).union (closed_range C.line)).isOpen_compl.inter
      (isOpen_lt (continuous_const (y := (0 : ℝ))) continuous_re)) w
    ⟨fun h => h.elim nb ng, by show (0 : ℝ) < w.re; rw [wm]; exact hm⟩
  refine ⟨r, hr, fun z hz zm => ?_⟩
  have cW : Convex ℝ (ball w r ∩ {z : ℂ | z.re < m}) :=
    (convex_ball w r).inter (convex_halfSpace_re_lt m)
  have sub : ball w r ∩ {z : ℂ | z.re < m} ⊆
      {z : ℂ | z.re ∈ Ioo 0 m} \ (range β ∪ range γ) := fun ζ h =>
    ⟨⟨(hb h.1).2, h.2⟩, (hb h.1).1⟩
  have hn : pt '' ball w r ∈ 𝓝 (pt w) :=
    (OnePoint.isOpenMap_coe _ isOpen_ball).mem_nhds ⟨w, mem_ball_self hr, rfl⟩
  obtain ⟨v, ⟨ζ, hζ, rfl⟩, hv⟩ := mem_closure_iff_nhds.1 hw _ hn
  have ζm : ζ.re < m := by
    obtain ⟨a, ha, e⟩ := P.strip hv
    exact (OnePoint.coe_injective e) ▸ ha.2
  exact P.comp _ cW.isPreconnected sub ⟨pt ζ, ⟨ζ, ⟨hζ, ζm⟩, rfl⟩, hv⟩ ⟨z, ⟨hz, zm⟩, rfl⟩

theorem all_heights (P : Pocket m h0 h1 β γ U) (hm : 0 < m) (h01 : h0 < h1) (B : Bank m h0 β)
    (C : Bank m h1 γ) : ∀ y ∈ Ioo h0 h1, pt ((m : ℂ) + y * I) ∈ closure U := by
  have pc : Continuous fun y : ℝ => pt ((m : ℂ) + y * I) :=
    OnePoint.continuous_coe.comp (by fun_prop)
  have start : ∃ w : ℂ, w.re = m ∧ w.im ∈ Ioo h0 h1 ∧ pt w ∈ closure U := by
    obtain ⟨z, zm, hz⟩ := P.reaches
    have hy := P.heights z zm hz
    rcases eq_or_lt_of_le hy.1 with a | a
    · exact interior_height P hm h01 B.line C.line B C h01.ne (Or.inl rfl) rfl zm a.symm hz
    rcases eq_or_lt_of_le hy.2 with b | b
    · exact interior_height P hm h01 B.line C.line C B h01.ne' (Or.inr rfl) (union_comm _ _) zm b hz
    exact ⟨z, zm, ⟨a, b⟩, hz⟩
  obtain ⟨w, wm, wi, hw⟩ := start
  set Z : Set ℝ := {y | pt ((m : ℂ) + y * I) ∈ closure U} with hZ
  have ew : (m : ℂ) + w.im * I = w := by
    apply Complex.ext <;> simp [wm]
  have sub : Ioo h0 h1 ⊆ Z := by
    refine (isPreconnected_Ioo).subset_of_closure_inter_subset (u := interior Z) isOpen_interior
      ⟨w.im, wi, ?_⟩ ?_ |>.trans interior_subset
    all_goals
      have opn : ∀ y ∈ Ioo h0 h1, y ∈ Z → y ∈ interior Z := by
        intro y hy hyZ
        obtain ⟨r, hr, hh⟩ := half_disk P hm B C (w := (m : ℂ) + y * I) (by simp)
          (by simpa using hy) hyZ
        refine mem_interior_iff_mem_nhds.2 (Metric.mem_nhds_iff.2 ⟨r, hr, fun y' hy' => ?_⟩)
        have : (m : ℂ) + y' * I ∈ closure {z : ℂ | z ∈ ball ((m : ℂ) + y * I) r ∧ z.re < m} := by
          rw [Metric.mem_closure_iff]
          intro ε hε
          have d : |y' - y| < r := by rwa [Metric.mem_ball, Real.dist_eq] at hy'
          set t := min (ε / 2) ((r - |y' - y|) / 2) with ht
          have t0 : 0 < t := lt_min (half_pos hε) (half_pos (sub_pos.2 d))
          have nt : ‖(-t : ℂ)‖ = t := by
            rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg t0.le]
          refine ⟨(m : ℂ) + y' * I + (-t : ℂ), ⟨?_, by simp [t0]⟩, ?_⟩
          · rw [Metric.mem_ball, dist_eq_norm]
            have : (m : ℂ) + y' * I + (-t : ℂ) - ((m : ℂ) + y * I) =
                ((y' - y : ℝ) : ℂ) * I + (-t : ℂ) := by push_cast; ring
            rw [this]
            refine (norm_add_le _ _).trans_lt ?_
            rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, nt]
            linarith [min_le_right (ε / 2) ((r - |y' - y|) / 2)]
          · rw [dist_self_add_right, nt]
            exact (min_le_left _ _).trans_lt (half_lt_self hε)
        refine closure_minimal (t := pt ⁻¹' closure U) (fun z hz => ?_)
          (isClosed_closure.preimage OnePoint.continuous_coe) this
        exact subset_closure (hh z hz.1 hz.2)
    · exact opn _ wi (by rw [hZ, mem_setOf_eq, ew]; exact hw)
    · rintro y ⟨hy, hyI⟩
      have : y ∈ Z := closure_minimal interior_subset (isClosed_closure.preimage pc) hy
      exact opn y hyI this
  exact fun y hy => sub hy

theorem Pocket.unique (P : Pocket m h0 h1 β γ U) (P' : Pocket m h0 h1 β γ U') (hm : 0 < m)
    (h01 : h0 < h1) (B : Bank m h0 β) (C : Bank m h1 γ) : U = U' := by
  have key : ∀ V W : Set Sph, Pocket m h0 h1 β γ V → Pocket m h0 h1 β γ W → V ⊆ W := by
    intro V W PV PW
    have mid : (h0 + h1) / 2 ∈ Ioo h0 h1 := ⟨by linarith, by linarith⟩
    set w : ℂ := (m : ℂ) + ((h0 + h1) / 2 : ℝ) * I with hw
    have wm : w.re = m := by simp [hw]
    have wi : w.im ∈ Ioo h0 h1 := by simpa [hw] using mid
    obtain ⟨r, hr, hh⟩ := half_disk PV hm B C wm wi (all_heights PV hm h01 B C _ mid)
    obtain ⟨r', hr', hh'⟩ := half_disk PW hm B C wm wi (all_heights PW hm h01 B C _ mid)
    set t := min r r' / 2 with ht
    have t0 : 0 < t := half_pos (lt_min hr hr')
    have tr : t < r := (half_lt_self (lt_min hr hr')).trans_le (min_le_left _ _)
    have tr' : t < r' := (half_lt_self (lt_min hr hr')).trans_le (min_le_right _ _)
    set z : ℂ := w - t with hz
    have d : dist z w = t := by
      rw [dist_eq_norm, hz]
      simp [abs_of_pos t0]
    have zm : z.re < m := by simp [hz, wm, t0]
    have zV : pt z ∈ V := hh z (by rw [Metric.mem_ball, d]; exact tr) zm
    have zW : pt z ∈ W := hh' z (by rw [Metric.mem_ball, d]; exact tr') zm
    have e : pt '' (pt ⁻¹' V) = V := image_preimage_eq_of_subset (PV.strip.trans (image_subset_range _ _))
    have pc : IsPreconnected (pt ⁻¹' V) := by
      have i : IsInducing pt := OnePoint.isOpenEmbedding_coe.isEmbedding.isInducing
      rw [← i.isPreconnected_image, e]
      exact preconnected_model PV
    have sub : pt ⁻¹' V ⊆ {z : ℂ | z.re ∈ Ioo 0 m} \ (range β ∪ range γ) := by
      intro ζ hζ
      obtain ⟨a, ha, ea⟩ := PV.strip hζ
      exact ⟨(OnePoint.coe_injective ea) ▸ ha, fun h => h.elim (PV.free ζ hζ).1 (PV.free ζ hζ).2⟩
    have := PW.comp _ pc sub ⟨pt z, ⟨z, zV, rfl⟩, zW⟩
    rwa [e] at this
  exact (key U U' P P').antisymm (key U' U P' P)

theorem sub_up (P : Pocket m h0 h1 β γ U) (hm : 0 < m) (h01 : h0 < h1) (B : Bank m h0 β)
    (C : Bank m h1 γ) {z : ℂ} (hz : pt z ∈ U) : z ∈ upSet β := by
  obtain ⟨hU, hD, hdis, hcov, -⟩ := B.line.sides
  have mid : (h0 + h1) / 2 ∈ Ioo h0 h1 := ⟨by linarith, by linarith⟩
  set w : ℂ := (m : ℂ) + ((h0 + h1) / 2 : ℝ) * I with hw
  have wm : w.re = m := by simp [hw]
  have wi : w.im ∈ Ioo h0 h1 := by simpa [hw] using mid
  obtain ⟨r, hr, hh⟩ := half_disk P hm B C wm wi (all_heights P hm h01 B C _ mid)
  obtain ⟨M, hM⟩ := B.bdd
  have wU : w ∈ upSet β := mem_up_far B.line (fun t => (hM t).1)
    (fun ζ hζ hre => ((B.far ζ hre).1 hζ).le) wm.ge wi.1
  obtain ⟨r', hr', hu⟩ := Metric.isOpen_iff.1 hU w wU
  set t := min r r' / 2 with ht
  have t0 : 0 < t := half_pos (lt_min hr hr')
  have tr : t < r := (half_lt_self (lt_min hr hr')).trans_le (min_le_left _ _)
  have tr' : t < r' := (half_lt_self (lt_min hr hr')).trans_le (min_le_right _ _)
  set v : ℂ := w - t with hv
  have d : dist v w = t := by
    rw [dist_eq_norm, hv]
    simp [abs_of_pos t0]
  have vU : pt v ∈ U := hh v (by rw [Metric.mem_ball, d]; exact tr) (by simp [hv, wm, t0])
  have vu : v ∈ upSet β := hu (by rw [Metric.mem_ball, d]; exact tr')
  have e : pt '' (pt ⁻¹' U) = U := image_preimage_eq_of_subset (P.strip.trans (image_subset_range _ _))
  have pc : IsPreconnected (pt ⁻¹' U) := by
    have i : IsInducing pt := OnePoint.isOpenEmbedding_coe.isEmbedding.isInducing
    rw [← i.isPreconnected_image, e]
    exact preconnected_model P
  have sub : pt ⁻¹' U ⊆ upSet β ∪ downSet β := by
    intro ζ hζ
    rw [hcov]; exact (P.free ζ hζ).1
  exact pc.subset_left_of_subset_union hU hD hdis sub ⟨v, vU, vu⟩ hz

/-- The chamber of the far edge enters at the last common point of the two lines. -/
theorem Pocket.no_later (P : Pocket m h0 h1 β γ U) (hm : 0 < m) (h01 : h0 < h1) (B : Bank m h0 β)
    (C : Bank m h1 γ) (le : Below β γ) {sq tq sp tp : ℝ} (eq : β sq = γ tq) (ep : β sp = γ tp)
    (lt : sq < sp) (hq : pt (β sq) ∈ closure U) : False := by
  obtain ⟨k, kc, ki, ke⟩ := P.model
  set mid := (h0 + h1) / 2 with hmid
  have mid0 : h0 < mid := by rw [hmid]; linarith
  have mid1 : mid < h1 := by rw [hmid]; linarith
  set w : ℂ := (m : ℂ) + (mid : ℝ) * I with hw
  have wm : w.re = m := by simp [hw]
  have wi : w.im = mid := by simp [hw]
  set q := β sq with hqd
  have hwc : pt w ∈ closure U := all_heights P hm h01 B C _ ⟨mid0, mid1⟩
  have wb : w ∉ range β := fun h => mid0.ne' (wi.symm.trans ((B.far w wm.ge).1 h))
  have wg : w ∉ range γ := fun h => mid1.ne (wi.symm.trans ((C.far w wm.ge).1 h))
  have qw : q ≠ w := fun h => wb (h ▸ mem_range_self sq)
  have bd : ∀ z : ℂ, pt z ∈ closure U → pt z ∉ U → ∃ x, ‖x‖ = 1 ∧ k x = pt z := by
    intro z hz zU
    obtain ⟨x, hx, ex⟩ := closure_model kc ke hz
    refine ⟨x, le_antisymm (by simpa using hx) (not_lt.1 fun h => zU ?_), ex⟩
    rw [← ex, ← ke]
    exact mem_image_of_mem _ (by simpa using h)
  obtain ⟨xq, nq, eq_k⟩ := bd q hq fun h => (P.free _ h).1 (mem_range_self sq)
  obtain ⟨xw, nw, ew_k⟩ := bd w hwc fun h => by
    obtain ⟨a, ha, ea⟩ := P.strip h
    have : a = w := OnePoint.coe_injective ea
    exact absurd (this ▸ ha.2) (by rw [wm]; exact lt_irrefl _)
  have xne : xq ≠ xw := by
    intro h
    rw [h, ew_k] at eq_k
    exact qw (OnePoint.coe_injective eq_k).symm
  set c : ℝ → ℂ := fun τ => (1 - τ) • xq + τ • xw with hc
  have cin : ∀ τ ∈ Ioo (0 : ℝ) 1, c τ ∈ ball (0 : ℂ) 1 := by
    intro τ hτ
    rw [mem_ball_zero_iff]
    exact norm_combo_lt_of_ne nq.le nw.le xne (sub_pos.2 hτ.2) hτ.1 (by ring)
  have ccl : ∀ τ ∈ Icc (0 : ℝ) 1, c τ ∈ closedBall (0 : ℂ) 1 := fun τ hτ =>
    (convex_closedBall (0 : ℂ) 1) (by simp [nq]) (by simp [nw]) (sub_nonneg.2 hτ.2) hτ.1 (by ring)
  have c0 : c 0 = xq := by simp [hc]
  have c1 : c 1 = xw := by simp [hc]
  set δ : ℝ → ℂ := fun τ => value (k (c (projIcc 0 1 zero_le_one τ))) with hδ
  have δpt : ∀ τ ∈ Icc (0 : ℝ) 1, pt (δ τ) = k (c τ) := by
    intro τ hτ
    have e : δ τ = value (k (c τ)) := by rw [hδ]; simp only [projIcc_of_mem _ hτ]
    have fin : ∃ z, k (c τ) = pt z := by
      rcases eq_or_lt_of_le hτ.1 with a | a
      · exact ⟨q, by rw [← a, c0, eq_k]⟩
      rcases eq_or_lt_of_le hτ.2 with b | b
      · exact ⟨w, by rw [b, c1, ew_k]⟩
      obtain ⟨z, -, ez⟩ := P.strip (ke ▸ mem_image_of_mem _ (cin τ ⟨a, b⟩))
      exact ⟨z, ez.symm⟩
    obtain ⟨z, hz⟩ := fin
    rw [e, hz]; rfl
  have δin : ∀ τ ∈ Ioo (0 : ℝ) 1, pt (δ τ) ∈ U := fun τ hτ => by
    rw [δpt τ (Ioo_subset_Icc_self hτ), ← ke]
    exact mem_image_of_mem _ (cin τ hτ)
  have δinj : InjOn δ (Icc 0 1) := by
    intro a ha b hb hab
    have h := congrArg pt hab
    rw [δpt a ha, δpt b hb] at h
    have h' : c a = c b := ki (ccl a ha) (ccl b hb) h
    have : (a - b) • (xw - xq) = 0 := by
      have : (a - b) • (xw - xq) = c a - c b := by simp only [hc]; module
      rw [this, h', sub_self]
    rcases smul_eq_zero.1 this with z | z
    · exact sub_eq_zero.1 z
    · exact absurd (sub_eq_zero.1 z).symm xne
  have δc : Continuous δ := by
    have e' : IsEmbedding pt := OnePoint.isOpenEmbedding_coe.isEmbedding
    rw [e'.continuous_iff]
    have e : (pt ∘ δ) = fun τ => k (c (projIcc 0 1 zero_le_one τ)) := by
      funext τ
      have h := δpt _ (projIcc 0 1 zero_le_one τ).2
      have d : δ (projIcc 0 1 zero_le_one τ) = δ τ := by
        rw [hδ]; simp only [projIcc_val]
      rwa [d] at h
    rw [e]
    have cc : Continuous c := by rw [hc]; fun_prop
    exact kc.comp_continuous (cc.comp (continuous_subtype_val.comp continuous_projIcc))
      fun τ => ccl _ (projIcc 0 1 zero_le_one τ).2
  have δ0 : δ 0 = q := by
    have h := δpt 0 (left_mem_Icc.2 zero_le_one)
    rw [c0, eq_k] at h
    exact OnePoint.coe_injective h
  have δ1 : δ 1 = w := by
    have h := δpt 1 (right_mem_Icc.2 zero_le_one)
    rw [c1, ew_k] at h
    exact OnePoint.coe_injective h
  -- the separating line: `β` to `q`, through the chamber to `w`, and out
  set g : ℝ → ℂ := fun t => if t ≤ sq then β t else
    if t ≤ sq + 1 then δ (t - sq) else w + ((t - sq - 1 : ℝ) : ℂ) with hg
  have g1 : ∀ t ≤ sq, g t = β t := fun t h => by rw [hg]; simp only [if_pos h]
  have g2 : ∀ t, sq < t → t ≤ sq + 1 → g t = δ (t - sq) := fun t a b => by
    rw [hg]; simp only [if_neg (not_le.2 a), if_pos b]
  have g3 : ∀ t, sq + 1 < t → g t = w + ((t - sq - 1 : ℝ) : ℂ) := fun t a => by
    rw [hg]; simp only [if_neg (not_le.2 ((lt_add_one sq).trans a)), if_neg (not_le.2 a)]
  have gre : ∀ t, sq + 1 < t → (g t).re = m + (t - sq - 1) := fun t a => by
    rw [g3 t a]; simp [wm]
  have gim : ∀ t, sq + 1 < t → (g t).im = mid := fun t a => by rw [g3 t a]; simp [wi]
  have gc : Continuous g := by
    rw [hg]
    refine Continuous.if_le B.line.cont ?_ continuous_id continuous_const ?_
    · refine Continuous.if_le (δc.comp (by fun_prop)) (by fun_prop) continuous_id
        continuous_const fun t h => ?_
      subst h
      simp [δ1]
    · intro t h
      subst h
      simp [δ0, hqd]
  -- the three parts are disjoint
  have mem3 : ∀ t, (t ≤ sq) ∨ (sq < t ∧ t ≤ sq + 1) ∨ sq + 1 < t := by
    intro t
    rcases le_or_gt t sq with a | a
    · exact Or.inl a
    rcases le_or_gt t (sq + 1) with b | b
    · exact Or.inr (Or.inl ⟨a, b⟩)
    exact Or.inr (Or.inr b)
  have δβ : ∀ τ ∈ Ioc (0 : ℝ) 1, δ τ ∉ range β := by
    intro τ hτ
    rcases eq_or_lt_of_le hτ.2 with a | a
    · rw [a, δ1]; exact wb
    exact (P.free _ (δin τ ⟨hτ.1, a⟩)).1
  have δre : ∀ τ ∈ Ioo (0 : ℝ) 1, (δ τ).re < m := by
    intro τ hτ
    obtain ⟨a, ha, ea⟩ := P.strip (δin τ hτ)
    exact (OnePoint.coe_injective ea) ▸ ha.2
  have δre' : ∀ τ ∈ Ioc (0 : ℝ) 1, (δ τ).re ≤ m := by
    intro τ hτ
    rcases eq_or_lt_of_le hτ.2 with a | a
    · rw [a, δ1, wm]
    exact (δre τ ⟨hτ.1, a⟩).le
  have range_far : ∀ t, sq + 1 < t → g t ∉ range β := by
    intro t a h
    have := (B.far _ (by rw [gre t a]; linarith)).1 h
    rw [gim t a] at this
    exact mid0.ne' this
  have τm : ∀ t, sq < t → t ≤ sq + 1 → t - sq ∈ Ioc (0 : ℝ) 1 := fun t a b =>
    ⟨sub_pos.2 a, by linarith⟩
  have inj12 : ∀ a b, a ≤ sq → sq < b → g a ≠ g b := by
    intro a b ha hb h
    rw [g1 a ha] at h
    rcases le_or_gt b (sq + 1) with c' | c'
    · rw [g2 b hb c'] at h
      exact δβ _ (τm b hb c') ⟨a, h⟩
    · exact range_far b c' ⟨a, h⟩
  have inj23 : ∀ a b, sq < a → a ≤ sq + 1 → sq + 1 < b → g a ≠ g b := by
    intro a b ha ha' hb h
    have h1 := congrArg Complex.re h
    rw [g2 a ha ha', gre b hb] at h1
    linarith [δre' _ (τm a ha ha')]
  have ginj : Function.Injective g := by
    intro a b h
    rcases mem3 a with a1 | a2 | a3 <;> rcases mem3 b with b1 | b2 | b3
    · rw [g1 a a1, g1 b b1] at h; exact B.line.inj h
    · exact absurd h (inj12 a b a1 b2.1)
    · exact absurd h (inj12 a b a1 (by linarith))
    · exact absurd h.symm (inj12 b a b1 a2.1)
    · rw [g2 a a2.1 a2.2, g2 b b2.1 b2.2] at h
      have := δinj (Ioc_subset_Icc_self (τm a a2.1 a2.2))
        (Ioc_subset_Icc_self (τm b b2.1 b2.2)) h
      linarith
    · exact absurd h (inj23 a b a2.1 a2.2 b3)
    · exact absurd h.symm (inj12 b a b1 (by linarith))
    · exact absurd h.symm (inj23 b a b2.1 b2.2 a3)
    · have := congrArg Complex.re h
      rw [gre a a3, gre b b3] at this
      linarith
  have gl : ProperLine g := by
    refine ⟨gc, ginj, ?_, ?_⟩
    · refine B.line.lo.congr' ?_
      filter_upwards [eventually_le_atBot sq] with t ht
      simp only [Function.comp, g1 t ht]
    · have h : Tendsto (fun t : ℝ => t + (m - sq - 1)) atTop atTop :=
        tendsto_atTop_add_const_right _ _ tendsto_id
      refine h.congr' ?_
      filter_upwards [eventually_gt_atTop (sq + 1)] with t ht
      simp only [Function.comp, gre t ht]; ring
  obtain ⟨gU, gD, gdis, gcov, -⟩ := gl.sides
  obtain ⟨bU, bD, bdis, bcov, -⟩ := B.line.sides
  -- the line `g` lies above `β`
  have gsub : range g ⊆ closure (upSet β) := by
    rintro _ ⟨t, rfl⟩
    rcases mem3 t with a | a | a
    · rw [g1 t a]; exact (B.line.subset_closure_sides (mem_range_self t)).1
    · rw [g2 t a.1 a.2]
      have hτ := τm t a.1 a.2
      refine subset_closure ?_
      rcases eq_or_lt_of_le hτ.2 with b | b
      · rw [b, δ1]
        obtain ⟨M, hM⟩ := B.bdd
        exact mem_up_far B.line (fun t => (hM t).1) (fun ζ hζ hre => ((B.far ζ hre).1 hζ).le)
          wm.ge (wi.symm ▸ mid0)
      · exact sub_up P hm h01 B C (δin _ ⟨hτ.1, b⟩)
    · obtain ⟨M, hM⟩ := B.bdd
      refine subset_closure (mem_up_far B.line (fun t => (hM t).1)
        (fun ζ hζ hre => ((B.far ζ hre).1 hζ).le) (by rw [gre t a]; linarith) ?_)
      rw [gim t a]; exact mid0
  have dsub : downSet β ⊆ downSet g := IGBlueprint.Lib.N29_11Fin.down_sub_of_up B.line gl gsub
  -- the part of `γ` beyond the common point is above `g`
  have order := @IGBlueprint.Lib.N77_2Fin.contact_order β γ B.line C.line le
  have off : ∀ t, tq < t → γ t ∉ range g := by
    rintro t ht ⟨s, hs⟩
    rcases mem3 s with a | a | a
    · rw [g1 s a] at hs
      rcases eq_or_lt_of_le a with e | e
      · rw [e, ← hqd, eq] at hs
        exact ht.ne (C.line.inj hs)
      · exact lt_asymm ht (order hs eq e)
    · rw [g2 s a.1 a.2] at hs
      have hτ := τm s a.1 a.2
      rcases eq_or_lt_of_le hτ.2 with b | b
      · rw [b, δ1] at hs; exact wg ⟨t, hs.symm⟩
      · exact (P.free _ (δin _ ⟨hτ.1, b⟩)).2 ⟨t, hs.symm⟩
    · have := (C.far (g s) (by rw [gre s a]; linarith)).1 (hs ▸ mem_range_self t)
      rw [gim s a] at this
      exact mid1.ne this
  have pcγ : IsPreconnected (γ '' Ioi tq) := isPreconnected_Ioi.image _ C.line.cont.continuousOn
  have subγ : γ '' Ioi tq ⊆ upSet g ∪ downSet g := by
    rintro _ ⟨t, ht, rfl⟩
    rw [gcov]; exact off t ht
  have meet : (γ '' Ioi tq ∩ upSet g).Nonempty := by
    obtain ⟨t, ht, ht'⟩ := ((C.line.hi.eventually_ge_atTop (m + 1)).and
      (eventually_gt_atTop tq)).exists
    refine ⟨γ t, ⟨t, ht', rfl⟩, ?_⟩
    have tm : m ≤ (γ t).re := by
      have : m + 1 ≤ (γ t).re := ht
      linarith
    have ti : (γ t).im = h1 := (C.far _ tm).1 (mem_range_self t)
    obtain ⟨M, hM⟩ := B.bdd
    have gb : ∀ s, (g s).im < max M (max (mid + 1) (sSup ((fun τ => (δ τ).im) '' Icc 0 1) + 1)) := by
      intro s
      rcases mem3 s with a | a | a
      · rw [g1 s a]; exact (hM s).1.trans_le (le_max_left _ _)
      · rw [g2 s a.1 a.2]
        have hτ := Ioc_subset_Icc_self (τm s a.1 a.2)
        have bb : BddAbove ((fun τ => (δ τ).im) '' Icc (0 : ℝ) 1) :=
          (isCompact_Icc.image (continuous_im.comp δc)).bddAbove
        have := le_csSup bb (mem_image_of_mem _ hτ)
        exact lt_of_lt_of_le (by linarith) ((le_max_right _ _).trans (le_max_right _ _))
      · rw [gim s a]
        exact lt_of_lt_of_le (by linarith) ((le_max_left _ _).trans (le_max_right _ _))
    refine mem_up_far gl gb (h := mid) ?_ tm (ti.symm ▸ mid1)
    rintro _ ⟨s, rfl⟩ hre
    rcases mem3 s with a | a | a
    · rw [g1 s a] at hre ⊢
      rw [(B.far _ hre).1 (mem_range_self s)]; exact mid0.le
    · rw [g2 s a.1 a.2] at hre ⊢
      have hτ := τm s a.1 a.2
      rcases eq_or_lt_of_le hτ.2 with b | b
      · rw [b, δ1, wi]
      · exact absurd hre (not_le.2 (δre _ ⟨hτ.1, b⟩))
    · rw [gim s a]
  have allup := pcγ.subset_left_of_subset_union gU gD gdis subγ meet
  have pup : β sp ∈ upSet g := by
    rw [ep]
    exact allup ⟨tp, order eq ep lt, rfl⟩
  have pdown : β sp ∈ closure (downSet g) :=
    closure_mono dsub (B.line.subset_closure_sides (mem_range_self sp)).2
  have : Disjoint (upSet g) (closure (downSet g)) := gdis.closure_right gU
  exact this.le_bot ⟨pup, pdown⟩

end Pocket

end IGBlueprint.Lib.N78_LastChamber

end
end N78_LastChamber

section N78_LastBanks

/-!
# Node 78.2: two chambers of the far edge are one

`chambers_agree`: the statement of `Lib/N78_LastChamber` for two boundary arcs given by paths on
`[0, 1]` and two marked chambers.  `trace_leg` reads the trace of a boundary arc which starts
with a segment of the left edge.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex

namespace IGBlueprint.Lib.N78_LastChamber

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N77_4 (Cross extPath extPath_left extPath_mid extPath_right mem_range_extPath)

/-- A path from the point `iH` of the left edge to the right edge, at height `h`, which meets the
right edge at its end only. -/
structure Path (m H h : ℝ) (u : ℝ → ℂ) : Prop extends Cross m H u where
  far : ∀ t ∈ Icc (0 : ℝ) 1, (u t).re = m → t = 1
  top : (u 1).im = h

theorem Path.bank {m H h : ℝ} {u : ℝ → ℂ} (hm : 0 < m) (P : Path m H h u) :
    Bank m h (extPath u) := by
  have one : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  refine ⟨P.toCross.properLine hm, fun z hz => ?_, ?_⟩
  · rw [mem_range_extPath]
    constructor
    · rintro (⟨s, hs, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨s, hs, rfl⟩)
      · rw [P.zero] at hz
        simp at hz
        linarith
      · have := P.far t ht (le_antisymm (P.re t ht).2 hz)
        rw [this, P.top]
      · simp [P.top]
    · intro e
      refine Or.inr (Or.inr ⟨z.re - m, by linarith, ?_⟩)
      apply Complex.ext <;> simp [P.one, P.top, e]
  · obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn
      (continuous_im.comp_continuousOn P.cont)).isBounded.exists_norm_le
    refine ⟨M + 1, fun t => ?_⟩
    have e : (extPath u t).im = (u (max 0 (min 1 t))).im := by simp [extPath]
    have mem : max 0 (min 1 t) ∈ Icc (0 : ℝ) 1 :=
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    have b : |(u (max 0 (min 1 t))).im| ≤ M := hM _ ⟨_, mem, rfl⟩
    rw [e]
    exact ⟨(le_abs_self _).trans_lt (b.trans_lt (lt_add_one M)),
      by linarith [neg_abs_le (u (max 0 (min 1 t))).im]⟩

theorem range_strip {m H h : ℝ} {u : ℝ → ℂ} (P : Path m H h u) {z : ℂ} (hz : z.re ∈ Ioo 0 m) :
    z ∈ range (extPath u) ↔ z ∈ u '' Icc 0 1 := by
  rw [mem_range_extPath]
  constructor
  · rintro (⟨s, hs, rfl⟩ | a | ⟨s, hs, rfl⟩)
    · rw [P.zero] at hz
      simp at hz
      linarith [hz.1]
    · exact a
    · simp [P.one] at hz
      linarith [hz.2]
  · exact fun a => Or.inr (Or.inl a)

/-- A marked chamber has a disk model which reaches the two ends of its chart. -/
theorem disk_model {f : SphereMap} {U : Set Sph} {x y : Sph} (hf : StripChart f U x y) :
    (∃ k : ℂ → Sph, ContinuousOn k (closedBall 0 1) ∧ InjOn k (closedBall 0 1) ∧
      k '' ball 0 1 = U) ∧ x ∈ closure U := by
  obtain ⟨⟨⟨hu, fc⟩, hx, -⟩, fi⟩ := hf
  have bij : BijOn f half U := hu.2.2.1
  have hI : Complex.I ∈ H := by show (0 : ℝ) < Complex.I.im; simp
  have mc : ∀ z : ℂ, pt z ∈ closure disc ↔ z ∈ closedBall (0 : ℂ) 1 := fun z => by
    rw [N47_2Fin.mem_cdisc, mem_closedBall_zero_iff]
  have maps : ∀ z ∈ closedBall (0 : ℂ) 1, diskToHalf Complex.I (pt z) ∈ closure half := by
    intro z hz
    rw [← N47_2Fin.image_dth hI]
    exact mem_image_of_mem _ ((mc z).2 hz)
  refine ⟨⟨fun z => f (diskToHalf Complex.I (pt z)), ?_, ?_, ?_⟩, ?_⟩
  · exact fc.comp ((N59_2Fin.continuous_diskToHalf _ hI).comp OnePoint.continuous_coe).continuousOn
      maps
  · intro a ha b hb e
    have := N47_2Fin.injOn_dth hI ((mc a).2 ha) ((mc b).2 hb) (fi (maps a ha) (maps b hb) e)
    exact OnePoint.coe_injective this
  · have img : (fun z => diskToHalf Complex.I (pt z)) '' ball (0 : ℂ) 1 = half := by
      apply Subset.antisymm
      · rintro _ ⟨z, hz, rfl⟩
        have z1 : z ≠ 1 := by
          rintro rfl
          simp at hz
        refine ⟨N33_1Fin.dh Complex.I z, ?_, (N33_1Fin.diskToHalf_pt z1).symm⟩
        show (0 : ℝ) < (N33_1Fin.dh Complex.I z).im
        have nz : Complex.normSq z < 1 := by
          rw [mem_ball_zero_iff] at hz
          rw [Complex.normSq_eq_norm_sq]
          nlinarith [norm_nonneg z]
        rw [N33_1Fin.dh_im, Complex.I_im, one_mul]
        exact div_pos (sub_pos.2 nz) (Complex.normSq_pos.2 (sub_ne_zero.2 z1.symm))
      · rintro _ ⟨y, hy, rfl⟩
        have y0 : 0 < y.im := hy
        have ne : y - star Complex.I ≠ 0 := fun h => by
          have := congrArg Complex.im h
          simp at this
          linarith
        set z := N33_1Fin.hd Complex.I y with hz
        have e : N33_1Fin.dh Complex.I z = y := N33_1Fin.dh_hd hI ne
        have z1 : z ≠ 1 := by
          intro h
          rw [h] at e
          unfold N33_1Fin.dh at e
          rw [sub_self, div_zero] at e
          rw [← e] at y0
          simp at y0
        have im := N33_1Fin.dh_im (u := Complex.I) (z := z)
        rw [e, Complex.I_im, one_mul] at im
        rw [im] at y0
        have pos : 0 < 1 - Complex.normSq z := by
          by_contra hn
          exact absurd y0 (not_lt.2 (div_nonpos_of_nonpos_of_nonneg (not_lt.1 hn)
            (Complex.normSq_nonneg _)))
        refine ⟨z, ?_, ?_⟩
        · rw [mem_ball_zero_iff]
          rw [Complex.normSq_eq_norm_sq] at pos
          nlinarith [norm_nonneg z]
        · show diskToHalf Complex.I (pt z) = pt y
          rw [N33_1Fin.diskToHalf_pt z1, e]
    rw [← bij.image_eq, ← img, image_image]
  · have h0 : pt 0 ∈ closure half := by
      have := maps (-N33_1Fin.hd Complex.I 0 * 0 + N33_1Fin.hd Complex.I 0)
        (by simp [N33_1Fin.hd])
      rw [neg_mul, mul_zero, neg_zero, zero_add, N33_1Fin.diskToHalf_pt (by
        simp [N33_1Fin.hd]
        intro h
        have := congrArg Complex.re h
        norm_num at this),
        N33_1Fin.dh_hd hI (by simp)] at this
      exact this
    rw [← hx, ← bij.image_eq]
    exact (show ContinuousOn f (closure half) from fc).image_closure (mem_image_of_mem _ h0)

/-- The two chambers of the far edge agree, together with their entrances. -/
theorem chambers_agree {m F h0 h1 H0 H1 : ℝ} (hm : 0 < m) (h01 : h0 < h1)
    {x b c a0 a1 : ℝ → ℂ} (hx : Cross m F x) (hb : Path m F h0 b) (hc : Path m F h1 c)
    (ha0 : Path m H0 h0 a0) (ha1 : Path m H1 h1 a1)
    (hbx : range (extPath b) ⊆ closure (downSet (extPath x)))
    (hxc : range (extPath c) ⊆ closure (upSet (extPath x)))
    (S : Set Sph)
    (hS : S = pt '' {z : ℂ | z.re ∈ Ioo 0 m} \ (pt '' (b '' Icc 0 1) ∪ pt '' (c '' Icc 0 1)))
    {D D' : Set Sph} {e e' l l' : Sph} {f f' : SphereMap}
    (comp : ∃ z ∈ S, D = connectedComponentIn S z) (comp' : ∃ z ∈ S, D' = connectedComponentIn S z)
    (gap : D ⊆ pt '' (upSet (extPath a0) ∩ downSet (extPath a1)))
    (gap' : D' ⊆ pt '' (upSet (extPath a0) ∩ downSet (extPath a1)))
    (ch : StripChart f D e l) (ch' : StripChart f' D' e' l')
    (meets : (closure D ∩ pt '' {z : ℂ | z.re = m}).Nonempty)
    (meets' : (closure D' ∩ pt '' {z : ℂ | z.re = m}).Nonempty)
    (ent : e ∈ pt '' (b '' Icc 0 1) ∩ pt '' (c '' Icc 0 1))
    (ent' : e' ∈ pt '' (b '' Icc 0 1) ∩ pt '' (c '' Icc 0 1)) : D = D' ∧ e = e' := by
  have B := hb.bank hm
  have C := hc.bank hm
  have X := hx.properLine hm
  have L0 := ha0.bank hm
  have L1 := ha1.bank hm
  have le : IGBlueprint.Lib.N29_5Fin.Below (extPath b) (extPath c) := by
    refine ⟨?_, ?_⟩
    · exact (N29_11Fin.down_sub_of_down B.line X hbx).trans
        (N29_11Fin.down_sub_of_up X C.line hxc)
    · exact (N29_11Fin.up_sub X C.line (N29_11Fin.down_sub_of_up X C.line hxc)).trans
        (N29_11Fin.up_sub_of_down B.line X hbx)
  have key : ∀ (D : Set Sph) (e l : Sph) (f : SphereMap), (∃ z ∈ S, D = connectedComponentIn S z) →
      D ⊆ pt '' (upSet (extPath a0) ∩ downSet (extPath a1)) → StripChart f D e l →
      (closure D ∩ pt '' {z : ℂ | z.re = m}).Nonempty →
      Pocket m h0 h1 (extPath b) (extPath c) D ∧ e ∈ closure D := by
    intro D e l f comp gap ch meets
    obtain ⟨p, -, hD⟩ := comp
    have sub : D ⊆ S := hD ▸ connectedComponentIn_subset _ _
    obtain ⟨model, hent⟩ := disk_model ch
    refine ⟨⟨?_, ?_, ?_, model, ?_, ?_⟩, hent⟩
    · intro v hv
      exact (hS ▸ sub hv : v ∈ pt '' {z : ℂ | z.re ∈ Ioo 0 m} \ _).1
    · intro W hW hsub ⟨v, ⟨w, hw, ew⟩, hv⟩
      have i : IsPreconnected (pt '' W) := hW.image _ OnePoint.continuous_coe.continuousOn
      have s : pt '' W ⊆ S := by
        rintro _ ⟨z, hz, rfl⟩
        obtain ⟨zs, zn⟩ := hsub hz
        rw [hS]
        refine ⟨⟨z, zs, rfl⟩, ?_⟩
        rintro (⟨y, hy, ey⟩ | ⟨y, hy, ey⟩)
        · exact zn (Or.inl ((range_strip hb zs).2 (OnePoint.coe_injective ey ▸ hy)))
        · exact zn (Or.inr ((range_strip hc zs).2 (OnePoint.coe_injective ey ▸ hy)))
      have : pt '' W ⊆ connectedComponentIn S v := i.subset_connectedComponentIn ⟨w, hw, ew⟩ s
      rw [hD] at hv ⊢
      rwa [← connectedComponentIn_eq hv] at this
    · intro z hz
      have h := sub hz
      rw [hS] at h
      obtain ⟨⟨w, hw, ew⟩, hn⟩ := h
      have zs : z.re ∈ Ioo 0 m := OnePoint.coe_injective ew ▸ hw
      exact ⟨fun r => hn (Or.inl (mem_image_of_mem _ ((range_strip hb zs).1 r))),
        fun r => hn (Or.inr (mem_image_of_mem _ ((range_strip hc zs).1 r)))⟩
    · intro z zm hz
      have emb : IsOpenEmbedding pt := OnePoint.isOpenEmbedding_coe
      have zc : z ∈ closure (upSet (extPath a0) ∩ downSet (extPath a1)) := by
        rw [emb.isEmbedding.closure_eq_preimage_closure_image]
        exact closure_mono gap hz
      obtain ⟨-, hD0, dis0, -⟩ := L0.line.sides
      obtain ⟨hU1, -, dis1, -⟩ := L1.line.sides
      constructor
      · by_contra hn
        have lo : z ∈ downSet (extPath a0) := by
          refine L0.line.mem_downSet_of_ray fun t ht r => ?_
          have re : (z - (t : ℂ) * Complex.I).re = m := by simp [zm]
          have := (L0.far _ re.ge).1 r
          simp at this
          exact hn (by linarith)
        have : Disjoint (downSet (extPath a0)) (closure (upSet (extPath a0))) :=
          (dis0.symm).closure_right hD0
        exact this.le_bot ⟨lo, closure_mono inter_subset_left zc⟩
      · by_contra hn
        have hi : z ∈ upSet (extPath a1) := by
          refine L1.line.mem_upSet_of_ray fun t ht r => ?_
          have re : (z + (t : ℂ) * Complex.I).re = m := by simp [zm]
          have := (L1.far _ re.ge).1 r
          simp at this
          exact hn (by linarith)
        have : Disjoint (upSet (extPath a1)) (closure (downSet (extPath a1))) :=
          dis1.closure_right hU1
        exact this.le_bot ⟨hi, closure_mono inter_subset_right zc⟩
    · obtain ⟨v, hv, z, hz, rfl⟩ := meets
      exact ⟨z, hz, hv⟩
  obtain ⟨P, he⟩ := key D e l f comp gap ch meets
  obtain ⟨P', he'⟩ := key D' e' l' f' comp' gap' ch' meets'
  have DD : D = D' := Pocket.unique P P' hm h01 B C
  refine ⟨DD, ?_⟩
  rw [← DD] at he'
  have pos : ∀ v : Sph, v ∈ pt '' (b '' Icc 0 1) ∩ pt '' (c '' Icc 0 1) →
      ∃ s t : ℝ, extPath b s = extPath c t ∧ v = pt (extPath b s) := by
    rintro v ⟨⟨z, ⟨s, hs, rfl⟩, rfl⟩, ⟨w, ⟨t, ht, rfl⟩, ew⟩⟩
    refine ⟨s, t, ?_, ?_⟩
    · rw [extPath_mid b hs, extPath_mid c ht]
      exact (OnePoint.coe_injective ew).symm
    · rw [extPath_mid b hs]
  obtain ⟨s, t, est, ev⟩ := pos e ent
  obtain ⟨s', t', est', ev'⟩ := pos e' ent'
  rcases lt_trichotomy s s' with h | h | h
  · exact (P.no_later hm h01 B C le est est' h (ev ▸ he)).elim
  · rw [ev, ev', h]
  · exact (P.no_later hm h01 B C le est' est h (ev' ▸ he')).elim

/-! ### Boundary arcs which start with a segment of the left edge -/

/-- The segment from `iH` to `iy`, then the path `w`. -/
def legPath (H y : ℝ) (w : ℝ → ℂ) (s : ℝ) : ℂ :=
  if s ≤ 1 / 2 then (((1 - 2 * s) * H + 2 * s * y : ℝ) : ℂ) * Complex.I else w (2 * s - 1)

theorem leg_image (H y : ℝ) (w : ℝ → ℂ) (w0 : w 0 = (y : ℂ) * Complex.I) :
    legPath H y w '' Icc 0 1 = (fun t : ℝ => (t : ℂ) * Complex.I) '' uIcc H y ∪ w '' Icc 0 1 := by
  have seg : uIcc H y = (fun s : ℝ => (1 - 2 * s) * H + 2 * s * y) '' Icc (0 : ℝ) (1 / 2) := by
    rw [← segment_eq_uIcc, segment_eq_image]
    ext v
    constructor
    · rintro ⟨θ, hθ, rfl⟩
      refine ⟨θ / 2, ⟨by linarith [hθ.1], by linarith [hθ.2]⟩, ?_⟩
      simp; ring
    · rintro ⟨s, hs, rfl⟩
      refine ⟨2 * s, ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
      simp
  apply Subset.antisymm
  · rintro _ ⟨s, hs, rfl⟩
    by_cases h : s ≤ 1 / 2
    · refine Or.inl ⟨(1 - 2 * s) * H + 2 * s * y, ?_, (if_pos h).symm⟩
      rw [seg]
      exact ⟨s, ⟨hs.1, h⟩, rfl⟩
    · refine Or.inr ⟨2 * s - 1, ⟨by linarith [not_le.1 h], by linarith [hs.2]⟩, ?_⟩
      exact (if_neg h).symm
  · rintro z (⟨v, hv, rfl⟩ | ⟨t, ht, rfl⟩)
    · rw [seg] at hv
      obtain ⟨s, hs, rfl⟩ := hv
      exact ⟨s, ⟨hs.1, hs.2.trans (by norm_num)⟩, if_pos hs.2⟩
    · rcases eq_or_lt_of_le ht.1 with h | h
      · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
        rw [legPath, if_pos le_rfl, ← h, w0]
        norm_num
      · refine ⟨(t + 1) / 2, ⟨by linarith, by linarith [ht.2]⟩, ?_⟩
        rw [legPath, if_neg (by linarith)]
        congr 1; ring

/-- The segment followed by a tail is a path. -/
theorem leg_path {m H y h : ℝ} (hm : 0 < m) (ne : H ≠ y) {w : ℝ → ℂ} (wc : ContinuousOn w (Icc 0 1))
    (wi : InjOn w (Icc 0 1)) (w0 : w 0 = (y : ℂ) * Complex.I)
    (wre : ∀ t ∈ Icc (0 : ℝ) 1, (w t).re ∈ Icc 0 m) (w1 : (w 1).re = m)
    (far : ∀ t ∈ Icc (0 : ℝ) 1, (w t).re = m → t = 1) (top : (w 1).im = h)
    (off : ∀ t ∈ Icc (0 : ℝ) 1, (w t).re = 0 → (w t).im ∈ uIcc H y → t = 0) :
    Path m H h (legPath H y w) := by
  have a : ∀ s : ℝ, s ≤ 1 / 2 → legPath H y w s = (((1 - 2 * s) * H + 2 * s * y : ℝ) : ℂ) * Complex.I :=
    fun s hs => if_pos hs
  have b : ∀ s : ℝ, 1 / 2 < s → legPath H y w s = w (2 * s - 1) := fun s hs => if_neg (not_le.2 hs)
  have tm : ∀ s ∈ Icc (0 : ℝ) 1, 1 / 2 < s → 2 * s - 1 ∈ Icc (0 : ℝ) 1 := fun s hs h =>
    ⟨by linarith, by linarith [hs.2]⟩
  have e1 : legPath H y w 1 = w 1 := by rw [b 1 (by norm_num)]; norm_num
  have cross : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s ≤ 1 / 2 → 1 / 2 < t →
      legPath H y w s ≠ legPath H y w t := by
    intro s hs t ht h1 h2 e
    rw [a s h1, b t h2] at e
    have re := congrArg Complex.re e
    have im := congrArg Complex.im e
    simp at re im
    have mem : (w (2 * t - 1)).im ∈ uIcc H y := by
      rw [← im, ← segment_eq_uIcc]
      exact ⟨1 - 2 * s, 2 * s, by linarith, by linarith [hs.1], by ring, by simp⟩
    have := off _ (tm t ht h2) re.symm mem
    linarith
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · have c1 : ContinuousOn (legPath H y w) (Icc 0 (1 / 2)) := by
      refine ContinuousOn.congr (f := fun s : ℝ => (((1 - 2 * s) * H + 2 * s * y : ℝ) : ℂ) * Complex.I)
        (by fun_prop) fun s hs => a s hs.2
    have c2 : ContinuousOn (legPath H y w) (Icc (1 / 2) 1) := by
      have : ContinuousOn (fun s => w (2 * s - 1)) (Icc (1 / 2) 1) :=
        wc.comp (by fun_prop) fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
      refine this.congr fun s hs => ?_
      rcases eq_or_lt_of_le hs.1 with h | h
      · rw [← h, a _ le_rfl]
        norm_num [w0]
      · exact b s h
    rw [← Icc_union_Icc_eq_Icc (a := (0 : ℝ)) (b := 1 / 2) (c := 1) (by norm_num) (by norm_num)]
    exact c1.union_of_isClosed c2 isClosed_Icc isClosed_Icc
  · intro s hs t ht e
    rcases le_or_gt s (1 / 2) with h1 | h1 <;> rcases le_or_gt t (1 / 2) with h2 | h2
    · rw [a s h1, a t h2] at e
      have := congrArg Complex.im e
      simp at this
      have : (s - t) * (y - H) = 0 := by linear_combination this / 2
      rcases mul_eq_zero.1 this with z | z
      · exact sub_eq_zero.1 z
      · exact absurd (sub_eq_zero.1 z).symm ne
    · exact absurd e (cross s hs t ht h1 h2)
    · exact absurd e.symm (cross t ht s hs h2 h1)
    · rw [b s h1, b t h2] at e
      have := wi (tm s hs h1) (tm t ht h2) e
      linarith
  · rw [a 0 (by norm_num)]; simp
  · intro s hs
    rcases le_or_gt s (1 / 2) with h1 | h1
    · rw [a s h1]; simp [hm.le]
    · rw [b s h1]; exact wre _ (tm s hs h1)
  · rw [e1]; exact w1
  · intro s hs e
    rcases le_or_gt s (1 / 2) with h1 | h1
    · rw [a s h1] at e
      simp at e
      linarith
    · rw [b s h1] at e
      have := far _ (tm s hs h1) e
      linarith
  · rw [e1]; exact top

theorem fin_ofFun {G : ℝ → Sph} (hG : ContinuousOn G unitInterval) :
    (Curve.ofFun G).finish = G 1 := by
  rw [N1_1.ofFun_eq_rawOf hG, N4_3Rep.finish_ofRaw]
  rfl

/-- The trace of a segment of the left edge followed by an arc which starts at its end. -/
theorem trace_leg (H y : ℝ) (Q : Curve) (hQ : Q.start = pt ((y : ℂ) * Complex.I)) :
    (((linePiece H y).map (atInfinity (fun z => z * Complex.I))).join Q).trace =
      pt '' ((fun t : ℝ => (t : ℂ) * Complex.I) '' uIcc H y) ∪ Q.trace := by
  set g : ℝ → Sph := fun t => realPt (H + t * (y - H)) with hg
  have gc : Continuous g := OnePoint.continuous_coe.comp (by fun_prop)
  have hrot : Continuous (atInfinity (fun z => z * Complex.I)) :=
    (Homeomorph.mulRight₀ Complex.I Complex.I_ne_zero).onePointCongr.continuous
  have e : linePiece H y = Curve.ofFun g := rfl
  have fin : ((linePiece H y).map (atInfinity (fun z => z * Complex.I))).finish = Q.start := by
    rw [hQ, e]
    have me : (Curve.ofFun g).map (atInfinity (fun z => z * Complex.I)) =
        Curve.ofFun (atInfinity (fun z => z * Complex.I) ∘ (Curve.ofFun g).run) := rfl
    have r1 : (Curve.ofFun g).run 1 = g 1 := fin_ofFun gc.continuousOn
    rw [me, fin_ofFun (hrot.comp_continuousOn (N1_2.continuousOn_run _)), Function.comp_apply, r1]
    show atInfinity _ (pt (((H + 1 * (y - H) : ℝ) : ℂ))) = _
    have : H + 1 * (y - H) = y := by ring
    rw [this]; rfl
  rw [← N1_1J.joinC_eq_join fin, N27_1.PrefixState.trace_joinC fin, N30_2Trace.trace_map _ hrot, e,
    N30_2Trace.trace_ofFun gc.continuousOn]
  congr 1
  rw [← segment_eq_uIcc, segment_eq_image']
  simp only [image_image]
  rfl

end IGBlueprint.Lib.N78_LastChamber

end
end N78_LastBanks

section N78_LastTail

/-!
# Node 78.2: the boundary arcs beside the middle line

`trace_tail` reads the trace of the part of a simple curve after one of its points.
`leg_down` and `leg_up` place a boundary arc, a segment of the left edge followed by a tail, on
one side of the middle line.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex

namespace IGBlueprint.Lib.N78_LastChamber

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N77_4 (Cross extPath extPath_left extPath_mid extPath_right mem_range_extPath)

theorem trace_tail {F : ℝ → Sph} (hF : ContinuousOn F unitInterval) (inj : InjOn F unitInterval)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    ((Curve.ofFun F).between (F τ) (Curve.ofFun F).finish).trace = F '' Icc τ 1 := by
  obtain ⟨φ, mono, surj, run⟩ := N5_2Fin.exists_clock hF
  have run' : ∀ s (hs : s ∈ Icc (0 : ℝ) 1), (Curve.ofFun F).run (φ ⟨s, hs⟩) = F s :=
    fun s hs => run ⟨s, hs⟩
  have one : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have φc : Continuous φ := mono.continuous_of_surjective surj
  have φ1 : φ ⟨1, one⟩ = ⟨1, one⟩ := by
    obtain ⟨u, hu⟩ := surj ⟨1, one⟩
    refine le_antisymm (φ ⟨1, one⟩).2.2 ?_
    have := mono (show u ≤ (⟨1, one⟩ : unitInterval) from u.2.2)
    rw [hu] at this
    exact this
  have times : ∀ a (ha : a ∈ Icc (0 : ℝ) 1), (Curve.ofFun F).firstTime {F a} = φ ⟨a, ha⟩ := by
    intro a ha
    have set_eq : {t ∈ unitInterval | (Curve.ofFun F).run t ∈ ({F a} : Set Sph)} =
        {(φ ⟨a, ha⟩ : ℝ)} := by
      ext t
      constructor
      · rintro ⟨ht, e⟩
        obtain ⟨u, hu⟩ := surj ⟨t, ht⟩
        have : F u = F a := by
          rw [← run u, hu]
          exact e
        have ua : u = ⟨a, ha⟩ := Subtype.ext (inj u.2 ha this)
        rw [mem_singleton_iff, ← ua, hu]
      · rintro rfl
        exact ⟨(φ ⟨a, ha⟩).2, run' a ha⟩
    unfold Curve.firstTime
    rw [set_eq]
    exact (csInf_pair _ _).trans (inf_eq_right.2 (φ ⟨a, ha⟩).2.2)
  have fin : (Curve.ofFun F).finish = F 1 := by
    show (Curve.ofFun F).run 1 = F 1
    have := run' 1 one
    rwa [φ1] at this
  unfold Curve.between
  rw [fin, times τ hτ, times 1 one, φ1,
    N15_1.trace_part _ (φ ⟨τ, hτ⟩).2.1 (φ ⟨τ, hτ⟩).2.2 le_rfl]
  apply Subset.antisymm
  · rintro _ ⟨t, ht, rfl⟩
    have tI : t ∈ Icc (0 : ℝ) 1 := ⟨(φ ⟨τ, hτ⟩).2.1.trans ht.1, ht.2⟩
    obtain ⟨u, hu⟩ := surj ⟨t, tI⟩
    by_cases h : τ ≤ (u : ℝ)
    · exact ⟨u, ⟨h, u.2.2⟩, by rw [← run u, hu]⟩
    · have le : φ u ≤ φ ⟨τ, hτ⟩ := mono (show (u : ℝ) ≤ τ from (not_le.1 h).le)
      rw [hu] at le
      have : t = φ ⟨τ, hτ⟩ := le_antisymm le ht.1
      exact ⟨τ, ⟨le_rfl, hτ.2⟩, by rw [this, run' τ hτ]⟩
  · rintro _ ⟨s, hs, rfl⟩
    have sI : s ∈ Icc (0 : ℝ) 1 := ⟨hτ.1.trans hs.1, hs.2⟩
    exact ⟨φ ⟨s, sI⟩, ⟨mono (show τ ≤ s from hs.1), (φ ⟨s, sI⟩).2.2⟩, run' s sI⟩

section Sides

variable {m H y : ℝ} {x w g : ℝ → ℂ}

theorem middle_ray (hm : 0 < m) (hx : Cross m H x) {z : ℂ} (zr : z.re ≤ 0) (zi : z.im = H) :
    z ∈ range (extPath x) := by
  refine mem_range_extPath.2 (Or.inl ⟨z.re, zr, ?_⟩)
  apply Complex.ext <;> simp [hx.zero, zi]

theorem middle_left (hx : Cross m H x) {z : ℂ} (hz : z ∈ range (extPath x)) (zr : z.re < 0) :
    z.im = H := by
  rcases mem_range_extPath.1 hz with ⟨s, -, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨s, hs, rfl⟩
  · simp [hx.zero]
  · exact absurd zr (not_lt.2 (hx.re t ht).1)
  · rw [add_re, hx.one, ofReal_re] at zr
    have := (hx.re 1 (right_mem_Icc.2 zero_le_one)).1
    rw [hx.one] at this
    linarith

/-- The boundary segment below the start of the middle line is below it. -/
theorem seg_down (hm : 0 < m) (hx : Cross m H x) {z : ℂ} (zr : z.re = 0) (zi : z.im ≤ H) :
    z ∈ closure (downSet (extPath x)) := by
  have L := hx.properLine hm
  rcases zi.lt_or_eq with h | h
  · have c : z ∈ closure ((fun t : ℝ => z - (t : ℂ)) '' Ioi 0) := by
      have cont : Continuous fun t : ℝ => z - (t : ℂ) := by fun_prop
      have mem : (0 : ℝ) ∈ closure (Ioi (0 : ℝ)) := by simp [closure_Ioi]
      have := image_closure_subset_closure_image cont
        (mem_image_of_mem (fun t : ℝ => z - (t : ℂ)) mem)
      simpa using this
    refine closure_mono ?_ c
    rintro _ ⟨t, ht, rfl⟩
    refine L.mem_downSet_of_ray fun s hs r => ?_
    have re : (z - (t : ℂ) - (s : ℂ) * I).re < 0 := by
      simp [zr]
      exact ht
    have := middle_left hx r re
    simp at this
    linarith
  · exact (L.subset_closure_sides (middle_ray hm hx zr.le h)).2

theorem seg_up (hm : 0 < m) (hx : Cross m H x) {z : ℂ} (zr : z.re = 0) (zi : H ≤ z.im) :
    z ∈ closure (upSet (extPath x)) := by
  have L := hx.properLine hm
  rcases zi.lt_or_eq with h | h
  · have c : z ∈ closure ((fun t : ℝ => z - (t : ℂ)) '' Ioi 0) := by
      have cont : Continuous fun t : ℝ => z - (t : ℂ) := by fun_prop
      have mem : (0 : ℝ) ∈ closure (Ioi (0 : ℝ)) := by simp [closure_Ioi]
      have := image_closure_subset_closure_image cont
        (mem_image_of_mem (fun t : ℝ => z - (t : ℂ)) mem)
      simpa using this
    refine closure_mono ?_ c
    rintro _ ⟨t, ht, rfl⟩
    refine L.mem_upSet_of_ray fun s hs r => ?_
    have re : (z - (t : ℂ) + (s : ℂ) * I).re < 0 := by
      simp [zr]
      exact ht
    have := middle_left hx r re
    simp at this
    linarith
  · exact (L.subset_closure_sides (middle_ray hm hx zr.le h.symm)).1

theorem leg_cases (w0 : w 0 = (y : ℂ) * I) (wg : w '' Icc 0 1 ⊆ range (extPath g))
    (w1 : ∀ s : ℝ, 0 ≤ s → w 1 + (s : ℂ) ∈ range (extPath g)) {z : ℂ}
    (hz : z ∈ range (extPath (legPath H y w))) :
    (z.re ≤ 0 ∧ z.im = H) ∨ (z.re = 0 ∧ z.im ∈ uIcc H y) ∨ z ∈ range (extPath g) := by
  have e0 : legPath H y w 0 = (H : ℂ) * I := by
    rw [legPath, if_pos (by norm_num)]
    norm_num
  have e1 : legPath H y w 1 = w 1 := by
    rw [legPath, if_neg (by norm_num)]
    norm_num
  rcases mem_range_extPath.1 hz with ⟨s, hs, rfl⟩ | h | ⟨s, hs, rfl⟩
  · exact Or.inl (by simp [e0, hs])
  · rw [leg_image H y w w0] at h
    rcases h with ⟨t, ht, rfl⟩ | h
    · exact Or.inr (Or.inl (by simp [ht]))
    · exact Or.inr (Or.inr (wg h))
  · exact Or.inr (Or.inr (by rw [e1]; exact w1 s hs))

theorem leg_down (hm : 0 < m) (hx : Cross m H x) (le : y ≤ H) (w0 : w 0 = (y : ℂ) * I)
    (wg : w '' Icc 0 1 ⊆ range (extPath g))
    (w1 : ∀ s : ℝ, 0 ≤ s → w 1 + (s : ℂ) ∈ range (extPath g))
    (hg : range (extPath g) ⊆ closure (downSet (extPath x))) :
    range (extPath (legPath H y w)) ⊆ closure (downSet (extPath x)) := by
  intro z hz
  rcases leg_cases w0 wg w1 hz with ⟨zr, zi⟩ | ⟨zr, zi⟩ | h
  · exact ((hx.properLine hm).subset_closure_sides (middle_ray hm hx zr zi)).2
  · rw [uIcc_of_ge le] at zi
    exact seg_down hm hx zr zi.2
  · exact hg h

theorem leg_up (hm : 0 < m) (hx : Cross m H x) (le : H ≤ y) (w0 : w 0 = (y : ℂ) * I)
    (wg : w '' Icc 0 1 ⊆ range (extPath g))
    (w1 : ∀ s : ℝ, 0 ≤ s → w 1 + (s : ℂ) ∈ range (extPath g))
    (hg : range (extPath g) ⊆ closure (upSet (extPath x))) :
    range (extPath (legPath H y w)) ⊆ closure (upSet (extPath x)) := by
  intro z hz
  rcases leg_cases w0 wg w1 hz with ⟨zr, zi⟩ | ⟨zr, zi⟩ | h
  · exact ((hx.properLine hm).subset_closure_sides (middle_ray hm hx zr zi)).1
  · rw [uIcc_of_le le] at zi
    exact seg_up hm hx zr zi.1
  · exact hg h

end Sides

end IGBlueprint.Lib.N78_LastChamber

end
end N78_LastTail

section N78_LastCore

/-!
# Node 78.2: the two legs of the pieces

For a held pair, the two pieces at a moving path are each a boundary segment followed by an arc.
`legs_second` and `legs_first` give them as paths of the strip, on the two sides of the middle line.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex

namespace IGBlueprint.Lib.N78_LastChamber

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N77_4 (Cross extPath uc run_eq_pt cross_uc)

/-- A held path of the strip which starts at the point of height `σ` of the left edge. -/
structure Held (m σ : ℝ) (c : Curve) : Prop where
  simple : c.Simple
  start : c.start = pt ((σ : ℂ) * I)
  finish : c.finish ∈ pt '' {z : ℂ | z.re = m}
  cl : c.trace ⊆ closure (pt '' {z : ℂ | z.re ∈ Ioo 0 m})
  first : c.firstTime (pt '' {z : ℂ | z.re = m}) = 1
  finite : pole ∉ c.trace

section

variable {m σ : ℝ} {c : Curve}

theorem Held.cross (hm : 0 < m) (h : Held m σ c) : Cross m σ (uc c) :=
  cross_uc hm h.simple h.finite h.start h.finish h.cl

theorem Held.run (h : Held m σ c) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : c.run t = pt (uc c t) :=
  run_eq_pt h.finite ht

theorem Held.path (hm : 0 < m) (h : Held m σ c) : Path m σ (uc c 1).im (uc c) := by
  refine { h.cross hm with far := fun t ht e => ?_, top := rfl }
  have le : c.firstTime (pt '' {z : ℂ | z.re = m}) ≤ t := by
    unfold Curve.firstTime
    refine csInf_le ⟨0, ?_⟩ (mem_insert_of_mem _ ⟨ht, uc c t, e, (h.run ht).symm⟩)
    rintro s (rfl | hs)
    · exact zero_le_one
    · exact hs.1.1
  rw [h.first] at le
  exact le_antisymm ht.2 le

theorem Held.trace (h : Held m σ c) : c.trace = pt '' (uc c '' Icc 0 1) := by
  rw [image_image]
  exact image_congr fun t ht => h.run ht

theorem deck_cont (k : ℤ) : Continuous (atInfinity (deck k)) := by
  have : deck k = fun w => (Homeomorph.addRight (fullTurn * k * I)) w := rfl
  rw [this]
  exact (Homeomorph.addRight (fullTurn * k * I)).onePointCongr.continuous

/-- The lift of a held path by `k` turns. -/
def lifted (c : Curve) (k : ℤ) (t : ℝ) : ℂ := uc c t + ((2 * Real.pi * k : ℝ) : ℂ) * I

theorem lifted_re (c : Curve) (k : ℤ) (t : ℝ) : (lifted c k t).re = (uc c t).re := by
  simp [lifted]

theorem lifted_im (c : Curve) (k : ℤ) (t : ℝ) :
    (lifted c k t).im = (uc c t).im + 2 * Real.pi * k := by
  simp [lifted]

theorem Held.lifted (hm : 0 < m) (h : Held m σ c) (k : ℤ) :
    Path m (σ + 2 * Real.pi * k) ((uc c 1).im + 2 * Real.pi * k)
      (IGBlueprint.Lib.N78_LastChamber.lifted c k) := by
  have P := h.path hm
  refine
    { cont := P.cont.add continuousOn_const
      inj := fun s hs t ht e => P.inj hs ht (add_right_cancel e)
      zero := ?_
      re := fun t ht => by rw [lifted_re]; exact P.re t ht
      one := by rw [lifted_re]; exact P.one
      far := fun t ht e => P.far t ht (by rwa [lifted_re] at e)
      top := by rw [lifted_im] }
  show uc c 0 + _ = _
  rw [P.zero]
  push_cast
  ring

theorem Held.shift_run (h : Held m σ c) (k : ℤ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    atInfinity (deck k) (c.run t) = pt (IGBlueprint.Lib.N78_LastChamber.lifted c k t) := by
  rw [h.run ht]
  show pt (deck k (uc c t)) = _
  congr 1
  simp [deck, IGBlueprint.Lib.N78_LastChamber.lifted, fullTurn]

theorem Held.shift_start (h : Held m σ c) (k : ℤ) :
    (c.map (atInfinity (deck k))).start = pt (((σ + 2 * Real.pi * k : ℝ) : ℂ) * I) := by
  have cont : ContinuousOn (atInfinity (deck k) ∘ c.run) unitInterval :=
    (deck_cont k).comp_continuousOn (N1_2.continuousOn_run c)
  unfold Curve.map
  rw [N4_3Rep.start_ofFun cont, Function.comp_apply]
  have : c.run 0 = pt ((σ : ℂ) * I) := h.start
  rw [this]
  show pt (deck k _) = _
  congr 1
  simp [deck, fullTurn]
  ring

theorem Held.shift_trace (h : Held m σ c) (k : ℤ) :
    (c.map (atInfinity (deck k))).trace =
      pt '' (IGBlueprint.Lib.N78_LastChamber.lifted c k '' Icc 0 1) := by
  rw [N30_2Trace.trace_map _ (deck_cont k), image_image]
  exact image_image (atInfinity (deck k)) c.run _ ▸ image_congr fun t ht => h.shift_run k ht

/-- The arc of a lift from the time `τ` on. -/
def tail (g : ℝ → ℂ) (τ t : ℝ) : ℂ := g (τ + t * (1 - τ))

theorem tail_mem {τ t : ℝ} (hτ : τ ∈ Ico (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    τ + t * (1 - τ) ∈ Icc (0 : ℝ) 1 := by
  have h1 : 0 ≤ 1 - τ := by linarith [hτ.2]
  constructor
  · nlinarith [mul_nonneg ht.1 h1, hτ.1]
  · nlinarith [mul_le_mul_of_nonneg_right ht.2 h1]

theorem tail_image (g : ℝ → ℂ) {τ : ℝ} (hτ : τ < 1) : tail g τ '' Icc 0 1 = g '' Icc τ 1 := by
  have pos : 0 < 1 - τ := by linarith
  have e : (fun t : ℝ => τ + t * (1 - τ)) '' Icc 0 1 = Icc τ 1 := by
    apply Subset.antisymm
    · rintro _ ⟨t, ht, rfl⟩
      constructor
      · nlinarith [mul_nonneg ht.1 pos.le]
      · nlinarith [mul_le_mul_of_nonneg_right ht.2 pos.le]
    · intro s hs
      refine ⟨(s - τ) / (1 - τ), ⟨div_nonneg (by linarith [hs.1]) pos.le, ?_⟩, ?_⟩
      · rw [div_le_one pos]
        linarith [hs.2]
      · show τ + (s - τ) / (1 - τ) * (1 - τ) = s
        rw [div_mul_cancel₀ _ pos.ne']
        ring
  rw [← e, image_image]
  rfl

/-- The leg made of the boundary segment from `H` to `y` and the tail of a path. -/
theorem tail_path {H y σ h τ : ℝ} {g : ℝ → ℂ} (hm : 0 < m) (ne : H ≠ y) (P : Path m σ h g)
    (hτ : τ ∈ Ico (0 : ℝ) 1) (at_τ : g τ = (y : ℂ) * I)
    (off : ∀ t ∈ Icc τ 1, (g t).re = 0 → (g t).im ∈ uIcc H y → t = τ) :
    Path m H h (legPath H y (tail g τ)) := by
  have pos : 0 < 1 - τ := by linarith [hτ.2]
  have one : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have maps : MapsTo (fun t : ℝ => τ + t * (1 - τ)) (Icc 0 1) (Icc 0 1) :=
    fun t ht => tail_mem hτ ht
  have e1 : τ + 1 * (1 - τ) = 1 := by ring
  refine leg_path hm ne (P.cont.comp (Continuous.continuousOn (by fun_prop)) maps) ?_ ?_
    (fun t ht => P.re _ (maps ht)) ?_ ?_ ?_ ?_
  · intro s hs t ht e
    have := P.inj (maps hs) (maps ht) e
    exact mul_right_cancel₀ pos.ne' (add_left_cancel this)
  · show g (τ + 0 * (1 - τ)) = _
    rw [zero_mul, add_zero, at_τ]
  · show (g (τ + 1 * (1 - τ))).re = m
    rw [e1]
    exact P.one
  · intro t ht e
    have := P.far _ (maps ht) e
    have h' : t * (1 - τ) = 1 * (1 - τ) := by rw [one_mul]; linarith
    exact mul_right_cancel₀ pos.ne' h'
  · show (g (τ + 1 * (1 - τ))).im = h
    rw [e1]
    exact P.top
  · intro t ht re im
    have mem : τ + t * (1 - τ) ∈ Icc τ 1 :=
      ⟨le_add_of_nonneg_right (mul_nonneg ht.1 pos.le), (maps ht).2⟩
    have := off _ mem re im
    have h' : t * (1 - τ) = 0 := by linarith
    exact (mul_eq_zero.1 h').resolve_right pos.ne'

/-- The arc from the point `pt (y I)` on, of a lift of a held path. -/
theorem between_lift (h : Held m σ c) (k : ℤ) {τ y : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1)
    (at_τ : IGBlueprint.Lib.N78_LastChamber.lifted c k τ = (y : ℂ) * I) :
    ((c.map (atInfinity (deck k))).between (pt ((y : ℂ) * I))
        (c.map (atInfinity (deck k))).finish).trace =
      pt '' (IGBlueprint.Lib.N78_LastChamber.lifted c k '' Icc τ 1) := by
  have cont : ContinuousOn (atInfinity (deck k) ∘ c.run) unitInterval :=
    (deck_cont k).comp_continuousOn (N1_2.continuousOn_run c)
  have inj : InjOn (atInfinity (deck k) ∘ c.run) unitInterval := by
    intro s hs t ht e
    apply h.simple hs ht
    have inj' : Function.Injective (atInfinity (deck k)) := by
      have : deck k = fun w => (Homeomorph.addRight (fullTurn * k * I)) w := rfl
      rw [this]
      exact (Homeomorph.addRight (fullTurn * k * I)).onePointCongr.injective
    exact inj' e
  have v : (atInfinity (deck k) ∘ c.run) τ = pt ((y : ℂ) * I) := by
    rw [Function.comp_apply, h.shift_run k hτ, at_τ]
  unfold Curve.map
  rw [← v, trace_tail cont inj hτ, image_image]
  exact image_congr fun t ht => h.shift_run k ⟨hτ.1.trans ht.1, ht.2⟩

theorem zero_shift (c : Curve) : c.map (atInfinity (deck 0)) = c := by
  have : atInfinity (deck 0) = id := by
    have e : deck 0 = id := by
      funext w
      simp [deck]
    rw [e]
    exact OnePoint.map_id
  unfold Curve.map
  rw [this, Function.id_comp]
  exact N1_2.ofFun_run (Quot.inductionOn c fun p => N4_3Rep.hasRep_ofRaw p)

theorem lifted_zero (c : Curve) : lifted c 0 = uc c := by
  funext t
  simp [lifted]

end

section

variable {m driver force : ℝ} {A X : Curve}

/-- The pieces of a path held at the driver, beside a path held at the force. -/
theorem legs_second (hm : 0 < m) (sep : force - driver ∈ Ioo 0 fullTurn)
    (hA : Held m driver A) (hX : Held m force X)
    (off : Disjoint (A.trace \ {A.start})
      (pt '' ((fun y : ℝ => (y : ℂ) * I) '' Icc (force - fullTurn) force)))
    (low : range (extPath (uc A)) ⊆ closure (downSet (extPath (uc X))))
    (high : range (extPath (lifted A 1)) ⊆ closure (upSet (extPath (uc X)))) :
    ∃ b c : ℝ → ℂ, ∃ h0 : ℝ,
      Path m force h0 b ∧ Path m force (h0 + 2 * Real.pi) c ∧
      Path m driver h0 (uc A) ∧ Path m (driver + 2 * Real.pi) (h0 + 2 * Real.pi) (lifted A 1) ∧
      range (extPath b) ⊆ closure (downSet (extPath (uc X))) ∧
      range (extPath c) ⊆ closure (upSet (extPath (uc X))) ∧
      (((linePiece force driver).map (atInfinity (fun z => z * I))).join A).trace =
        pt '' (b '' Icc 0 1) ∧
      (((linePiece force (driver + fullTurn)).map (atInfinity (fun z => z * I))).join
        (A.map (atInfinity (deck 1)))).trace = pt '' (c '' Icc 0 1) := by
  have turn : fullTurn = 2 * Real.pi := rfl
  have s1 := sep.1
  have s2 := sep.2
  rw [turn] at s2
  have P0 : Path m driver (uc A 1).im (uc A) := hA.path hm
  have P1 : Path m (driver + 2 * Real.pi) ((uc A 1).im + 2 * Real.pi) (lifted A 1) := by
    have := hA.lifted hm 1
    simpa only [Int.cast_one, mul_one] using this
  have X0 := hX.cross hm
  have zmem : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, zero_lt_one⟩
  have t0 : ∀ g : ℝ → ℂ, tail g 0 = g := fun g => by
    funext t
    simp [tail]
  have window : ∀ t ∈ Icc (0 : ℝ) 1, (uc A t).re = 0 →
      (uc A t).im ∈ Icc (force - 2 * Real.pi) force → t = 0 := by
    intro t ht re im
    by_contra ne
    have z : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
    have mem : A.run t ∈ A.trace \ {A.start} :=
      ⟨⟨t, ht, rfl⟩, fun e => ne (hA.simple ht z e)⟩
    refine off.ne_of_mem mem (b := A.run t) ?_ rfl
    have e : uc A t = ((uc A t).im : ℂ) * I := by
      apply Complex.ext <;> simp [re]
    rw [hA.run ht]
    exact ⟨_, ⟨(uc A t).im, by rw [turn]; exact im, e.symm⟩, rfl⟩
  have B : Path m force (uc A 1).im (legPath force driver (tail (uc A) 0)) := by
    refine tail_path hm (by linarith) P0 zmem P0.zero fun t ht re im => ?_
    rw [uIcc_of_ge (by linarith : driver ≤ force)] at im
    exact window t ht re ⟨by linarith [im.1], im.2⟩
  have C : Path m force ((uc A 1).im + 2 * Real.pi)
      (legPath force (driver + 2 * Real.pi) (tail (lifted A 1) 0)) := by
    refine tail_path hm (by linarith) P1 zmem P1.zero fun t ht re im => ?_
    rw [uIcc_of_le (by linarith : force ≤ driver + 2 * Real.pi)] at im
    rw [lifted_re] at re
    rw [lifted_im, Int.cast_one, mul_one] at im
    exact window t ht re ⟨by linarith [im.1], by linarith [im.2]⟩
  rw [t0] at B C
  have rb : ∀ g : ℝ → ℂ, ∀ s : ℝ, 0 ≤ s → g 1 + (s : ℂ) = extPath g (1 + s) := by
    intro g s hs
    rw [IGBlueprint.Lib.N77_4.extPath_right _ (by linarith)]
    push_cast
    ring
  have sub : ∀ g : ℝ → ℂ, g '' Icc 0 1 ⊆ range (extPath g) := by
    rintro g _ ⟨t, ht, rfl⟩
    exact ⟨t, IGBlueprint.Lib.N77_4.extPath_mid _ ht⟩
  refine ⟨_, _, _, B, C, P0, P1, ?_, ?_, ?_, ?_⟩
  · exact leg_down hm X0 (by linarith) P0.zero (sub _)
      (fun s hs => ⟨1 + s, (rb _ s hs).symm⟩) low
  · exact leg_up hm X0 (by linarith) P1.zero (sub _)
      (fun s hs => ⟨1 + s, (rb _ s hs).symm⟩) high
  · rw [trace_leg _ _ _ hA.start, leg_image _ _ _ P0.zero, image_union, ← hA.trace]
  · have st := hA.shift_start 1
    have tr := hA.shift_trace 1
    simp only [Int.cast_one, mul_one] at st
    rw [turn, trace_leg _ _ _ st, leg_image _ _ _ P1.zero, image_union, ← tr]

/-- The pieces of a path held at the force, beside a path held at the driver. -/
theorem legs_first (hm : 0 < m) (sep : force - driver ∈ Ioo 0 fullTurn)
    (hX : Held m driver X) (hA : Held m force A)
    (off0 : pt ((driver : ℂ) * I) ∉ A.openTrace)
    (off1 : pt (((driver + 2 * Real.pi : ℝ) : ℂ) * I) ∉ A.openTrace)
    (low : range (extPath (lifted A (-1))) ⊆ closure (downSet (extPath (uc X))))
    (high : range (extPath (uc A)) ⊆ closure (upSet (extPath (uc X)))) :
    let u := sSup {y ∈ Icc (force - fullTurn) driver |
      pt (y * I) ∈ (A.map (atInfinity (deck (-1)))).trace}
    let v := sInf {y ∈ Icc driver force | pt (y * I) ∈ A.trace}
    ∃ b c : ℝ → ℂ, ∃ h1 : ℝ,
      Path m driver (h1 - 2 * Real.pi) b ∧ Path m driver h1 c ∧
      Path m (force - 2 * Real.pi) (h1 - 2 * Real.pi) (lifted A (-1)) ∧ Path m force h1 (uc A) ∧
      range (extPath b) ⊆ closure (downSet (extPath (uc X))) ∧
      range (extPath c) ⊆ closure (upSet (extPath (uc X))) ∧
      (((linePiece driver u).map (atInfinity (fun z => z * I))).join
        ((A.map (atInfinity (deck (-1)))).between (pt (u * I))
          (A.map (atInfinity (deck (-1)))).finish)).trace = pt '' (b '' Icc 0 1) ∧
      (((linePiece driver v).map (atInfinity (fun z => z * I))).join
        (A.between (pt (v * I)) A.finish)).trace = pt '' (c '' Icc 0 1) := by
  intro u v
  have turn : fullTurn = 2 * Real.pi := rfl
  have s1 := sep.1
  have s2 := sep.2
  rw [turn] at s2
  have P1 : Path m force (uc A 1).im (uc A) := hA.path hm
  have P0 : Path m (force - 2 * Real.pi) ((uc A 1).im - 2 * Real.pi) (lifted A (-1)) := by
    have := hA.lifted hm (-1)
    simpa only [Int.cast_neg, Int.cast_one, mul_neg, mul_one, ← sub_eq_add_neg] using this
  have X0 := hX.cross hm
  have contI : Continuous fun y : ℝ => pt ((y : ℂ) * I) :=
    OnePoint.continuous_coe.comp (by fun_prop)
  have closed : ∀ d : Curve, IsClosed d.trace := fun d =>
    (isCompact_Icc.image (N17_2Window.continuous_run d)).isClosed
  -- the two nearest contacts
  have umem : u ∈ {y ∈ Icc (force - fullTurn) driver |
      pt (y * I) ∈ (A.map (atInfinity (deck (-1)))).trace} := by
    refine IsClosed.csSup_mem (isClosed_Icc.inter ((closed _).preimage contI)) ?_
      ⟨driver, fun y hy => hy.1.2⟩
    refine ⟨force - fullTurn, ⟨le_rfl, by rw [turn]; linarith⟩, ?_⟩
    have st := hA.shift_start (-1)
    have e : force - fullTurn = force + 2 * Real.pi * ((-1 : ℤ) : ℝ) := by
      rw [turn]; push_cast; ring
    rw [e, ← st]
    exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have vmem : v ∈ {y ∈ Icc driver force | pt (y * I) ∈ A.trace} := by
    refine IsClosed.csInf_mem (isClosed_Icc.inter ((closed _).preimage contI)) ?_
      ⟨driver, fun y hy => hy.1.1⟩
    refine ⟨force, ⟨by linarith, le_rfl⟩, ?_⟩
    rw [← hA.start]
    exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  -- their times
  obtain ⟨τu, τuI, eu⟩ : ∃ t ∈ Icc (0 : ℝ) 1, lifted A (-1) t = (u : ℂ) * I := by
    have := umem.2
    rw [hA.shift_trace] at this
    obtain ⟨_, ⟨t, ht, rfl⟩, e⟩ := this
    exact ⟨t, ht, OnePoint.coe_injective e⟩
  obtain ⟨τv, τvI, ev⟩ : ∃ t ∈ Icc (0 : ℝ) 1, uc A t = (v : ℂ) * I := by
    have := vmem.2
    rw [hA.trace] at this
    obtain ⟨_, ⟨t, ht, rfl⟩, e⟩ := this
    exact ⟨t, ht, OnePoint.coe_injective e⟩
  have not_one : ∀ t : ℝ, (uc A t).re = 0 → t ≠ 1 := by
    intro t re e
    rw [e, P1.one] at re
    exact hm.ne' re
  have τu1 : τu < 1 := by
    refine lt_of_le_of_ne τuI.2 (not_one τu ?_)
    rw [← lifted_re A (-1), eu]
    simp
  have τv1 : τv < 1 := by
    refine lt_of_le_of_ne τvI.2 (not_one τv ?_)
    rw [ev]
    simp
  -- neither contact is at the driver
  have udr : u < driver := by
    refine lt_of_le_of_ne umem.1.2 fun e => ?_
    have eA : uc A τu = ((driver + 2 * Real.pi : ℝ) : ℂ) * I := by
      have := eu
      rw [e] at this
      unfold lifted at this
      push_cast at this ⊢
      linear_combination this
    refine off1 ⟨τu, ⟨lt_of_le_of_ne τuI.1 fun z => ?_, τu1⟩, by rw [hA.run τuI, eA]⟩
    have := congrArg Complex.im eA
    rw [← z, P1.zero] at this
    simp at this
    linarith
  have vdr : driver < v := by
    refine lt_of_le_of_ne vmem.1.1 fun e => ?_
    have eA : uc A τv = (driver : ℂ) * I := by rw [ev, e]
    refine off0 ⟨τv, ⟨lt_of_le_of_ne τvI.1 fun z => ?_, τv1⟩, by rw [hA.run τvI, eA]⟩
    have := congrArg Complex.im eA
    rw [← z, P1.zero] at this
    simp at this
    linarith
  -- the two legs
  have B : Path m driver ((uc A 1).im - 2 * Real.pi) (legPath driver u (tail (lifted A (-1)) τu)) := by
    refine tail_path hm udr.ne' P0 ⟨τuI.1, τu1⟩ eu fun t ht re im => ?_
    have tI : t ∈ Icc (0 : ℝ) 1 := ⟨τuI.1.trans ht.1, ht.2⟩
    rw [uIcc_of_ge udr.le] at im
    have zi : lifted A (-1) t = ((lifted A (-1) t).im : ℂ) * I := by
      apply Complex.ext <;> simp [re]
    have mem : (lifted A (-1) t).im ∈ {y ∈ Icc (force - fullTurn) driver |
        pt (y * I) ∈ (A.map (atInfinity (deck (-1)))).trace} := by
      refine ⟨⟨umem.1.1.trans im.1, im.2⟩, ?_⟩
      rw [hA.shift_trace]
      exact ⟨_, ⟨t, tI, rfl⟩, congrArg pt zi⟩
    have le : (lifted A (-1) t).im ≤ u := le_csSup ⟨driver, fun y hy => hy.1.2⟩ mem
    have eq : (lifted A (-1) t).im = u := le_antisymm le im.1
    refine P0.inj tI τuI ?_
    rw [zi, eq, eu]
  have C : Path m driver (uc A 1).im (legPath driver v (tail (uc A) τv)) := by
    refine tail_path hm vdr.ne P1 ⟨τvI.1, τv1⟩ ev fun t ht re im => ?_
    have tI : t ∈ Icc (0 : ℝ) 1 := ⟨τvI.1.trans ht.1, ht.2⟩
    rw [uIcc_of_le vdr.le] at im
    have zi : uc A t = ((uc A t).im : ℂ) * I := by
      apply Complex.ext <;> simp [re]
    have mem : (uc A t).im ∈ {y ∈ Icc driver force | pt (y * I) ∈ A.trace} := by
      refine ⟨⟨im.1, im.2.trans vmem.1.2⟩, ?_⟩
      rw [hA.trace]
      exact ⟨_, ⟨t, tI, rfl⟩, congrArg pt zi⟩
    have ge : v ≤ (uc A t).im := csInf_le ⟨driver, fun y hy => hy.1.1⟩ mem
    have eq : (uc A t).im = v := le_antisymm im.2 ge
    refine P1.inj tI τvI ?_
    rw [zi, eq, ev]
  have rb : ∀ g : ℝ → ℂ, ∀ s : ℝ, 0 ≤ s → g 1 + (s : ℂ) = extPath g (1 + s) := by
    intro g s hs
    rw [IGBlueprint.Lib.N77_4.extPath_right _ (by linarith)]
    push_cast
    ring
  have sub : ∀ (g : ℝ → ℂ) (τ : ℝ), τ ∈ Ico (0 : ℝ) 1 → tail g τ '' Icc 0 1 ⊆ range (extPath g) := by
    rintro g τ hτ _ ⟨t, ht, rfl⟩
    exact ⟨_, IGBlueprint.Lib.N77_4.extPath_mid _ (tail_mem hτ ht)⟩
  have last : ∀ (g : ℝ → ℂ) (τ : ℝ), tail g τ 1 = g 1 := by
    intro g τ
    unfold tail
    congr 1
    ring
  have zu : tail (lifted A (-1)) τu 0 = (u : ℂ) * I := by simp [tail, eu]
  have zv : tail (uc A) τv 0 = (v : ℂ) * I := by simp [tail, ev]
  refine ⟨_, _, _, B, C, P0, P1, ?_, ?_, ?_, ?_⟩
  · exact leg_down hm X0 udr.le zu (sub _ _ ⟨τuI.1, τu1⟩)
      (fun s hs => ⟨1 + s, by rw [last, rb _ s hs]⟩) low
  · exact leg_up hm X0 vdr.le zv (sub _ _ ⟨τvI.1, τv1⟩)
      (fun s hs => ⟨1 + s, by rw [last, rb _ s hs]⟩) high
  · have mem := umem.2
    have st : ((A.map (atInfinity (deck (-1)))).between (pt (u * I))
        (A.map (atInfinity (deck (-1)))).finish).start = pt (u * I) := by
      unfold Curve.between
      rw [N1_1J.part_start]
      exact (N17_2Step.firstTime_spec mem).2
    rw [trace_leg _ _ _ st, leg_image _ _ _ zu, image_union, between_lift hA (-1) τuI eu,
      tail_image _ τu1]
  · have mem := vmem.2
    have st : (A.between (pt (v * I)) A.finish).start = pt (v * I) := by
      unfold Curve.between
      rw [N1_1J.part_start]
      exact (N17_2Step.firstTime_spec mem).2
    have tr : (A.between (pt (v * I)) A.finish).trace = pt '' (uc A '' Icc τv 1) := by
      have := between_lift hA 0 τvI (y := v) (by rw [lifted_zero]; exact ev)
      rwa [zero_shift, lifted_zero] at this
    rw [trace_leg _ _ _ st, leg_image _ _ _ zv, image_union, tr, tail_image _ τv1]

end

end IGBlueprint.Lib.N78_LastChamber

end
end N78_LastCore

section N78_2Lands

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
end N78_2Lands

section N78_2WordCore

/-! 78.2, `word_law`: the stopped chord of a turned word is the stopped chord of the word. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.QWord
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_2Fin IGBlueprint.Lib.N15_8Fin IGBlueprint.Lib.N6_3Nest

theorem rad34_exists (x : ℝ) (h : x < 1) : ∃ m, x < rad (3 / 4) m := by
  obtain ⟨m, hm⟩ := rad_exists h
  refine ⟨m, hm.trans_le ?_⟩
  unfold rad
  have h2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  have : (3 / 4 : ℝ) / ((m : ℝ) + 2) ≤ 1 / ((m : ℝ) + 2) := by
    gcongr
    norm_num
  linarith

/-- The two stopped paths are one curve. -/
theorem follow {ψ ψ' : Sph → Sph} {E : Set Sph} {e d : Curve}
    (hψ : ContinuousOn ψ (closure half)) (hψi : InjOn ψ (closure half))
    (hψp : ∀ u ∈ closure half, ψ u ≠ pole) (hE : IsClosed (E ∪ {pole}))
    (h0 : ψ (pt 0) ∉ E) (hfar : ∀ t : ℝ, 1 ≤ t → ψ (realPt t) ∈ E) (hfarp : ψ pole ∈ E)
    (hψ'c : ContinuousOn ψ' (closure half)) (hψ'i : InjOn ψ' (closure half))
    (hψ'p : ∀ u ∈ closure half, ψ' u ≠ pole)
    (hψ' : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ z.im → ψ' (pt (koe 1 1 z)) = ψ (pt (koe (-1) 1 z)))
    (he0 : e.run 0 = pt 0) (hd0 : d.run 0 = pt 0) (het : e.trace ⊆ closure half) (hdt : d.trace ⊆ closure half)
    (he1 : ψ (e.run 1) ∈ E) (hes : e.Simple) (hds : d.Simple)
    (hal : ∀ m, Along (koe (-1) 1) (koe 1 1) e d (rad (3 / 4) m)) :
    (e.map ψ).through (E ∪ {pole}) = (d.map ψ').through (E ∪ {pole}) := by
  have heI : MapsTo e.run unitInterval (closure half) := fun t ht => het (mem_image_of_mem _ ht)
  have hdI : MapsTo d.run unitInterval (closure half) := fun t ht => hdt (mem_image_of_mem _ ht)
  set F : ℝ → Sph := ψ ∘ e.run with hF
  set F' : ℝ → Sph := ψ' ∘ d.run with hF'
  have hFc : ContinuousOn F unitInterval := hψ.comp (run_cont e) heI
  have hF'c : ContinuousOn F' unitInterval := hψ'c.comp (run_cont d) hdI
  have hFi : InjOn F unitInterval := hψi.comp hes heI
  have hF'i : InjOn F' unitInterval := hψ'i.comp hds hdI
  have h1I : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  have h0I : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  have hFA : ∀ t ∈ unitInterval, F t ∈ E ∪ {pole} → F t ∈ E := fun t ht h => by
    rcases h with h | h
    · exact h
    · exact absurd h (hψp _ (heI ht))
  have hFz : F 0 ∉ E := by
    show ψ (e.run 0) ∉ E
    rw [he0]; exact h0
  obtain ⟨τ, hτI, hτb, hτh, hτe⟩ := N11_1FinFin.through_spec hFc hE
  have hτA : F τ ∈ E := by
    rcases hτI.2.lt_or_eq with h | h
    · exact hFA τ hτI (hτh h)
    · rw [h]; exact he1
  have hτ0 : 0 < τ := hτI.1.lt_of_ne fun h => hFz (h ▸ hτA)
  have hin : ∀ t ∈ Ico 0 τ, ∃ z ∈ ball (0 : ℂ) 1, e.run t = pt (koe (-1) 1 z) := by
    intro t ht
    have htI : t ∈ unitInterval := ⟨ht.1, ht.2.le.trans hτI.2⟩
    have hnE : ψ (e.run t) ∉ E := fun h => hτb t htI ht.2 (Or.inl h)
    have key : ∀ ζ : ℂ, (0 < ζ.im ∨ ζ.im = 0 ∧ 0 < -1 * ζ.re) → e.run t = pt (ζ + 1) →
        ∃ z ∈ ball (0 : ℂ) 1, e.run t = pt (koe (-1) 1 z) := by
      intro ζ hζ h
      obtain ⟨z, hz, -, hze⟩ := koe_surj (σ := -1) (by norm_num) one_pos hζ
      refine ⟨z, hz, ?_⟩
      rw [h, ← hze]
      congr 1
      push_cast; ring
    rcases N15_8Fin.closure_cases (heI htI) with h | h | ⟨x, h⟩
    · exact absurd (h ▸ hfarp) hnE
    · obtain ⟨w, hw, h⟩ := h
      refine key (w - 1) (Or.inl ?_) ?_
      · have him : 0 < w.im := hw
        simpa using him
      · rw [← h]; congr 1; ring
    · have hx : x < 1 := by
        by_contra hc
        exact hnE (h ▸ hfar x (not_lt.1 hc))
      refine key ((x : ℂ) - 1) (Or.inr ⟨by simp, ?_⟩) ?_
      · simp; linarith
      · rw [h]; show pt _ = pt _; congr 1; ring
  have hcov := cover_disk (e := e) (σ := -1) (by norm_num) (rad_mono (θ := 3 / 4) (by norm_num))
    rad34_exists hτI hin
  have hstep : ∀ S ∈ Ico 0 τ, ∃ s ∈ unitInterval, ψ' (d.run s) = ψ (e.run S) ∧
      ∀ u ∈ Icc 0 s, ∃ u' ∈ Icc 0 S, ψ' (d.run u) = ψ (e.run u') := by
    intro S hS
    obtain ⟨m, hm⟩ := hcov S hS
    obtain ⟨s, hs, ⟨z, hz, hz1, hz2⟩, h3⟩ := hal m S ⟨hS.1, hS.2.le.trans hτI.2⟩ hm
    have hb : ∀ z ∈ cdisk (rad (3 / 4) m), ψ' (pt (koe 1 1 z)) = ψ (pt (koe (-1) 1 z)) := fun z hz =>
      hψ' z (mem_ball_zero_iff.2 (hz.2.trans_lt (rad_lt_one (by norm_num) m))) hz.1
    refine ⟨s, hs, by rw [hz1, hz2]; exact hb z hz, fun u hu => ?_⟩
    obtain ⟨u', hu', z', hz', h4, h5⟩ := h3 u hu
    exact ⟨u', hu', by rw [h4, h5]; exact hb z' hz'⟩
  obtain ⟨σ, hσI, hσv, hσb⟩ := reach_gen (e := e) (d := d) (A := ψ) (B := ψ') hFc hF'c hτ0 hτI hstep
  have h00 : F' 0 = F 0 := by
    have hz := hψ' 0 (mem_ball_self one_pos) (by simp)
    have hk : ∀ c : ℝ, koe c 1 0 = 0 := fun c => by simp [koe]
    rw [hk, hk] at hz
    show ψ' (d.run 0) = ψ (e.run 0)
    rw [hd0, he0]; exact hz
  have hσv' : F' σ = F τ := hσv
  have hσ0 : 0 < σ := hσI.1.lt_of_ne fun h => by
    have h1 : F 0 = F τ := by rw [← h00, h, hσv']
    exact hτ0.ne (hFi h0I hτI h1)
  have hbef : ∀ u ∈ Ico 0 σ, F' u ∉ E ∪ {pole} := by
    intro u hu
    obtain ⟨u', hu', h⟩ := hσb u hu
    have h' : F' u = F u' := h
    rw [h']
    exact hτb u' ⟨hu'.1, hu'.2.le.trans hτI.2⟩ hu'.2
  obtain ⟨τ', hτ'I, hτ'b, hτ'h, hτ'e⟩ := N11_1FinFin.through_spec hF'c hE
  have hτσ : τ' = σ := by
    refine le_antisymm (not_lt.1 fun h => ?_) (not_lt.1 fun h => ?_)
    · exact hτ'b σ hσI h (Or.inl (hσv' ▸ hτA))
    · exact hbef τ' ⟨hτ'I.1, h⟩ (hτ'h (h.trans_le hσI.2))
  have hmul : ∀ c ∈ unitInterval, MapsTo (fun x : ℝ => c * x) unitInterval unitInterval :=
    fun c hc x hx => unitInterval.mul_mem hc hx
  have hinj : ∀ c : ℝ, 0 < c → InjOn (fun x : ℝ => c * x) unitInterval := fun c hc x _ y _ h =>
    mul_left_cancel₀ hc.ne' h
  show (Curve.ofFun F).through (E ∪ {pole}) = (Curve.ofFun F').through (E ∪ {pole})
  rw [hτe, hτ'e, hτσ]
  refine (N29_6.ofFun_eq_of_mem_arc (P := fun x => F (τ * x)) (G := fun x => F' (σ * x))
    (hFc.comp (by fun_prop) (hmul τ hτI)) (hFi.comp (hinj τ hτ0) (hmul τ hτI))
    (hF'c.comp (by fun_prop) (hmul σ hσI)) (hF'i.comp (hinj σ hσ0) (hmul σ hσI)) ?_ ?_ ?_).symm
  · intro u hu
    rcases hu.2.lt_or_eq with h | h
    · obtain ⟨u', hu', hh⟩ := hσb (σ * u) ⟨(hmul σ hσI hu).1, by nlinarith⟩
      refine ⟨u' / τ, ⟨div_nonneg hu'.1 hτ0.le, (div_le_one hτ0).2 hu'.2.le⟩, ?_⟩
      show F (τ * (u' / τ)) = F' (σ * u)
      rw [mul_div_cancel₀ _ hτ0.ne']; exact hh.symm
    · refine ⟨1, h1I, ?_⟩
      show F (τ * 1) = F' (σ * u)
      rw [h, mul_one, mul_one, hσv']
  · show F' (σ * 0) = F (τ * 0)
    rw [mul_zero, mul_zero, h00]
  · show F' (σ * 1) = F (τ * 1)
    rw [mul_one, mul_one, hσv']

/-- **The law.** The stopped chord of `v` in `ψ'` has the law of the stopped chord of `w` in `ψ`. -/
theorem law_turned {k : ℝ} (hk : flowing k) {w v : Word} (hw : w.ready) (hv : v.ready) (h : Turned k w v)
    {ψ ψ' : Sph → Sph} {E : Set Sph}
    (hψ : ContinuousOn ψ (closure half)) (hψi : InjOn ψ (closure half))
    (hψp : ∀ u ∈ closure half, ψ u ≠ pole) (hE : IsClosed (E ∪ {pole}))
    (h0 : ψ (pt 0) ∉ E) (hfar : ∀ t : ℝ, 1 ≤ t → ψ (realPt t) ∈ E) (hfarp : ψ pole ∈ E)
    (hψ'c : ContinuousOn ψ' (closure half)) (hψ'i : InjOn ψ' (closure half))
    (hψ'p : ∀ u ∈ closure half, ψ' u ≠ pole)
    (hψ' : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ z.im → ψ' (pt (koe 1 1 z)) = ψ (pt (koe (-1) 1 z)))
    (hbad : ∀ (s : Side) (r : ℝ), 0 ≤ r → w.cum s r ≤ -2 → ψ (realPt (s.sign * r)) ∈ E) :
    (inChart ψ (chordal k w)).map (fun c => c.through (E ∪ {pole}))
      = (inChart ψ' (chordal k v)).map (fun c => c.through (E ∪ {pole})) := by
  have hk0 : 0 < k := hk.1
  have hko : ordinary k := ⟨hk.1, hk.2.le⟩
  have hthr : Measurable fun c : Curve => c.through (E ∪ {pole}) := N37_3.measurable_through hE
  have hend : ∀ᵐ c ∂chordal k w, c.Simple ∧ ψ (c.run 1) ∈ E := by
    filter_upwards [N5_2.ae_chordal_simple_ready hk hw, N8_3Fin.ae_finish hko hw] with c hs hf
    refine ⟨hs, ?_⟩
    change ψ c.finish ∈ E
    by_cases hp : c.finish = pole
    · rw [hp]; exact hfarp
    obtain ⟨z, hz, him, hb⟩ := hf hp
    have hzr : (z.re : ℂ) = z := Complex.ext (by simp) (by simp [him])
    have hzp : c.finish = realPt z.re := by
      rw [hz]; show pt z = pt (z.re : ℂ); rw [hzr]
    rw [hzp]
    rcases hb with ⟨h0', h⟩ | ⟨h0', h⟩
    · have h' := hbad .right z.re h0' (by rw [N5_1End.cum_right_eq w hw.1]; exact h)
      simpa [Side.sign] using h'
    · have hc : w.cum .left (-z.re) = InteractingSLE.Theorem14.SB.Vq.wL w.xL w.ρL z.re := by
        have h4 : w.cum .left (-z.re)
            = ∑ i : Fin w.left.length, if |w.xL i| ≤ -z.re then w.ρL i else 0 := rfl
        rw [h4, ← Finset.sum_filter]
        unfold InteractingSLE.Theorem14.SB.Vq.wL
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [abs_of_nonpos (hw.1.2.1 i), neg_le_neg_iff]
      have h' := hbad .left (-z.re) (by linarith) (hc ▸ h)
      simpa [Side.sign] using h'
  obtain ⟨hmw, hlw⟩ := N9_4Fin.field_chord (w := w) hk0 hw.1
  obtain ⟨hmv, hlv⟩ := N9_4Fin.field_chord (w := v) hk0 hv.1
  have hT : AEMeasurable (through 1 1 (chi k)) (w.field k) :=
    (N15_8Fin.measurable_through _).aemeasurable
  have hmap : ∀ (u : Word), u.ready → ∀ χ : SphereMap, ContinuousOn χ (closure half) →
      AEMeasurable (fun c : Curve => c.map χ) (chordal k u) ∧
      AEMeasurable (fun c : Curve => (c.map χ).through (E ∪ {pole})) (chordal k u) := by
    intro u hu χ hχ
    have h1 : AEMeasurable (fun c : Curve => c.map χ) (chordal k u) :=
      N17_2Chart.aemeasurable_map N11_1FinFin.half_compact hχ (N11_3Fin.ae_trace_half hko hu)
    exact ⟨h1, hthr.comp_aemeasurable h1⟩
  have hone : ∀ (u : Word), u.ready → ∀ χ : SphereMap, ContinuousOn χ (closure half) →
      (inChart χ (chordal k u)).map (fun c => c.through (E ∪ {pole}))
        = (chordal k u).map (fun c => (c.map χ).through (E ∪ {pole})) := fun u hu χ hχ =>
    AEMeasurable.map_map_of_aemeasurable hthr.aemeasurable (hmap u hu χ hχ).1
  rw [hone w hw ψ hψ, hone v hv ψ' hψ'c]
  have hFw := (hmap w hw ψ hψ).2
  have hFv := (hmap v hv ψ' hψ'c).2
  rw [← hlw] at hFw ⊢
  rw [← hlv] at hFv ⊢
  rw [AEMeasurable.map_map_of_aemeasurable hFw hmw.aemeasurable]
  rw [← N15_8Fin.turned_law h] at hFv ⊢
  have h1 : AEMeasurable (graphPath k v) ((w.field k).map (through 1 1 (chi k))) := hmv.aemeasurable
  rw [AEMeasurable.map_map_of_aemeasurable h1 hT] at hFv ⊢
  rw [AEMeasurable.map_map_of_aemeasurable hFv (h1.comp_aemeasurable hT)]
  refine Measure.map_congr ?_
  have he : ∀ᵐ g ∂w.field k, (graphPath k w g).Simple ∧ ψ ((graphPath k w g).run 1) ∈ E := by
    have := hend
    rw [← hlw] at this
    exact ae_of_ae_map hmw.aemeasurable this
  have hd : ∀ᵐ g ∂w.field k, (graphPath k v (through 1 1 (chi k) g)).Simple := by
    have := N5_2.ae_chordal_simple_ready hk hv
    rw [← hlv, ← N15_8Fin.turned_law h] at this
    exact ae_of_ae_map hT (ae_of_ae_map h1 this)
  filter_upwards [he, hd, target_steps hk0 (local41 hk0) hw hv h] with g hg hg' hs
  exact follow (e := graphPath k w g) (d := graphPath k v (through 1 1 (chi k) g)) hψ hψi hψp hE h0 hfar
    hfarp hψ'c hψ'i hψ'p hψ' hs.1.1 hs.2.1.1 hs.1.2 hs.2.1.2 hg.2 hg.1 hg' hs.2.2

end IGBlueprint.QWord

end
end N78_2WordCore

section N78_2WordTurn

/-! # Words turned from one target to the other

Adding marks of weight zero changes neither the chordal law nor the boundary heights.
With enough such marks two words whose heights correspond off a countable set are `Turned`. -/

open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.QTurn
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N15_8Fin

/-- `w` with further marks of weight zero at the points of `S`. -/
noncomputable def addZeros (w : Word) (S : Finset ℝ) : Word :=
  ⟨(w.left ++ (S.filter (· < 0)).toList.map fun x => (x, (0 : ℝ))).mergeSort
      fun a b => decide (b.1 ≤ a.1),
   (w.right ++ (S.filter (0 ≤ ·)).toList.map fun x => (x, (0 : ℝ))).mergeSort
      fun a b => decide (a.1 ≤ b.1)⟩

variable {w : Word} {S : Finset ℝ}

theorem sum_left (f : ℝ × ℝ → ℝ) (hf : ∀ x, f (x, 0) = 0) :
    ((addZeros w S).left.map f).sum = (w.left.map f).sum := by
  unfold addZeros
  rw [((List.mergeSort_perm _ _).map f).sum_eq, List.map_append, List.sum_append]
  refine (congrArg _ (List.sum_eq_zero fun x hx => ?_)).trans (add_zero _)
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
  obtain ⟨y, -, rfl⟩ := List.mem_map.1 hp
  exact hf y

theorem sum_right (f : ℝ × ℝ → ℝ) (hf : ∀ x, f (x, 0) = 0) :
    ((addZeros w S).right.map f).sum = (w.right.map f).sum := by
  unfold addZeros
  rw [((List.mergeSort_perm _ _).map f).sum_eq, List.map_append, List.sum_append]
  refine (congrArg _ (List.sum_eq_zero fun x hx => ?_)).trans (add_zero _)
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
  obtain ⟨y, -, rfl⟩ := List.mem_map.1 hp
  exact hf y

theorem cum_addZeros (s : Side) (r : ℝ) : (addZeros w S).cum s r = w.cum s r := by
  rw [N61_1.cum_eq, N61_1.cum_eq]
  cases s
  · exact sum_left (fun p => if |p.1| ≤ r then p.2 else 0) (by simp)
  · exact sum_right (fun p => if |p.1| ≤ r then p.2 else 0) (by simp)

theorem heights_addZeros (k : ℝ) : (addZeros w S).heights k = w.heights k := by
  funext x
  rw [N7_1H.heights_eq, N7_1H.heights_eq]
  split_ifs
  · rw [sum_left (fun m => if x < m.1 then m.2 else 0) (by simp)]
  · rw [sum_right (fun m => if m.1 ≤ x then m.2 else 0) (by simp)]

theorem mem_left (m : ℝ × ℝ) :
    m ∈ (addZeros w S).left ↔ m ∈ w.left ∨ (m.1 ∈ S ∧ m.1 < 0) ∧ m.2 = 0 := by
  unfold addZeros
  simp only [List.mem_mergeSort, List.mem_append, List.mem_map, Finset.mem_toList,
    Finset.mem_filter]
  refine or_congr Iff.rfl ⟨?_, fun h => ⟨m.1, h.1, Prod.ext rfl h.2.symm⟩⟩
  rintro ⟨y, hy, rfl⟩
  exact ⟨hy, rfl⟩

theorem mem_right (m : ℝ × ℝ) :
    m ∈ (addZeros w S).right ↔ m ∈ w.right ∨ (m.1 ∈ S ∧ 0 ≤ m.1) ∧ m.2 = 0 := by
  unfold addZeros
  simp only [List.mem_mergeSort, List.mem_append, List.mem_map, Finset.mem_toList,
    Finset.mem_filter]
  refine or_congr Iff.rfl ⟨?_, fun h => ⟨m.1, h.1, Prod.ext rfl h.2.symm⟩⟩
  rintro ⟨y, hy, rfl⟩
  exact ⟨hy, rfl⟩

theorem marks_addZeros (x : ℝ) : x ∈ (addZeros w S).marks ↔ x ∈ w.marks ∨ x ∈ S := by
  rw [N7_1H.mem_marks, N7_1H.mem_marks]
  constructor
  · rintro (h | ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩)
    · exact Or.inl (Or.inl h)
    · rcases (mem_left m).1 hm with h | h
      · exact Or.inl (Or.inr (Or.inl ⟨m, h, rfl⟩))
      · exact Or.inr h.1.1
    · rcases (mem_right m).1 hm with h | h
      · exact Or.inl (Or.inr (Or.inr ⟨m, h, rfl⟩))
      · exact Or.inr h.1.1
  · rintro ((h | ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩) | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨m, (mem_left m).2 (Or.inl hm), rfl⟩)
    · exact Or.inr (Or.inr ⟨m, (mem_right m).2 (Or.inl hm), rfl⟩)
    · rcases lt_or_ge x 0 with h0 | h0
      · exact Or.inr (Or.inl ⟨(x, 0), (mem_left _).2 (Or.inr ⟨⟨h, h0⟩, rfl⟩), rfl⟩)
      · exact Or.inr (Or.inr ⟨(x, 0), (mem_right _).2 (Or.inr ⟨⟨h, h0⟩, rfl⟩), rfl⟩)

theorem ordered_addZeros (hw : w.ordered) : (addZeros w S).ordered := by
  have hL : ∀ m ∈ (addZeros w S).left, m.1 ≤ 0 := fun m hm => by
    rcases (mem_left m).1 hm with h | h
    · obtain ⟨i, hi⟩ := List.mem_iff_get.1 h
      rw [← hi]; exact hw.2.1 i
    · exact h.1.2.le
  have hR : ∀ m ∈ (addZeros w S).right, 0 ≤ m.1 := fun m hm => by
    rcases (mem_right m).1 hm with h | h
    · obtain ⟨i, hi⟩ := List.mem_iff_get.1 h
      rw [← hi]; exact hw.2.2.2 i
    · exact h.1.2
  have pL : (addZeros w S).left.Pairwise fun a b => b.1 ≤ a.1 := by
    refine (List.pairwise_mergeSort (le := fun (a b : ℝ × ℝ) => decide (b.1 ≤ a.1))
      (fun a b c hab hbc => ?_) (fun a b => ?_) _).imp fun h => of_decide_eq_true h
    · exact decide_eq_true ((of_decide_eq_true hbc).trans (of_decide_eq_true hab))
    · simpa using le_total b.1 a.1
  have pR : (addZeros w S).right.Pairwise fun a b => a.1 ≤ b.1 := by
    refine (List.pairwise_mergeSort (le := fun (a b : ℝ × ℝ) => decide (a.1 ≤ b.1))
      (fun a b c hab hbc => ?_) (fun a b => ?_) _).imp fun h => of_decide_eq_true h
    · exact decide_eq_true ((of_decide_eq_true hab).trans (of_decide_eq_true hbc))
    · simpa using le_total a.1 b.1
  refine ⟨fun i j hij => ?_, fun i => hL _ (List.get_mem _ i), fun i j hij => ?_,
    fun i => hR _ (List.get_mem _ i)⟩
  · rcases hij.lt_or_eq with h | h
    · exact List.pairwise_iff_get.1 pL i j h
    · rw [h]
  · rcases hij.lt_or_eq with h | h
    · exact List.pairwise_iff_get.1 pR i j h
    · rw [h]

/-- A ready word has both weights at the origin above the threshold. -/
theorem cum_zero_of_ready (hw : w.ready) (s : Side) : -2 < w.cum s 0 := by
  by_contra h
  push Not at h
  apply hw.2
  cases s
  · refine Or.inl ?_
    rw [Finset.sum_filter]
    refine le_of_eq_of_le ?_ h
    show _ = (∑ i : Fin w.left.length, if |(w.left.get i).1| ≤ 0 then (w.left.get i).2 else 0)
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : w.xL i = 0
    · have ha : |(w.left.get i).1| ≤ 0 := by
        show |w.xL i| ≤ 0
        rw [hi, abs_zero]
      exact (ite_eq_left hi).trans (ite_eq_left ha).symm
    · have ha : ¬ |(w.left.get i).1| ≤ 0 := fun h' => hi (abs_nonpos_iff.1 h')
      exact (ite_eq_right hi).trans (ite_eq_right ha).symm
  · refine Or.inr ?_
    rw [Finset.sum_filter]
    refine le_of_eq_of_le ?_ h
    show _ = (∑ i : Fin w.right.length, if |(w.right.get i).1| ≤ 0 then (w.right.get i).2 else 0)
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : w.xR i = 0
    · have ha : |(w.right.get i).1| ≤ 0 := by
        show |w.xR i| ≤ 0
        rw [hi, abs_zero]
      exact (ite_eq_left hi).trans (ite_eq_left ha).symm
    · have ha : ¬ |(w.right.get i).1| ≤ 0 := fun h' => hi (abs_nonpos_iff.1 h')
      exact (ite_eq_right hi).trans (ite_eq_right ha).symm

theorem ready_addZeros (hw : w.ready) : (addZeros w S).ready :=
  N5_2Fin.ready_of_cum (ordered_addZeros hw.1) fun s => by
    rw [cum_addZeros]; exact cum_zero_of_ready hw s

theorem chordal_addZeros {k : ℝ} (hk : 0 < k) (hw : w.ordered) :
    chordal k (addZeros w S) = chordal k w :=
  N14_1.chordal_eq_of_cum hk (ordered_addZeros hw) hw fun s r _ => cum_addZeros s r

/-- The heights of a word are constant near a point which is not a mark. -/
theorem heights_const (w : Word) (k : ℝ) {x : ℝ} (hx : x ∉ w.marks) :
    ∀ᶠ y in 𝓝 x, w.heights k y = w.heights k x := by
  have h0 : x ≠ 0 := fun h => hx ((N7_1H.mem_marks w x).2 (Or.inl h))
  have key : ∀ a : ℝ, a ≠ x → ∀ᶠ y in 𝓝 x, (y < a ↔ x < a) ∧ (a ≤ y ↔ a ≤ x) := by
    intro a ha
    rcases lt_or_gt_of_ne ha with h | h
    · filter_upwards [eventually_gt_nhds h] with y hy
      exact ⟨iff_of_false hy.not_gt h.not_gt, iff_of_true hy.le h.le⟩
    · filter_upwards [eventually_lt_nhds h] with y hy
      exact ⟨iff_of_true hy h, iff_of_false hy.not_ge h.not_ge⟩
  have hL : ∀ᶠ y in 𝓝 x, ∀ m ∈ {m | m ∈ w.left}, (y < m.1 ↔ x < m.1) := by
    refine (w.left.finite_toSet.eventually_all).2 fun m hm => ?_
    refine (key m.1 fun h => hx ?_).mono fun _ h => h.1
    exact (N7_1H.mem_marks w x).2 (Or.inr (Or.inl ⟨m, hm, h⟩))
  have hR : ∀ᶠ y in 𝓝 x, ∀ m ∈ {m | m ∈ w.right}, (m.1 ≤ y ↔ m.1 ≤ x) := by
    refine (w.right.finite_toSet.eventually_all).2 fun m hm => ?_
    refine (key m.1 fun h => hx ?_).mono fun _ h => h.2
    exact (N7_1H.mem_marks w x).2 (Or.inr (Or.inr ⟨m, hm, h⟩))
  filter_upwards [key 0 h0.symm, hL, hR] with y hy hyL hyR
  have eL : (w.left.map fun m => if y < m.1 then m.2 else 0)
      = w.left.map fun m => if x < m.1 then m.2 else 0 :=
    List.map_congr_left fun m hm => by simp only [hyL m hm]
  have eR : (w.right.map fun m => if m.1 ≤ y then m.2 else 0)
      = w.right.map fun m => if m.1 ≤ x then m.2 else 0 :=
    List.map_congr_left fun m hm => by simp only [hyR m hm]
  rw [N7_1H.heights_eq, N7_1H.heights_eq, eL, eR]
  simp only [hy.1]

/-- **Two words whose heights correspond off a countable set can be taken to be `Turned`.** -/
theorem turned_of {k : ℝ} {v : Word} (hw : w.ready) (hv : v.ready) {B : Set ℝ} (hB : B.Countable)
    (hd : ∀ x : ℝ, x ∉ B → v.heights k x
      = w.heights k (1 - (x + 1)⁻¹) + if x < -1 then 2 * π * chi k else 0) :
    ∃ w₁ v₁ : Word, w₁.ready ∧ v₁.ready ∧ Turned k w₁ v₁ ∧
      (0 < k → chordal k w₁ = chordal k w ∧ chordal k v₁ = chordal k v) ∧
      ∀ s r, w₁.cum s r = w.cum s r := by
  classical
  have fw := N7_1H.finite_marks w
  have fv := N7_1H.finite_marks v
  have fA : ((fun x : ℝ => 1 - (x + 1)⁻¹) '' (v.marks ∩ Ioi (-1))).Finite :=
    (fv.inter_of_left _).image _
  set w₁ := addZeros w fA.toFinset with hw₁
  have f₁ := N7_1H.finite_marks w₁
  have fC : (insert (-1) ((fun y : ℝ => (1 - y)⁻¹ - 1) '' (w₁.marks \ {1}))).Finite :=
    ((f₁.subset sdiff_subset).image _).insert _
  set v₁ := addZeros v fC.toFinset with hv₁
  have hinv : ∀ x : ℝ, (1 - (1 - (x + 1)⁻¹))⁻¹ - 1 = x := fun x => by
    rw [sub_sub_cancel, inv_inv]; ring
  have hne1 : ∀ x : ℝ, x ≠ -1 → 1 - (x + 1)⁻¹ ≠ 1 := fun x hx h => by
    have h' : (x + 1)⁻¹ = 0 := by linarith
    exact hx (by have := inv_eq_zero.1 h'; linarith)
  have hmem : ∀ x : ℝ, x ∉ v₁.marks → x ∉ v.marks ∧ x ≠ -1 ∧ 1 - (x + 1)⁻¹ ∉ w₁.marks := by
    intro x hx
    rw [hv₁, marks_addZeros, not_or, Finite.mem_toFinset, mem_insert_iff, not_or] at hx
    refine ⟨hx.1, hx.2.1, fun h => hx.2.2 ⟨_, ⟨h, hne1 x hx.2.1⟩, hinv x⟩⟩
  refine ⟨w₁, v₁, ready_addZeros hw, ready_addZeros hv, ⟨fun x hx => ?_, fun x hx h => ?_⟩,
    fun hk => ⟨chordal_addZeros hk hw.1, chordal_addZeros hk hv.1⟩,
    fun s r => cum_addZeros s r⟩
  · obtain ⟨hxv, hx1, hxw⟩ := hmem x hx
    refine ⟨hx1, hxw, ?_⟩
    have hxw' : 1 - (x + 1)⁻¹ ∉ w.marks := fun h => hxw ((marks_addZeros _).2 (Or.inl h))
    have ev : v₁.heights k = v.heights k := heights_addZeros k
    have ew : w₁.heights k = w.heights k := heights_addZeros k
    rw [ev, ew]
    have hc : ContinuousAt (fun y : ℝ => 1 - (y + 1)⁻¹) x :=
      continuousAt_const.sub ((continuousAt_id.add continuousAt_const).inv₀
        fun h : x + 1 = 0 => hx1 (by linarith))
    have hi : ∀ᶠ y in 𝓝 x, (y < -1 ↔ x < -1) := by
      rcases lt_or_gt_of_ne hx1 with h | h
      · exact (eventually_lt_nhds h).mono fun y hy => iff_of_true hy h
      · exact (eventually_gt_nhds h).mono fun y hy => iff_of_false hy.not_gt h.not_gt
    have hall := (heights_const v k hxv).and
      ((hc.eventually (heights_const w k hxw')).and hi)
    obtain ⟨y, ⟨h1, h2, h3⟩, hyB⟩ := mem_closure_iff_nhds.1 (hB.dense_compl ℝ x) _ hall
    rw [← h1, ← h2, hd y hyB]
    simp only [h3]
  · rw [hv₁, marks_addZeros, Finite.mem_toFinset, mem_insert_iff] at h
    rw [hw₁, marks_addZeros, Finite.mem_toFinset]
    rcases h with h | h | ⟨y, hy, h⟩
    · exact Or.inr ⟨x, ⟨h, hx⟩, rfl⟩
    · exact absurd h (ne_of_gt hx)
    · have e : 1 - (x + 1)⁻¹ = y := by
        rw [← h, sub_add_cancel, inv_inv]; ring
      rw [e]
      have := hy.1
      rw [hw₁, marks_addZeros, Finite.mem_toFinset] at this
      exact this

end IGBlueprint.QTurn

end N78_2WordTurn

section N78_2WordAbs

/-! # Two charts of one chamber and the two terminal words

The two charts differ by a Möbius map of the half plane fixing the origin. After a dilation,
and a mirror when the map turns the other way, their words are `Turned`. -/

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.QAbs
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_2Fin IGBlueprint.Lib.N15_8Fin IGBlueprint.Lib.N6_3Nest

/-- Direction of the outer edge seen from the chamber, at the boundary point `x`. -/
noncomputable def τ (x : ℝ) : ℝ := if 0 < x then π / 2 else -(3 * π / 2)

theorem pt_value {q : Sph} (h : q ≠ pole) : pt (value q) = q := by
  induction q using OnePoint.rec with
  | infty => exact absurd rfl h
  | coe z => rfl

theorem pt_inj {a b : ℂ} (h : pt a = pt b) : a = b := OnePoint.coe_injective h

theorem continuous_pt : Continuous pt := OnePoint.continuous_coe

theorem pt_mem {z : ℂ} (hz : 0 ≤ z.im) : pt z ∈ closure half := by
  have h : closure QuantumZipper.H = {z : ℂ | 0 ≤ z.im} := Complex.closure_setOf_lt_im 0
  have hz' : z ∈ closure QuantumZipper.H := by rw [h]; exact hz
  exact image_closure_subset_closure_image continuous_pt (mem_image_of_mem _ hz')

theorem realPt_mem (x : ℝ) : realPt x ∈ closure half := pt_mem (by simp)

theorem pole_mem : pole ∈ closure half := by
  have h : Tendsto (fun x : ℝ => realPt x) atTop (𝓝 pole) := by
    have h1 : Tendsto (Complex.ofReal) atTop (coclosedCompact ℂ) := by
      rw [coclosedCompact_eq_cocompact]
      exact Complex.isometry_ofReal.isClosedEmbedding.tendsto_cocompact.mono_left
        atTop_le_cocompact
    exact OnePoint.tendsto_coe_infty.comp h1
  exact isClosed_closure.mem_of_tendsto h (Eventually.of_forall realPt_mem)

theorem tendsto_realPt_atTop : Tendsto (fun x : ℝ => realPt x) atTop (𝓝[closure half] pole) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall realPt_mem⟩
  have h1 : Tendsto (Complex.ofReal) atTop (coclosedCompact ℂ) := by
    rw [coclosedCompact_eq_cocompact]
    exact Complex.isometry_ofReal.isClosedEmbedding.tendsto_cocompact.mono_left atTop_le_cocompact
  exact OnePoint.tendsto_coe_infty.comp h1

/-! ## The maps of the sphere used to normalise -/

theorem dil_inv {a : ℝ} (ha : a ≠ 0) (q : Sph) : dilation a (dilation a⁻¹ q) = q := by
  induction q using OnePoint.rec with
  | infty => rfl
  | coe z =>
    show pt ((a : ℂ) * (((a⁻¹ : ℝ) : ℂ) * z)) = pt z
    rw [Complex.ofReal_inv, mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.2 ha)]

theorem dil_inj {a : ℝ} (ha : a ≠ 0) : Function.Injective (dilation a) := by
  refine Function.LeftInverse.injective (g := dilation a⁻¹) fun q => ?_
  have h := dil_inv (inv_ne_zero ha) q
  rwa [inv_inv] at h

theorem dil_mapsTo {a : ℝ} (ha : 0 < a) : MapsTo (dilation a) (closure half) (closure half) := by
  refine MapsTo.closure ?_ (N1_1.continuous_dilation' ha.ne')
  rintro _ ⟨z, hz, rfl⟩
  refine ⟨(a : ℂ) * z, ?_, rfl⟩
  show 0 < ((a : ℂ) * z).im
  rw [Complex.im_ofReal_mul]
  exact mul_pos ha hz

theorem dil_realPt (a x : ℝ) : dilation a (realPt x) = realPt (a * x) := by
  show pt ((a : ℂ) * (x : ℂ)) = pt ((a * x : ℝ) : ℂ)
  rw [Complex.ofReal_mul]

theorem mirror_realPt (x : ℝ) : mirror (realPt x) = realPt (-x) := by
  show pt (-(star (x : ℂ))) = pt ((-x : ℝ) : ℂ)
  rw [Complex.star_def, Complex.conj_ofReal, Complex.ofReal_neg]

theorem mirror_inj : Function.Injective mirror :=
  Function.LeftInverse.injective (g := mirror) N1_1.mirror_mirror

/-! ## Stopped laws -/

theorem curve_map_eqOn {c : Curve} {f g : SphereMap} (h : EqOn f g c.trace) : c.map f = c.map g :=
  N17_2Chart.ofFun_congr fun u => h (mem_image_of_mem _ u.2)

theorem ae_map_curve {k : ℝ} (hk : flowing k) {w : Word} (hw : w.ready) {χ : SphereMap}
    (hχ : ContinuousOn χ (closure half)) :
    AEMeasurable (fun c : Curve => c.map χ) (chordal k w) :=
  N17_2Chart.aemeasurable_map N11_1FinFin.half_compact hχ
    (N11_3Fin.ae_trace_half ⟨hk.1, hk.2.le⟩ hw)

theorem prob_chordal {k : ℝ} (hk : flowing k) {w : Word} (hw : w.ready) :
    IsProbabilityMeasure (chordal k w) := by
  obtain ⟨hm, hl⟩ := N9_4Fin.field_chord (w := w) hk.1 hw.1
  have := N15_8Fin.isProb_field k w
  rw [← hl]
  exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance

/-- A chart precomposed with a symmetry, and the word of the transported chord. -/
theorem inChart_comp {k : ℝ} (hk : flowing k) {w u : Word} (hw : w.ready) (hu : u.ready)
    {ψ σ σ' : SphereMap} (hψ : ContinuousOn ψ (closure half)) (hσ : Continuous σ)
    (hσ' : Continuous σ') (hm : MapsTo σ (closure half) (closure half))
    (hm' : MapsTo σ' (closure half) (closure half)) (hinv : ∀ q, σ (σ' q) = q)
    (hlaw : chordal k u = (chordal k w).map fun c => c.map σ') :
    inChart (ψ ∘ σ) (chordal k u) = inChart ψ (chordal k w) := by
  have h1 := ae_map_curve hk hw hσ'.continuousOn
  have h2 := ae_map_curve hk hu (hψ.comp hσ.continuousOn hm)
  unfold inChart
  rw [hlaw] at h2 ⊢
  rw [AEMeasurable.map_map_of_aemeasurable h2 h1]
  refine Measure.map_congr ?_
  filter_upwards [N11_3Fin.ae_trace_half ⟨hk.1, hk.2.le⟩ hw] with c hc
  show (c.map σ').map (ψ ∘ σ) = c.map ψ
  have hc' : σ' '' c.trace ⊆ closure half := by
    rintro _ ⟨q, hq, rfl⟩
    exact hm' (hc hq)
  rw [N60_4Fin.map_comp hσ'.continuousOn ((hψ.comp hσ.continuousOn hm).mono hc')]
  refine curve_map_eqOn fun q _ => ?_
  show ψ (σ (σ' q)) = ψ q
  rw [hinv]

theorem through_pole {B : Curve} (h : pole ∉ B.trace) (E : Set Sph) :
    B.through (E ∪ {pole}) = B.through E := by
  have e : {t ∈ unitInterval | B.run t ∈ E ∪ {pole}} = {t ∈ unitInterval | B.run t ∈ E} := by
    ext t
    refine and_congr_right fun ht => ⟨fun h' => ?_, Or.inl⟩
    exact h'.resolve_right fun e => h ⟨t, ht, e⟩
  rw [Curve.through, Curve.through, Curve.firstTime, Curve.firstTime, e]

theorem stop_law {k : ℝ} (hk : flowing k) {w : Word} (hw : w.ready) {ψ : SphereMap}
    (hψ : ContinuousOn ψ (closure half)) (hψp : ∀ q ∈ closure half, ψ q ≠ pole) (E : Set Sph) :
    (inChart ψ (chordal k w)).map (fun c => c.through E)
      = (inChart ψ (chordal k w)).map (fun c => c.through (E ∪ {pole})) := by
  refine Measure.map_congr ?_
  have h : ∀ᵐ B ∂inChart ψ (chordal k w), pole ∉ B.trace := by
    unfold inChart
    refine (ae_map_iff (ae_map_curve hk hw hψ)
      (N15_3.measurableSet_mem_trace' pole).compl).2 ?_
    filter_upwards [N11_3Fin.ae_trace_half ⟨hk.1, hk.2.le⟩ hw] with c hc
    have hm : MapsTo c.run unitInterval (closure half) := fun t ht => hc (mem_image_of_mem _ ht)
    show pole ∉ (Curve.ofFun (ψ ∘ c.run)).trace
    rw [N30_2Trace.trace_ofFun (hψ.comp (run_cont c) hm)]
    rintro ⟨t, ht, e⟩
    exact hψp _ (hm ht) e
  filter_upwards [h] with B hB
  exact (through_pole hB E).symm

/-- A chart whose origin lies in the closed target gives the constant stopped curve. -/
theorem stop_const {k : ℝ} (hk : flowing k) {w : Word} (hw : w.ready) {χ : SphereMap}
    (hχ : ContinuousOn χ (closure half)) (hχp : ∀ q ∈ closure half, χ q ≠ pole)
    {A : Set Sph} (hA : IsClosed A) (h0 : χ (pt 0) ∈ A) :
    (inChart χ (chordal k w)).map (fun c => c.through A)
      = Measure.dirac (Curve.ofFun fun _ => χ (pt 0)) := by
  have hm := ae_map_curve hk hw hχ
  have hT : Measurable fun c : Curve => c.through A := N37_3.measurable_through hA
  have := prob_chordal hk hw
  unfold inChart
  rw [AEMeasurable.map_map_of_aemeasurable hT.aemeasurable hm]
  have he : (fun c : Curve => c.through A) ∘ (fun c : Curve => c.map χ)
      =ᵐ[chordal k w] fun _ => Curve.ofFun fun _ => χ (pt 0) := by
    filter_upwards [N15_1.ae_start_ready hk.1 hw,
      N11_3Fin.ae_trace_half ⟨hk.1, hk.2.le⟩ hw] with c hs hc
    have hmt : MapsTo c.run unitInterval (closure half) := fun t ht => hc (mem_image_of_mem _ ht)
    have hF : ContinuousOn (χ ∘ c.run) unitInterval := hχ.comp (run_cont c) hmt
    have hrun : c.run 0 = pt 0 := hs
    obtain ⟨t, htI, htb, -, hte⟩ := N11_1FinFin.through_spec (A := A) hF hA
    have ht0 : t = 0 := le_antisymm (not_lt.1 fun h => htb 0 ⟨le_rfl, zero_le_one⟩ h
      (show χ (c.run 0) ∈ A by rw [hrun]; exact h0)) htI.1
    show (Curve.ofFun (χ ∘ c.run)).through A = _
    rw [hte, ht0]
    refine N17_2Chart.ofFun_congr fun u => ?_
    show χ (c.run (0 * u)) = χ (pt 0)
    rw [zero_mul, hrun]
  rw [Measure.map_congr he, Measure.map_const, measure_univ, one_smul]

/-! ## The Möbius map between two charts -/

theorem mob_im (α β : ℝ) (ζ : ℂ) :
    ((α : ℂ) * ζ / ((β : ℂ) * ζ + 1)).im = α * ζ.im / Complex.normSq ((β : ℂ) * ζ + 1) := by
  rw [Complex.div_im]
  simp only [Complex.add_im, Complex.add_re, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.one_re, Complex.one_im]
  ring

theorem chart_mobius {ψ ψ' : SphereMap} {V : Set ℂ} {x y y' : Sph}
    (h : StripChart ψ (pt '' V) x y) (h' : StripChart ψ' (pt '' V) x y')
    (hp : pole ∉ closure (pt '' V)) :
    ∃ α β : ℝ, 0 < α ∧
      (∀ ζ : ℂ, 0 ≤ ζ.im → (β : ℂ) * ζ + 1 ≠ 0 →
        ψ' (pt ζ) = ψ (pt ((α : ℂ) * ζ / ((β : ℂ) * ζ + 1)))) ∧
      (β ≠ 0 → ψ' pole = ψ (realPt (α / β))) := by
  have h0 := h
  obtain ⟨⟨⟨⟨-, -, hfb, -, -⟩, hfc⟩, hf0, hfp⟩, hinj⟩ := h
  obtain ⟨⟨⟨⟨-, -, hgb', -, hgd'⟩, hgc⟩, hg0, -⟩, hinj'⟩ := h'
  have hne : ∀ χ : SphereMap, BijOn χ half (pt '' V) → ContinuousOn χ (closure half) →
      ∀ q ∈ closure half, χ q ≠ pole := fun χ hb hc q hq e =>
    hp (e ▸ hb.mapsTo.closure_of_continuousOn hc hq)
  have hne' := hne ψ' hgb' hgc
  have hm : ∀ z ∈ QuantumZipper.H, pt z ∈ half := fun z hz => ⟨z, hz, rfl⟩
  set g : ℂ → ℂ := localCoord ψ' with hg
  have hval : ∀ z : ℂ, 0 ≤ z.im → ψ' (pt z) = pt (g z) := fun z hz =>
    (pt_value (hne' _ (pt_mem hz))).symm
  have hgd : DifferentiableOn ℂ g QuantumZipper.H := fun z hz =>
    (hgd' z (hm z hz) (hne' _ (subset_closure (hm z hz)))).differentiableWithinAt
  have hgb : BijOn g QuantumZipper.H V := by
    refine ⟨fun z hz => ?_, fun a ha b hb e => ?_, fun v hv => ?_⟩
    · obtain ⟨v, hv, e⟩ := hgb'.mapsTo (hm z hz)
      rw [hval z (le_of_lt hz)] at e
      exact pt_inj e ▸ hv
    · refine pt_inj (hinj' (subset_closure (hm a ha)) (subset_closure (hm b hb)) ?_)
      rw [hval a (le_of_lt ha), hval b (le_of_lt hb), e]
    · obtain ⟨q, ⟨z, hz, rfl⟩, e⟩ := hgb'.surjOn (mem_image_of_mem pt hv)
      rw [hval z (le_of_lt hz)] at e
      exact ⟨z, hz, pt_inj e⟩
  obtain ⟨a, b, c, d, hdet, hM⟩ := N17_1Fin.exists_mobius h0 hgd hgb
  have hH : closure QuantumZipper.H = {z : ℂ | 0 ≤ z.im} := Complex.closure_setOf_lt_im 0
  have hwithin : ∀ (χ : SphereMap), ContinuousOn χ (closure half) → ∀ ζ : ℂ, 0 ≤ ζ.im →
      Tendsto (fun z => χ (pt z)) (𝓝[QuantumZipper.H] ζ) (𝓝 (χ (pt ζ))) := fun χ hc ζ hζ =>
    ((hc (pt ζ) (pt_mem hζ)).comp continuous_pt.continuousWithinAt
      fun z hz => subset_closure (hm z hz))
  have hg0t : Tendsto g (𝓝[QuantumZipper.H] ((0 : ℝ) : ℂ)) (𝓝 (g 0)) := by
    rw [Complex.ofReal_zero]
    refine OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff.2 ?_
    have h1 := hwithin ψ' hgc 0 (by simp)
    rw [hval 0 (by simp)] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact hval z (le_of_lt hz)
  have hx : pt (g 0) = x := (hval 0 (by simp)).symm.trans hg0
  have hd : d ≠ 0 := by
    intro hd
    subst hd
    rw [Complex.ofReal_zero] at hg0t
    have e := N17_1Fin.mobius_pole hfc hdet hM hg0t
    rw [hx, ← hf0] at e
    exact OnePoint.coe_ne_infty 0 (hinj (pt_mem (by simp)) pole_mem e)
  have hb : b = 0 := by
    have e := N17_1Fin.mobius_value hfc hdet hM (t := 0) (by simpa using hd) hg0t
    rw [hx, ← hf0] at e
    have e' := pt_inj (hinj (pt_mem (by simp)) (realPt_mem _) e)
    have e'' : (a * 0 + b) / (c * 0 + d) = 0 := by exact_mod_cast e'.symm
    rw [mul_zero, mul_zero, zero_add, zero_add, div_eq_zero_iff] at e''
    exact e''.resolve_right hd
  subst hb
  set α := a / d with hα
  set β := c / d with hβ
  have hα0 : 0 < α := by
    have h1 : 0 < a * d := by simpa using hdet
    have h2 : a / d = a * d / d ^ 2 := by field_simp
    rw [hα, h2]
    exact div_pos h1 (by positivity)
  have hmob : ∀ z : ℂ, QuantumZipper.CA.realMobius a 0 c d z
      = (α : ℂ) * z / ((β : ℂ) * z + 1) := by
    intro z
    have hd' : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hd
    have e : (β : ℂ) * z + 1 = ((c : ℂ) * z + d) / d := by
      rw [hβ, Complex.ofReal_div]; field_simp
    show ((a : ℂ) * z + ((0 : ℝ) : ℂ)) / ((c : ℂ) * z + d) = _
    rw [e, hα, Complex.ofReal_div, Complex.ofReal_zero, add_zero]
    field_simp
  have hden : ∀ z ∈ QuantumZipper.H, (β : ℂ) * z + 1 ≠ 0 := by
    intro z hz e
    by_cases hb0 : β = 0
    · rw [hb0] at e; simp at e
    have e' := congrArg Complex.im e
    simp at e'
    exact e'.elim hb0 (ne_of_gt hz)
  have hcont : ∀ ζ : ℂ, (β : ℂ) * ζ + 1 ≠ 0 →
      ContinuousAt (fun z : ℂ => (α : ℂ) * z / ((β : ℂ) * z + 1)) ζ := fun ζ hζ =>
    (continuousAt_const.mul continuousAt_id).div
      ((continuousAt_const.mul continuousAt_id).add continuousAt_const) hζ
  have him : ∀ ζ : ℂ, 0 ≤ ζ.im → 0 ≤ ((α : ℂ) * ζ / ((β : ℂ) * ζ + 1)).im := fun ζ hζ => by
    rw [mob_im]
    exact div_nonneg (mul_nonneg hα0.le hζ) (Complex.normSq_nonneg _)
  have hG : ∀ ζ : ℂ, 0 ≤ ζ.im → (β : ℂ) * ζ + 1 ≠ 0 →
      ψ' (pt ζ) = ψ (pt ((α : ℂ) * ζ / ((β : ℂ) * ζ + 1))) := by
    intro ζ hζ hζ1
    have : (𝓝[QuantumZipper.H] ζ).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.1 (by rw [hH]; exact hζ)
    have h1 := hwithin ψ' hgc ζ hζ
    have h2 : Tendsto (fun z : ℂ => ψ (pt ((α : ℂ) * z / ((β : ℂ) * z + 1))))
        (𝓝[QuantumZipper.H] ζ) (𝓝 (ψ (pt ((α : ℂ) * ζ / ((β : ℂ) * ζ + 1))))) := by
      refine (hfc _ (pt_mem (him ζ hζ))).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · exact (continuous_pt.continuousAt.comp (hcont ζ hζ1)).tendsto.mono_left
          nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with z hz
        exact pt_mem (him z (le_of_lt hz))
    refine tendsto_nhds_unique h1 (h2.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [hval z (le_of_lt hz), hM z hz, hmob]
  refine ⟨α, β, hα0, hG, fun hb0 => ?_⟩
  have h1 : Tendsto (fun t : ℝ => ψ' (realPt t)) atTop (𝓝 (ψ' pole)) :=
    (hgc pole pole_mem).tendsto.comp tendsto_realPt_atTop
  have hmt : Tendsto (fun t : ℝ => α * t / (β * t + 1)) atTop (𝓝 (α / β)) := by
    have h3 : Tendsto (fun t : ℝ => α / (β + t⁻¹)) atTop (𝓝 (α / (β + 0))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.add tendsto_inv_atTop_zero) (by simpa using hb0)
    rw [add_zero] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have e : β + t⁻¹ = (β * t + 1) / t := by field_simp
    rw [e, div_div_eq_mul_div]
  have h2 : Tendsto (fun t : ℝ => ψ (realPt (α * t / (β * t + 1)))) atTop
      (𝓝 (ψ (realPt (α / β)))) := by
    refine (hfc _ (realPt_mem _)).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨?_, Eventually.of_forall fun t => realPt_mem _⟩)
    exact ((continuous_pt.comp Complex.continuous_ofReal).tendsto _).comp hmt
  refine tendsto_nhds_unique h1 (h2.congr' ?_)
  have hne0 : ∀ᶠ t : ℝ in atTop, β * t + 1 ≠ 0 := by
    have h4 : ∀ᶠ t : ℝ in atTop, t ≠ -1 / β := eventually_ne_atTop _
    filter_upwards [h4] with t ht e
    exact ht (by field_simp; linarith)
  filter_upwards [hne0] with t ht
  have e := hG (t : ℂ) (by simp) (by exact_mod_cast ht)
  have e' : (α : ℂ) * t / ((β : ℂ) * t + 1) = ((α * t / (β * t + 1) : ℝ) : ℂ) := by push_cast; rfl
  rw [e'] at e
  exact e.symm

/-! ## Words under a dilation and under the mirror -/

theorem heights_wdil {c : ℝ} (hc : 0 < c) (w : Word) (k y : ℝ) :
    (N61_1.wdil c w).heights k y = w.heights k (y / c) := by
  have e1 : y / c < 0 ↔ y < 0 := by rw [div_lt_iff₀ hc, zero_mul]
  have e2 : (w.left.map fun p => if y < c * p.1 then p.2 else 0)
      = w.left.map fun p => if y / c < p.1 then p.2 else 0 :=
    List.map_congr_left fun p _ => by simp only [div_lt_iff₀' hc]
  have e3 : (w.right.map fun p => if c * p.1 ≤ y then p.2 else 0)
      = w.right.map fun p => if p.1 ≤ y / c then p.2 else 0 :=
    List.map_congr_left fun p _ => by simp only [le_div_iff₀' hc]
  rw [N7_1H.heights_eq, N7_1H.heights_eq, ← e2, ← e3]
  simp only [N61_1.wdil, List.map_map, e1]
  rfl

theorem cum_wdil_div {c : ℝ} (hc : 0 < c) (w : Word) (s : Side) (r : ℝ) :
    (N61_1.wdil c w).cum s r = w.cum s (r / c) := by
  rw [N61_1.cum_wdil, N61_1.cum_eq]
  refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
  simp only [abs_mul, abs_of_pos hc, le_div_iff₀' hc]

theorem swap_swap (w : Word) : w.swap.swap = w := by
  cases w
  simp [Word.swap, List.map_map, Function.comp_def]

theorem cum_swap (w : Word) (s : Side) (r : ℝ) : w.swap.cum s r = w.cum s.opp r := by
  cases s
  · have h := N15_3.cum_swap_right w.swap r
    rw [swap_swap] at h
    exact h.symm
  · exact N15_3.cum_swap_right w r

theorem ready_wdil {c : ℝ} (hc : 0 < c) {w : Word} (hw : w.ready) : (N61_1.wdil c w).ready :=
  ready_of_cum (N61_1.ordered_wdil hc hw.1) fun s => by
    rw [N61_1.cum_wdil_zero hc]; exact QTurn.cum_zero_of_ready hw s

theorem ready_swap {w : Word} (hw : w.ready) : w.swap.ready :=
  ready_of_cum (N15_3.ordered_swap hw.1) fun s => by
    rw [cum_swap]; exact QTurn.cum_zero_of_ready hw _

theorem heights_swap (w : Word) (k : ℝ) {y : ℝ} (hy : -y ∉ w.marks) :
    w.swap.heights k y = -w.heights k (-y) := by
  have h0 : y ≠ 0 := fun h => hy ((N7_1H.mem_marks w _).2 (Or.inl (by rw [h, neg_zero])))
  have hL : ∀ p ∈ w.left, p.1 ≠ -y := fun p hp e =>
    hy ((N7_1H.mem_marks w _).2 (Or.inr (Or.inl ⟨p, hp, e⟩)))
  have hR : ∀ p ∈ w.right, p.1 ≠ -y := fun p hp e =>
    hy ((N7_1H.mem_marks w _).2 (Or.inr (Or.inr ⟨p, hp, e⟩)))
  rw [N7_1H.heights_eq, N7_1H.heights_eq]
  simp only [Word.swap, List.map_map, Function.comp_def]
  rcases lt_or_gt_of_ne h0 with h | h
  · have e : (w.right.map fun p => if y < -p.1 then p.2 else 0)
        = w.right.map fun p => if p.1 ≤ -y then p.2 else 0 :=
      List.map_congr_left fun p hp => by
        have : y < -p.1 ↔ p.1 ≤ -y :=
          ⟨fun h => by linarith, fun h' => by
            have := lt_of_le_of_ne h' (hR p hp); linarith⟩
        simp only [this]
    have h' : ¬ -y < 0 := by linarith
    simp only [if_pos h, if_neg h', e, neg_mul]
  · have e : (w.left.map fun p => if -p.1 ≤ y then p.2 else 0)
        = w.left.map fun p => if -y < p.1 then p.2 else 0 :=
      List.map_congr_left fun p hp => by
        have : -p.1 ≤ y ↔ -y < p.1 :=
          ⟨fun h' => lt_of_le_of_ne (by linarith) (hL p hp).symm, fun h' => by linarith⟩
        simp only [this]
    have h' : ¬ y < 0 := by linarith
    have h'' : -y < 0 := by linarith
    simp only [if_neg h', if_pos h'', e, neg_mul, neg_neg]

theorem chordal_swap_wdil {k : ℝ} (hk : flowing k) {w : Word} (hw : w.ready) {c : ℝ} (hc : 0 < c) :
    chordal k (N61_1.wdil c w).swap
      = (chordal k w).map fun A => A.map (mirror ∘ dilation c) := by
  have h1 := ae_map_curve hk hw (N1_1.continuous_dilation' hc.ne').continuousOn
  have h2 := ae_map_curve hk (ready_wdil hc hw) N9_4Mirror.continuous_mirror.continuousOn
  rw [N15_3.chordal_swap hk.1 (N61_1.ordered_wdil hc hw.1), ← N1_1.map_eq_cmap' N1_1.iso_mirror]
  rw [N61_1.chordal_wdil' hk.1 hw.1 hc] at h2 ⊢
  rw [AEMeasurable.map_map_of_aemeasurable h2 h1]
  refine Measure.map_congr (Eventually.of_forall fun A => ?_)
  exact N60_4Fin.map_comp (N1_1.continuous_dilation' hc.ne').continuousOn
    N9_4Mirror.continuous_mirror.continuousOn

/-- Words with the same heights off a countable set have the same cumulative weights. -/
theorem cum_of_heights {k : ℝ} (hk : 0 < k) {w v : Word} (hw : w.ordered) (hv : v.ordered)
    {B : Set ℝ} (hB : B.Countable) (hd : ∀ x ∉ B, w.heights k x = v.heights k x)
    (s : Side) {r : ℝ} (hr : 0 ≤ r) : w.cum s r = v.cum s r := by
  have near : ∀ u : Word, ∀ᶠ y in 𝓝[>] r, u.cum s y = u.cum s r := by
    intro u
    have h : ∀ᶠ y in 𝓝[>] r, ∀ p ∈ {p | p ∈ u.atSide s}, (|p.1| ≤ y ↔ |p.1| ≤ r) := by
      refine ((u.atSide s).finite_toSet.eventually_all).2 fun p _ => ?_
      rcases le_or_gt |p.1| r with h | h
      · filter_upwards [self_mem_nhdsWithin] with y hy
        exact iff_of_true (h.trans (le_of_lt hy)) h
      · filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds h)] with y hy
        exact iff_of_false (not_le.2 hy) (not_le.2 h)
    filter_upwards [h] with y hy
    rw [N61_1.cum_eq, N61_1.cum_eq]
    exact congrArg List.sum (List.map_congr_left fun p hp => by simp only [hy p hp])
  have hsign : s.sign ≠ 0 ∧ |s.sign| = 1 := by cases s <;> simp [Side.sign]
  set C : Set ℝ := (fun y => s.sign * y) ⁻¹' (B ∪ (w.marks ∪ v.marks))
  have hC : C.Countable := (hB.union ((N7_1H.finite_marks w).union
    (N7_1H.finite_marks v)).countable).preimage (mul_right_injective₀ hsign.1)
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 ((near w).and (near v))
  obtain ⟨y, hyC, hy⟩ := (hC.dense_compl ℝ).exists_between (show r < u from hu)
  obtain ⟨e1, e2⟩ := hsub hy
  have hy0 : 0 < y := hr.trans_lt hy.1
  have hx : s.sign * y ∉ B ∧ s.sign * y ∉ w.marks ∧ s.sign * y ∉ v.marks := by
    refine ⟨fun h => hyC (Or.inl h), fun h => hyC (Or.inr (Or.inl h)),
      fun h => hyC (Or.inr (Or.inr h))⟩
  have h := hd _ hx.1
  rw [N14_1.heights_of_unmarked_cum hw k hx.2.1, N14_1.heights_of_unmarked_cum hv k hx.2.2] at h
  have habs : |s.sign * y| = y := by rw [abs_mul, hsign.2, one_mul, abs_of_pos hy0]
  have hl : lam k ≠ 0 := (N14_1.lam_pos' hk).ne'
  rw [habs] at h
  rw [← e1, ← e2]
  cases s
  · have hneg : Side.sign .left * y < 0 := by simp [Side.sign, hy0]
    rw [if_pos hneg, if_pos hneg] at h
    exact add_left_cancel (mul_left_cancel₀ (neg_ne_zero.2 hl) h)
  · have hpos : ¬ Side.sign .right * y < 0 := by simp [Side.sign, hy0.le]
    rw [if_neg hpos, if_neg hpos] at h
    exact add_left_cancel (mul_left_cancel₀ hl h)

/-! ## The law -/

theorem koe_target {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (him : 0 ≤ z.im) :
    0 ≤ (koe 1 1 z).im ∧ koe 1 1 z + 1 ≠ 0 ∧ koe (-1) 1 z = koe 1 1 z / (koe 1 1 z + 1) := by
  have hn : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  have h1 : (1 : ℂ) - z ≠ 0 := fun h => by
    rw [← sub_eq_zero.1 h, norm_one] at hn; exact lt_irrefl _ hn
  have h2 : (1 : ℂ) + z ≠ 0 := fun h => by
    have e : z = -1 := by linear_combination h
    rw [e, norm_neg, norm_one] at hn; exact lt_irrefl _ hn
  have k1 : koe 1 1 z = 4 * z / (1 - z) ^ 2 := by simp [koe]
  have k2 : koe (-1) 1 z = 4 * z / (1 + z) ^ 2 := by simp [koe]
  have e : koe 1 1 z + 1 = (1 + z) ^ 2 / (1 - z) ^ 2 := by
    rw [k1]; field_simp; ring
  refine ⟨?_, ?_, ?_⟩
  · have e' : koe 1 1 z = (4 * z * (starRingEnd ℂ (1 - z)) ^ 2)
        / ((Complex.normSq (1 - z) ^ 2 : ℝ) : ℂ) := by
      have h3 : (starRingEnd ℂ) (1 - z) ≠ 0 := (map_ne_zero _).2 h1
      rw [k1, Complex.ofReal_pow, ← Complex.mul_conj, mul_pow]
      field_simp
    rw [e', Complex.div_ofReal_im]
    refine div_nonneg ?_ (sq_nonneg _)
    have h4 : (4 * z * (starRingEnd ℂ (1 - z)) ^ 2).im = 4 * z.im * (1 - Complex.normSq z) := by
      simp only [pow_two, map_sub, map_one, Complex.mul_im, Complex.mul_re, Complex.sub_re,
        Complex.sub_im, Complex.one_re, Complex.one_im, Complex.conj_re, Complex.conj_im,
        Complex.re_ofNat, Complex.im_ofNat, Complex.normSq_apply]
      ring
    rw [h4]
    refine mul_nonneg (mul_nonneg (by norm_num) him) (sub_nonneg.2 ?_)
    rw [Complex.normSq_eq_norm_sq]
    exact pow_le_one₀ (norm_nonneg _) hn.le
  · rw [e]
    exact div_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h1)
  · rw [e, k1, k2]; field_simp

/-- Two normalised charts, the second at the other target. -/
theorem word_target {k : ℝ} (hk : flowing k) {u v : Word} (hu : u.ready) (hv : v.ready)
    {φ φ' : SphereMap} {E : Set Sph}
    (hφ : ContinuousOn φ (closure half)) (hφi : InjOn φ (closure half))
    (hφp : ∀ q ∈ closure half, φ q ≠ pole) (hE : IsClosed (E ∪ {pole}))
    (h0 : φ (pt 0) ∉ E) (hfar : ∀ t : ℝ, 1 ≤ t → φ (realPt t) ∈ E) (hfarp : φ pole ∈ E)
    (hφ'c : ContinuousOn φ' (closure half)) (hφ'i : InjOn φ' (closure half))
    (hφ'p : ∀ q ∈ closure half, φ' q ≠ pole)
    (hrel : ∀ ξ : ℂ, 0 ≤ ξ.im → ξ + 1 ≠ 0 → φ' (pt ξ) = φ (pt (ξ / (ξ + 1))))
    (hbad : ∀ (s : Side) (r : ℝ), 0 ≤ r → u.cum s r ≤ -2 → φ (realPt (s.sign * r)) ∈ E)
    {B : Set ℝ} (hB : B.Countable)
    (hd : ∀ x ∉ B, v.heights k x
      = u.heights k (1 - (x + 1)⁻¹) + if x < -1 then 2 * π * chi k else 0) :
    (inChart φ (chordal k u)).map (fun c => c.through (E ∪ {pole}))
      = (inChart φ' (chordal k v)).map (fun c => c.through (E ∪ {pole})) := by
  obtain ⟨u₁, v₁, hu₁, hv₁, hT, hc, hcum⟩ := QTurn.turned_of hu hv hB hd
  obtain ⟨e1, e2⟩ := hc hk.1
  rw [← e1, ← e2]
  refine QWord.law_turned hk hu₁ hv₁ hT hφ hφi hφp hE h0 hfar hfarp hφ'c hφ'i hφ'p
    (fun z hz him => ?_) fun s r hr h => hbad s r hr (hcum s r ▸ h)
  obtain ⟨a, b, c⟩ := koe_target hz him
  rw [c]
  exact hrel _ a b


/-- The hypotheses of `QWord.law_turned` after the two charts are normalised. -/
theorem word_norm {k : ℝ} (hk : flowing k) {w w' : Word} (hw : w.ready) (hw' : w'.ready)
    {ψ ψ' : SphereMap} {E : Set Sph}
    (hψ : ContinuousOn ψ (closure half)) (hψi : InjOn ψ (closure half))
    (hψp : ∀ u ∈ closure half, ψ u ≠ pole) (hE : IsClosed (E ∪ {pole}))
    (h0 : ψ (pt 0) ∉ E)
    (hfar : ∀ x t : ℝ, ψ (realPt x) ∈ E → 1 ≤ t → ψ (realPt (t * x)) ∈ E) (hpole : ψ pole ∈ E)
    (hψ'c : ContinuousOn ψ' (closure half)) (hψ'i : InjOn ψ' (closure half))
    (hψ'p : ∀ u ∈ closure half, ψ' u ≠ pole) (hpole' : ψ' pole ∈ E)
    {α β : ℝ} (hα : 0 < α)
    (hG : ∀ ζ : ℂ, 0 ≤ ζ.im → (β : ℂ) * ζ + 1 ≠ 0 →
      ψ' (pt ζ) = ψ (pt ((α : ℂ) * ζ / ((β : ℂ) * ζ + 1))))
    (hGp : β ≠ 0 → ψ' pole = ψ (realPt (α / β)))
    (hbad : ∀ (s : Side) (r : ℝ), 0 ≤ r → w.cum s r ≤ -2 → ψ (realPt (s.sign * r)) ∈ E)
    {B : Set ℝ} (hB : B.Countable)
    (hH : ∀ x ∉ B, β * x + 1 ≠ 0 ∧ w'.heights k x = w.heights k (α * x / (β * x + 1))
      + chi k * (τ (α * x / (β * x + 1)) - τ x)) :
    (inChart ψ (chordal k w)).map (fun c => c.through (E ∪ {pole}))
      = (inChart ψ' (chordal k w')).map (fun c => c.through (E ∪ {pole})) := by
  rcases lt_trichotomy β 0 with hβ | hβ | hβ
  · set b := -β with hb
    have hb0 : 0 < b := by rw [hb]; linarith
    have hbb : β = -b := by rw [hb, neg_neg]
    set a := α / b with ha
    have ha0 : 0 < a := div_pos hα hb0
    have hab : α / β = -a := by rw [hbb, div_neg]
    set u := (N61_1.wdil a⁻¹ w).swap with hu
    set v := (N61_1.wdil b w').swap with hv
    have hur : u.ready := ready_swap (ready_wdil (inv_pos.2 ha0) hw)
    have hvr : v.ready := ready_swap (ready_wdil hb0 hw')
    have hcm : ∀ c : ℝ, 0 < c → Continuous (dilation c) := fun c hc =>
      N1_1.continuous_dilation' hc.ne'
    have hmir := N9_4Mirror.continuous_mirror
    have hmm := N9_4Mirror.mirror_closure_half
    have hσ : ∀ c : ℝ, 0 < c → MapsTo (dilation c ∘ mirror) (closure half) (closure half) :=
      fun c hc => (dil_mapsTo hc).comp hmm
    have hσi : ∀ c : ℝ, 0 < c → InjOn (dilation c ∘ mirror) (closure half) :=
      fun c hc => ((dil_inj hc.ne').comp mirror_inj).injOn
    have key : ∀ (χ : SphereMap), ContinuousOn χ (closure half) → ∀ (z : Word), z.ready →
        ∀ c : ℝ, 0 < c → inChart (χ ∘ (dilation c ∘ mirror))
          (chordal k (N61_1.wdil c⁻¹ z).swap) = inChart χ (chordal k z) := by
      intro χ hχ z hz c hc
      refine inChart_comp (σ' := mirror ∘ dilation c⁻¹) hk hz
        (ready_swap (ready_wdil (inv_pos.2 hc) hz)) hχ ((hcm c hc).comp hmir)
        (hmir.comp (hcm _ (inv_pos.2 hc))) (hσ c hc) (hmm.comp (dil_mapsTo (inv_pos.2 hc)))
        (fun q => ?_) (chordal_swap_wdil hk hz (inv_pos.2 hc))
      show dilation c (mirror (mirror (dilation c⁻¹ q))) = q
      rw [N1_1.mirror_mirror, dil_inv hc.ne']
    have e1 := key ψ hψ w hw a ha0
    have e2 := key ψ' hψ'c w' hw' b⁻¹ (inv_pos.2 hb0)
    rw [inv_inv] at e2
    rw [← e1, ← e2]
    have hreal : ∀ x : ℝ, (ψ ∘ (dilation a ∘ mirror)) (realPt x) = ψ (realPt (α / β * x)) := by
      intro x
      show ψ (dilation a (mirror (realPt x))) = _
      rw [mirror_realPt, dil_realPt, hab, neg_mul, mul_neg]
    refine word_target (B := ((fun x => x / β) ⁻¹' B) ∪ {-1}
        ∪ (Neg.neg ⁻¹' (N61_1.wdil b w').marks)
        ∪ ((fun x : ℝ => -(1 - (x + 1)⁻¹)) ⁻¹' (N61_1.wdil a⁻¹ w).marks))
      hk hur hvr (hψ.comp ((hcm a ha0).comp hmir).continuousOn (hσ a ha0))
      (hψi.comp (hσi a ha0) (hσ a ha0)) (fun q hq => hψp _ (hσ a ha0 hq)) hE ?_ ?_ ?_
      (hψ'c.comp ((hcm _ (inv_pos.2 hb0)).comp hmir).continuousOn (hσ _ (inv_pos.2 hb0)))
      (hψ'i.comp (hσi _ (inv_pos.2 hb0)) (hσ _ (inv_pos.2 hb0)))
      (fun q hq => hψ'p _ (hσ _ (inv_pos.2 hb0) hq)) ?_ ?_ ?_ ?_
    · have h := hreal 0
      rw [mul_zero] at h
      have z : realPt 0 = pt 0 := by simp [realPt]
      rw [z] at h
      rw [h]; exact h0
    · intro t ht
      rw [hreal, mul_comm]
      exact hfar _ t (hGp hβ.ne ▸ hpole') ht
    · exact hpole
    · intro ξ hξ hξ1
      set ζ : ℂ := ((b⁻¹ : ℝ) : ℂ) * (-(star ξ)) with hζ
      have hζim : 0 ≤ ζ.im := by
        rw [hζ, Complex.im_ofReal_mul]
        refine mul_nonneg (inv_nonneg.2 hb0.le) ?_
        simpa using hξ
      have hbc : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hb0.ne'
      have hden : (β : ℂ) * ζ + 1 = (starRingEnd ℂ) (ξ + 1) := by
        rw [hζ, hbb, Complex.ofReal_neg, Complex.ofReal_inv, map_add, map_one, Complex.star_def]
        field_simp
      have h := hG ζ hζim (by rw [hden]; exact (map_ne_zero _).2 hξ1)
      show ψ' (pt ζ) = ψ (pt ((a : ℂ) * -(star (ξ / (ξ + 1)))))
      rw [h]
      congr 2
      rw [hden, hζ, ha]
      simp only [Complex.star_def, map_div₀, map_add, map_one, Complex.ofReal_div,
        Complex.ofReal_inv]
      ring
    · intro s r hr h
      rw [hu, cum_swap, cum_wdil_div (inv_pos.2 ha0), div_inv_eq_mul] at h
      have h' := hbad s.opp (r * a) (mul_nonneg hr ha0.le) h
      rw [hreal, hab]
      have e : -a * (s.sign * r) = s.opp.sign * (r * a) := by
        cases s <;> simp [Side.sign, Side.opp] <;> ring
      rw [e]; exact h'
    · have hfin : ∀ z : Word, z.marks.Countable := fun z => (N7_1H.finite_marks z).countable
      refine (((hB.preimage ?_).union (countable_singleton _)).union
        ((hfin _).preimage neg_injective)).union ((hfin _).preimage ?_)
      · intro x y h
        exact (div_left_inj' hβ.ne).1 h
      · intro x y h
        have h' : (x + 1)⁻¹ = (y + 1)⁻¹ := by
          have := neg_injective h
          linarith
        exact add_right_cancel (inv_injective h')
    · intro x hx
      simp only [mem_union, mem_preimage, mem_singleton_iff, not_or] at hx
      obtain ⟨⟨⟨hxB, hx1⟩, hxv⟩, hxu⟩ := hx
      have hx1' : x + 1 ≠ 0 := fun h => hx1 (by linarith)
      obtain ⟨-, hh⟩ := hH _ hxB
      have hbx : -x / b = x / β := by rw [hb, neg_div_neg_eq]
      have eg : α * (x / β) / (β * (x / β) + 1) = -(1 - (x + 1)⁻¹) * a := by
        rw [mul_div_cancel₀ _ hβ.ne, ha, hbb]
        field_simp
        ring
      rw [hv, hu, heights_swap _ _ hxv, heights_swap _ _ hxu, heights_wdil hb0,
        heights_wdil (inv_pos.2 ha0), hbx, div_inv_eq_mul, ← eg, hh]
      have et : τ (α * (x / β) / (β * (x / β) + 1)) - τ (x / β)
          = if x < -1 then -(2 * π) else 0 := by
        rw [eg]
        have s1 : 0 < x / β ↔ x < 0 := by
          rw [div_pos_iff]
          constructor
          · rintro (⟨-, h⟩ | ⟨h, -⟩)
            · linarith
            · exact h
          · exact fun h => Or.inr ⟨h, hβ⟩
        have s2 : 0 < -(1 - (x + 1)⁻¹) * a ↔ -1 < x ∧ x < 0 := by
          have e : 1 - (x + 1)⁻¹ = x / (x + 1) := by field_simp; ring
          rw [mul_pos_iff_of_pos_right ha0, neg_pos, e, div_neg_iff]
          constructor
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · linarith
            · exact ⟨by linarith, h1⟩
          · rintro ⟨h1, h2⟩
            exact Or.inr ⟨h2, by linarith⟩
        unfold τ
        simp only [s1, s2]
        rcases lt_or_gt_of_ne hx1 with h | h
        · have h1 : x < 0 := by linarith
          have h2 : ¬ (-1 < x ∧ x < 0) := fun h' => by linarith [h'.1]
          rw [if_neg h2, if_pos h1, if_pos h]; ring
        · have h2 : (-1 < x ∧ x < 0) ↔ x < 0 := ⟨fun h' => h'.2, fun h' => ⟨h, h'⟩⟩
          rw [if_neg (not_lt.2 h.le)]
          simp only [h2, sub_self]
      rw [et]
      split_ifs <;> ring
  · have hcm : ∀ c : ℝ, 0 < c → Continuous (dilation c) := fun c hc =>
      N1_1.continuous_dilation' hc.ne'
    set u := N61_1.wdil α⁻¹ w with hu
    have hur : u.ready := ready_wdil (inv_pos.2 hα) hw
    have hrel : EqOn ψ' (ψ ∘ dilation α) (closure half) := by
      refine EqOn.of_subset_closure (s := half) ?_ hψ'c
        (hψ.comp (hcm α hα).continuousOn (dil_mapsTo hα)) subset_closure Subset.rfl
      rintro _ ⟨z, hz, rfl⟩
      have h := hG z (le_of_lt hz) (by rw [hβ]; simp)
      rw [hβ] at h
      show ψ' (pt z) = ψ (pt ((α : ℂ) * z))
      rw [h]; simp
    have hh : ∀ x ∉ B, w'.heights k x = u.heights k x := by
      intro x hx
      obtain ⟨-, h⟩ := hH x hx
      rw [hβ, zero_mul, zero_add, div_one] at h
      have et : τ (α * x) = τ x := by
        unfold τ
        simp only [mul_pos_iff_of_pos_left hα]
      rw [h, et, sub_self, mul_zero, add_zero, hu, heights_wdil (inv_pos.2 hα), div_inv_eq_mul,
        mul_comm]
    have hch : chordal k w' = chordal k u :=
      N14_1.chordal_eq_of_cum hk.1 hw'.1 hur.1 fun s r hr =>
        cum_of_heights hk.1 hw'.1 hur.1 hB hh s hr
    have e1 : inChart (ψ ∘ dilation α) (chordal k u) = inChart ψ (chordal k w) :=
      inChart_comp (σ' := dilation α⁻¹) hk hw hur hψ (hcm α hα) (hcm _ (inv_pos.2 hα))
        (dil_mapsTo hα) (dil_mapsTo (inv_pos.2 hα)) (fun q => dil_inv hα.ne' q)
        (N61_1.chordal_wdil' hk.1 hw.1 (inv_pos.2 hα))
    have e2 : inChart ψ' (chordal k w') = inChart (ψ ∘ dilation α) (chordal k u) := by
      rw [hch]
      unfold inChart
      refine Measure.map_congr ?_
      filter_upwards [N11_3Fin.ae_trace_half ⟨hk.1, hk.2.le⟩ hur] with c hc
      exact curve_map_eqOn (hrel.mono hc)
    rw [e2, e1]
  · set a := α / β with ha
    have ha0 : 0 < a := div_pos hα hβ
    set u := N61_1.wdil a⁻¹ w with hu
    set v := N61_1.wdil β w' with hv
    have hur : u.ready := ready_wdil (inv_pos.2 ha0) hw
    have hvr : v.ready := ready_wdil hβ hw'
    have hcm : ∀ c : ℝ, 0 < c → Continuous (dilation c) := fun c hc =>
      N1_1.continuous_dilation' hc.ne'
    have key : ∀ (χ : SphereMap), ContinuousOn χ (closure half) → ∀ (z : Word), z.ready →
        ∀ c : ℝ, 0 < c → inChart (χ ∘ dilation c) (chordal k (N61_1.wdil c⁻¹ z))
          = inChart χ (chordal k z) := fun χ hχ z hz c hc =>
      inChart_comp (σ' := dilation c⁻¹) hk hz (ready_wdil (inv_pos.2 hc) hz) hχ (hcm c hc)
        (hcm _ (inv_pos.2 hc)) (dil_mapsTo hc) (dil_mapsTo (inv_pos.2 hc))
        (fun q => dil_inv hc.ne' q) (N61_1.chordal_wdil' hk.1 hz.1 (inv_pos.2 hc))
    have e1 := key ψ hψ w hw a ha0
    have e2 := key ψ' hψ'c w' hw' β⁻¹ (inv_pos.2 hβ)
    rw [inv_inv] at e2
    rw [← e1, ← e2]
    have hreal : ∀ x : ℝ, (ψ ∘ dilation a) (realPt x) = ψ (realPt (a * x)) := fun x => by
      show ψ (dilation a (realPt x)) = _
      rw [dil_realPt]
    have hbi := inv_pos.2 hβ
    refine word_target (B := ((fun x => x / β) ⁻¹' B) ∪ {-1}) hk hur hvr
      (hψ.comp (hcm a ha0).continuousOn (dil_mapsTo ha0))
      (hψi.comp (dil_inj ha0.ne').injOn (dil_mapsTo ha0))
      (fun q hq => hψp _ (dil_mapsTo ha0 hq)) hE ?_ ?_ ?_
      (hψ'c.comp (hcm _ hbi).continuousOn (dil_mapsTo hbi))
      (hψ'i.comp (dil_inj hbi.ne').injOn (dil_mapsTo hbi))
      (fun q hq => hψ'p _ (dil_mapsTo hbi hq)) ?_ ?_ ?_ ?_
    · have h := hreal 0
      rw [mul_zero] at h
      have z : realPt 0 = pt 0 := by simp [realPt]
      rw [z] at h
      rw [h]; exact h0
    · intro t ht
      rw [hreal, mul_comm]
      exact hfar _ t (hGp hβ.ne' ▸ hpole') ht
    · exact hpole
    · intro ξ hξ hξ1
      have hbc : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hβ.ne'
      set ζ : ℂ := ((β⁻¹ : ℝ) : ℂ) * ξ with hζ
      have hζim : 0 ≤ ζ.im := by
        rw [hζ, Complex.im_ofReal_mul]
        exact mul_nonneg hbi.le hξ
      have hden : (β : ℂ) * ζ + 1 = ξ + 1 := by
        rw [hζ, Complex.ofReal_inv, mul_inv_cancel_left₀ hbc]
      have h := hG ζ hζim (by rw [hden]; exact hξ1)
      show ψ' (pt ζ) = ψ (pt ((a : ℂ) * (ξ / (ξ + 1))))
      rw [h]
      congr 2
      rw [hden, hζ, ha, Complex.ofReal_div, Complex.ofReal_inv]
      ring
    · intro s r hr h
      rw [hu, cum_wdil_div (inv_pos.2 ha0), div_inv_eq_mul] at h
      have h' := hbad s (r * a) (mul_nonneg hr ha0.le) h
      rw [hreal]
      have e : a * (s.sign * r) = s.sign * (r * a) := by ring
      rw [e]; exact h'
    · exact (hB.preimage fun x y h => (div_left_inj' hβ.ne').1 h).union (countable_singleton _)
    · intro x hx
      simp only [mem_union, mem_preimage, mem_singleton_iff, not_or] at hx
      obtain ⟨hxB, hx1⟩ := hx
      have hx1' : x + 1 ≠ 0 := fun h => hx1 (by linarith)
      obtain ⟨-, hh⟩ := hH _ hxB
      have eg : α * (x / β) / (β * (x / β) + 1) = (1 - (x + 1)⁻¹) * a := by
        rw [mul_div_cancel₀ _ hβ.ne', ha]
        field_simp
        ring
      rw [hv, hu, heights_wdil hβ, heights_wdil (inv_pos.2 ha0), div_inv_eq_mul, ← eg, hh]
      have et : τ (α * (x / β) / (β * (x / β) + 1)) - τ (x / β)
          = if x < -1 then 2 * π else 0 := by
        rw [eg]
        have s1 : 0 < x / β ↔ 0 < x := div_pos_iff_of_pos_right hβ
        have s2 : 0 < (1 - (x + 1)⁻¹) * a ↔ 0 < x ∨ x < -1 := by
          have e : 1 - (x + 1)⁻¹ = x / (x + 1) := by field_simp; ring
          rw [mul_pos_iff_of_pos_right ha0, e, div_pos_iff]
          constructor
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact Or.inl h1
            · exact Or.inr (by linarith)
          · rintro (h1 | h1)
            · exact Or.inl ⟨h1, by linarith⟩
            · exact Or.inr ⟨by linarith, by linarith⟩
        unfold τ
        simp only [s1, s2]
        rcases lt_or_gt_of_ne hx1 with h | h
        · have h1 : ¬ 0 < x := by linarith
          rw [if_pos (Or.inr h), if_neg h1, if_pos h]; ring
        · have h2 : (0 < x ∨ x < -1) ↔ 0 < x :=
            ⟨fun h' => h'.resolve_right (by linarith), Or.inl⟩
          rw [if_neg (not_lt.2 h.le)]
          simp only [h2, sub_self]
      rw [et]
      split_ifs <;> ring

/-- **The law up to the closed target**, for two charts differing by a Möbius map. -/
theorem word_abs {k : ℝ} (hk : flowing k) {w w' : Word} (hw : w.ready) (hw' : w'.ready)
    {ψ ψ' : SphereMap} {E : Set Sph}
    (hψ : ContinuousOn ψ (closure half)) (hψi : InjOn ψ (closure half))
    (hψp : ∀ u ∈ closure half, ψ u ≠ pole) (hE : IsClosed (E ∪ {pole}))
    (hfar : ∀ x t : ℝ, ψ (realPt x) ∈ E → 1 ≤ t → ψ (realPt (t * x)) ∈ E) (hpole : ψ pole ∈ E)
    (hψ'c : ContinuousOn ψ' (closure half)) (hψ'i : InjOn ψ' (closure half))
    (hψ'p : ∀ u ∈ closure half, ψ' u ≠ pole) (hpole' : ψ' pole ∈ E)
    {α β : ℝ} (hα : 0 < α)
    (hG : ∀ ζ : ℂ, 0 ≤ ζ.im → (β : ℂ) * ζ + 1 ≠ 0 →
      ψ' (pt ζ) = ψ (pt ((α : ℂ) * ζ / ((β : ℂ) * ζ + 1))))
    (hGp : β ≠ 0 → ψ' pole = ψ (realPt (α / β)))
    (hbad : ∀ (s : Side) (r : ℝ), 0 ≤ r → w.cum s r ≤ -2 → ψ (realPt (s.sign * r)) ∈ E)
    {B : Set ℝ} (hB : B.Countable)
    (hH : ψ (pt 0) ∉ E → ∀ x ∉ B, β * x + 1 ≠ 0 ∧ w'.heights k x
      = w.heights k (α * x / (β * x + 1)) + chi k * (τ (α * x / (β * x + 1)) - τ x)) :
    (inChart ψ (chordal k w)).map (fun c => c.through E)
      = (inChart ψ' (chordal k w')).map (fun c => c.through E) := by
  rw [stop_law hk hw hψ hψp, stop_law hk hw' hψ'c hψ'p]
  by_cases h0 : ψ (pt 0) ∈ E
  · have h00 : ψ' (pt 0) = ψ (pt 0) := by
      have h := hG 0 (by simp) (by simp)
      simpa using h
    rw [stop_const hk hw hψ hψp hE (Or.inl h0),
      stop_const hk hw' hψ'c hψ'p hE (Or.inl (h00 ▸ h0)), h00]
  · exact word_norm hk hw hw' hψ hψi hψp hE h0 hfar hpole hψ'c hψ'i hψ'p hpole' hα hG hGp hbad
      hB (hH h0)

end IGBlueprint.QAbs

end N78_2WordAbs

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

section Root


-- word_law helpers of igx-s3 (board2/s3/clock/WordWrap.lean 67dda42c0cd6)
section QW
open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.QWrap
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.Lib.N5_2Fin
  IGBlueprint.Lib.N15_8Fin IGBlueprint.QAbs

theorem closed_one (I : AnnularCut) : IsClosed (I.oneEdge ∪ {pole}) := by
  refine (OnePoint.isClosed_iff_of_mem (Or.inr rfl)).2 ?_
  have e : ((↑) : ℂ → Sph) ⁻¹' (I.oneEdge ∪ {pole}) = {z : ℂ | z.re = I.modulus} := by
    ext z
    constructor
    · rintro (⟨w, hw, e⟩ | e)
      · rw [mem_setOf_eq, ← pt_inj e]; exact hw
      · exact absurd e (OnePoint.coe_ne_infty z)
    · exact fun h => Or.inl ⟨z, h, rfl⟩
  rw [e]
  exact isClosed_eq Complex.continuous_re continuous_const

theorem cum_adjacent (l r : ℝ) (s : Side) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (Word.adjacent l r).cum s ρ = if s = .left then l else r := by
  rw [N61_1.cum_eq]
  cases s <;> simp [Word.adjacent, Word.atSide, Side.select, hρ]

theorem cum_start (a b l r : ℝ) (s : Side) (ρ : ℝ) :
    (⟨[(a, l)], [(b, r)]⟩ : Word).cum s ρ
      = if s = .left then (if |a| ≤ ρ then l else 0) else (if |b| ≤ ρ then r else 0) := by
  rw [N61_1.cum_eq]
  cases s <;> simp [Word.atSide, Side.select]

theorem base_gt (p : PairParameters) (hp : p.good) (second : Bool) (I : AnnularCut) (A : Curve)
    (D : Chamber) (s : Side) {r : ℝ} (hr : 0 ≤ r) : -2 < (word p second I A D).cum s r := by
  have hl : 0 < lam p.q := N14_1.lam_pos' hp.1.1
  have h1 : 0 < p.d / lam p.q := div_pos hp.2.1 hl
  have h2 : 0 < (p.r - p.d) / lam p.q := div_pos (sub_pos.2 hp.2.2) hl
  have a : -2 < p.left := by unfold PairParameters.left; linarith
  have b : -2 < p.right := by unfold PairParameters.right; linarith
  have c : -2 < p.swap.left := by
    have e : p.swap.left = p.d / lam p.q - 2 := by
      show (p.r - (p.r - p.d)) / lam p.q - 2 = _
      rw [sub_sub_cancel]
    rw [e]; linarith
  have d : -2 < p.swap.right := by
    have e : p.swap.right = (p.r - p.d) / lam p.q - 2 := rfl
    rw [e]; linarith
  unfold AnnularCut.word
  dsimp only
  split_ifs
  · rw [PairParameters.word, cum_adjacent _ _ _ hr]; split_ifs <;> assumption
  · rw [cum_start]; split_ifs <;> first | assumption | norm_num
  · rw [PairParameters.word, cum_adjacent _ _ _ hr]; split_ifs <;> assumption

theorem inv_eq {f : SphereMap} (hf : InjOn f (closure half)) {q y : Sph} (hq : q ∈ closure half)
    (e : f q = y) : InverseOn f (closure half) y = q := by
  have h := Classical.epsilon_spec (p := fun x => x ∈ closure half ∧ f x = y) ⟨q, hq, e⟩
  exact hf h.1 hq (h.2.trans e.symm)

theorem abs_mob_le {α β : ℝ} (hα : 0 < α) {x v : ℝ} {s : Side} (hx : 0 ≤ s.sign * x)
    (hv : 0 ≤ s.sign * v) (h1 : 0 < β * x + 1) (h2 : 0 < β * v + 1) :
    |α * v / (β * v + 1)| ≤ |α * x / (β * x + 1)| ↔ |v| ≤ |x| := by
  have habs : ∀ y : ℝ, 0 ≤ s.sign * y → |y| = s.sign * y := by
    intro y hy
    cases s <;> simp only [Side.sign] at hy ⊢
    · rw [abs_of_nonpos (by linarith)]; ring
    · rw [abs_of_nonneg (by linarith)]; ring
  rw [abs_div, abs_div, abs_mul, abs_mul, abs_of_pos hα, abs_of_pos h1, abs_of_pos h2,
    div_le_div_iff₀ h2 h1]
  have e1 : α * |v| * (β * x + 1) = α * β * s.sign * v * x + α * |v| := by rw [habs v hv]; ring
  have e2 : α * |x| * (β * v + 1) = α * β * s.sign * v * x + α * |x| := by rw [habs x hx]; ring
  rw [e1, e2, add_le_add_iff_left]
  exact ⟨fun h => le_of_mul_le_mul_left h hα, fun h => mul_le_mul_of_nonneg_left h hα.le⟩

end IGBlueprint.QWrap

end QW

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
open IGBlueprint.Lib.N78_LastChamber (Held lifted lifted_zero legs_first legs_second chambers_agree)
attribute [-instance] IGBlueprint.curveTopology

/-! ### Measure theory: two conditional laws -/

section Gibbs
variable {α β : Type} [MeasurableSpace α] [MeasurableSpace β]

/-- A disintegration along the first coordinate is a composition product. -/
theorem eq_compProd [Nonempty β] {R : Measure (α × β)} [IsFiniteMeasure R] {K : α → Measure β}
    (h : Given R Prod.fst Prod.snd K) :
    ∃ κ : Kernel α β, IsMarkovKernel κ ∧ (∀ᵐ a ∂ R.map Prod.fst, κ a = K a) ∧ R = R.map Prod.fst ⊗ₘ κ := by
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
  have hae : ∀ᵐ a ∂ R.map Prod.fst, κ a = K a := by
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
    (h1 : ∀ᵐ x ∂ R.map Prod.fst, x ∈ S → Equivalent ((K x).restrict T) N)
    (h2 : ∀ᵐ y ∂ R.map Prod.snd, y ∈ T → Equivalent ((L y).restrict S) M)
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
  have e12 : ∀ᵐ x ∂ R, f1 x.1 = f2 x.2 := by
    filter_upwards [d1, ae_of_ae_map measurable_swap.aemeasurable d2, d3] with x a b c
    rw [← a, ← c]
    exact b
  have b2 : ∀ᵐ x ∂ R, f1 x.1 ≤ 2 := by
    have : ∀ᵐ a ∂ R.map Prod.fst, f1 a ≤ 2 := by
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
  have hm : 0 < I.modulus := hI.2.2.2.1
  have sep : I.force - I.driver ∈ Ioo 0 fullTurn := hs
  have key : ∀ C : Chamber, C ∈ I.disks A s →
      IsComp (I.strip \ ((I.pieces A s).1.trace ∪ (I.pieces A s).2.trace)) C.U ∧ C.marked ∧
        C.U ⊆ pt '' I.gap A s ∧ C.enter ∈ (I.pieces A s).1.trace ∩ (I.pieces A s).2.trace :=
    fun C h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  obtain ⟨comp, ⟨f, ch⟩, gap, ent⟩ := key D hD
  obtain ⟨comp', ⟨f', ch'⟩, gap', ent'⟩ := key D' hD'
  have pos : ∀ (Y : Curve) (k : ℤ),
      ((I.extendedLine Y).translate k).pos = IGBlueprint.Lib.N77_4.extPath (lifted Y k) := by
    intro Y k
    have e : (I.extendedLine Y).pos = IGBlueprint.Lib.N77_4.extPath (IGBlueprint.Lib.N77_4.uc Y) :=
      IGBlueprint.Lib.N77_4.pos_eq ⟨I.modulus, I.driver, I.force⟩ Y
    funext t
    show deck k ((I.extendedLine Y).pos t) = _
    rw [e]
    simp only [deck, IGBlueprint.Lib.N77_4.extPath, lifted, fullTurn]
    push_cast
    ring
  have held : ∀ (Y : Curve) (e : Bool), I.ordered (if s then (A, X) else (X, A)) →
      (Y = if e then (if s then (A, X) else (X, A)).2 else (if s then (A, X) else (X, A)).1) →
      pole ∉ Y.trace →
      Held I.modulus (if e then I.force else I.driver) Y := by
    intro Y e o hY hp
    have q := o.1 e
    rw [← hY] at q
    obtain ⟨q1, q2, q3, q4, q5, -⟩ := q
    exact ⟨q1, q2, q3, q4, q5, hp⟩
  have poles : pole ∉ (if s then (A, X) else (X, A)).1.trace ∧
      pole ∉ (if s then (A, X) else (X, A)).2.trace := by
    have o := h.1
    exact IGBlueprint.Lib.N77_4.no_pole ⟨I.modulus, I.driver, I.force⟩ _ _
      ⟨(o.1 false).1, (o.1 false).2.1, (o.1 false).2.2.1, (o.1 false).2.2.2.1⟩
      ⟨(o.1 true).1, (o.1 true).2.1, (o.1 true).2.2.1, (o.1 true).2.2.2.1⟩
      (fun j => ⟨(o.2.2 j).1, (o.2.2 j).2.1⟩)
  cases s
  · have o : I.ordered (X, A) := h.1
    have hX : Held I.modulus I.driver X := held X false h.1 rfl poles.1
    have hA : Held I.modulus I.force A := held A true h.1 rfl poles.2
    have off0 : pt ((I.driver : ℂ) * Complex.I) ∉ A.openTrace := by
      have q := (o.1 true).2.2.2.2.2 0 false
      have e : pt (deck 0 (value (I.start false))) = pt ((I.driver : ℂ) * Complex.I) := by
        show pt (deck 0 ((I.driver : ℂ) * Complex.I)) = _
        simp [deck]
      rwa [e] at q
    have off1 : pt (((I.driver + 2 * Real.pi : ℝ) : ℂ) * Complex.I) ∉ A.openTrace := by
      have q := (o.1 true).2.2.2.2.2 1 false
      have e : pt (deck 1 (value (I.start false))) =
          pt (((I.driver + 2 * Real.pi : ℝ) : ℂ) * Complex.I) := by
        show pt (deck 1 ((I.driver : ℂ) * Complex.I)) = _
        congr 1
        simp only [deck, fullTurn]
        push_cast
        ring
      rwa [e] at q
    have low : range (IGBlueprint.Lib.N77_4.extPath (lifted A (-1))) ⊆
        closure (IGBlueprint.Lib.N29_1.downSet
          (IGBlueprint.Lib.N77_4.extPath (IGBlueprint.Lib.N77_4.uc X))) := by
      have q := (o.2.2 (-1)).2.1.2.2.1
      change range ((I.extendedLine A).translate (-1)).pos ⊆
        closure (IGBlueprint.Lib.N29_1.downSet ((I.extendedLine X).translate (-1 + 1)).pos) at q
      rw [pos, pos, show (-1 + 1 : ℤ) = 0 by ring, lifted_zero X] at q
      exact q
    have high : range (IGBlueprint.Lib.N77_4.extPath (IGBlueprint.Lib.N77_4.uc A)) ⊆
        closure (IGBlueprint.Lib.N29_1.upSet
          (IGBlueprint.Lib.N77_4.extPath (IGBlueprint.Lib.N77_4.uc X))) := by
      have q := (o.2.2 0).1.2.2.2
      change range ((I.extendedLine A).translate 0).pos ⊆
        closure (IGBlueprint.Lib.N29_1.upSet ((I.extendedLine X).translate 0).pos) at q
      rw [pos, pos, lifted_zero, lifted_zero] at q
      exact q
    obtain ⟨b, c, h1, Pb, Pc, P0, P1, hb, hc, tB, tC⟩ :=
      legs_first hm sep hX hA off0 off1 low high
    have eB : (I.pieces A false).1.trace = pt '' (b '' Icc 0 1) := tB
    have eC : (I.pieces A false).2.trace = pt '' (c '' Icc 0 1) := tC
    rw [eB, eC] at comp comp' ent ent'
    have g : ∀ C : Set Sph, C ⊆ pt '' I.gap A false →
        C ⊆ pt '' (IGBlueprint.Lib.N29_1.upSet (IGBlueprint.Lib.N77_4.extPath (lifted A (-1))) ∩
          IGBlueprint.Lib.N29_1.downSet
            (IGBlueprint.Lib.N77_4.extPath (IGBlueprint.Lib.N77_4.uc A))) := by
      intro C hC
      have eg : I.gap A false =
          IGBlueprint.Lib.N29_1.upSet ((I.extendedLine A).translate (-1)).pos ∩
            IGBlueprint.Lib.N29_1.downSet ((I.extendedLine A).translate 0).pos := by
        have z : (I.extendedLine A).translate 0 = I.extendedLine A := by
          show ({I.extendedLine A with pos := deck 0 ∘ (I.extendedLine A).pos} : Passage) = _
          have : deck 0 = id := by funext w; simp [deck]
          rw [this]
          rfl
        rw [z]
        rfl
      rwa [eg, pos, pos, lifted_zero] at hC
    exact chambers_agree hm (by linarith [Real.pi_pos]) (hX.cross hm) Pb Pc P0 P1 hb hc _ rfl
      comp comp' (g _ gap) (g _ gap') ch ch' e e' ent ent'
  · have o : I.ordered (A, X) := h.1
    have hA : Held I.modulus I.driver A := held A false h.1 rfl poles.1
    have hX : Held I.modulus I.force X := held X true h.1 rfl poles.2
    have low : range (IGBlueprint.Lib.N77_4.extPath (IGBlueprint.Lib.N77_4.uc A)) ⊆
        closure (IGBlueprint.Lib.N29_1.downSet
          (IGBlueprint.Lib.N77_4.extPath (IGBlueprint.Lib.N77_4.uc X))) := by
      have q := (o.2.2 0).1.2.2.1
      change range ((I.extendedLine A).translate 0).pos ⊆
        closure (IGBlueprint.Lib.N29_1.downSet ((I.extendedLine X).translate 0).pos) at q
      rw [pos, pos, lifted_zero, lifted_zero] at q
      exact q
    have high : range (IGBlueprint.Lib.N77_4.extPath (lifted A 1)) ⊆
        closure (IGBlueprint.Lib.N29_1.upSet
          (IGBlueprint.Lib.N77_4.extPath (IGBlueprint.Lib.N77_4.uc X))) := by
      have q := (o.2.2 0).2.1.2.2.2
      change range ((I.extendedLine A).translate (0 + 1)).pos ⊆
        closure (IGBlueprint.Lib.N29_1.upSet ((I.extendedLine X).translate 0).pos) at q
      rw [pos, pos, show (0 + 1 : ℤ) = 1 by ring, lifted_zero X] at q
      exact q
    obtain ⟨b, c, h0, Pb, Pc, P0, P1, hb, hc, tB, tC⟩ :=
      legs_second hm sep hA hX o.2.1 low high
    have eB : (I.pieces A true).1.trace = pt '' (b '' Icc 0 1) := tB
    have eC : (I.pieces A true).2.trace = pt '' (c '' Icc 0 1) := tC
    rw [eB, eC] at comp comp' ent ent'
    have g : ∀ C : Set Sph, C ⊆ pt '' I.gap A true →
        C ⊆ pt '' (IGBlueprint.Lib.N29_1.upSet
            (IGBlueprint.Lib.N77_4.extPath (IGBlueprint.Lib.N77_4.uc A)) ∩
          IGBlueprint.Lib.N29_1.downSet (IGBlueprint.Lib.N77_4.extPath (lifted A 1))) := by
      intro C hC
      have eg : I.gap A true =
          IGBlueprint.Lib.N29_1.upSet (I.extendedLine A).pos ∩
            IGBlueprint.Lib.N29_1.downSet ((I.extendedLine A).translate 1).pos := rfl
      have z : (I.extendedLine A).pos =
          IGBlueprint.Lib.N77_4.extPath (IGBlueprint.Lib.N77_4.uc A) :=
        IGBlueprint.Lib.N77_4.pos_eq ⟨I.modulus, I.driver, I.force⟩ A
      rwa [eg, pos, z] at hC
    exact chambers_agree hm (by linarith [Real.pi_pos]) (hX.cross hm) Pb Pc P0 P1
      hb hc _ rfl comp comp' (g _ gap) (g _ gap') ch ch' e e' ent ent'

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

open IGBlueprint.Lib IGBlueprint.QAbs IGBlueprint.QWrap in
/-- OPEN. All admissible last chambers and terminal words give one law up to `oneEdge` (independence of the target). -/
theorem word_law (I : AnnularCut) (p : PairParameters) (hp : p.good) (hI : I.marked) (hs : I.separated)
    (hm : I.outer.matched p) (A X : Curve) (s : Bool) (h : I.crossing (if s then (A, X) else (X, A)))
    (D D' : Chamber) (hD : D ∈ I.disks A s) (hD' : D' ∈ I.disks A s)
    (e : (closure D.U ∩ I.oneEdge).Nonempty) (e' : (closure D'.U ∩ I.oneEdge).Nonempty) (w w' : Word)
    (hw : terminalWord p s I A D w) (hw' : terminalWord p s I A D' w')
    (hU : D.U = D'.U) (hen : D.enter = D'.enter) (f : ChamberFacts I A s D) (f' : ChamberFacts I A s D') :
    (inChart D.chart (chordal p.q w)).map (fun B => B.through I.oneEdge)
      = (inChart D'.chart (chordal p.q w')).map (fun B => B.through I.oneEdge) := by
  obtain ⟨F0, F1, F2, F3⟩ := f
  obtain ⟨F0', -, F2', -⟩ := f'
  have hsub : D.U ⊆ I.strip := by
    obtain ⟨⟨z, -, hz⟩, -⟩ := hD
    rw [hz]
    exact (connectedComponentIn_subset _ _).trans Set.sdiff_subset
  have hmk : D.marked := hD.2.1
  have hmk' : D'.marked := hD'.2.1
  have hc : StripChart D.chart D.U D.enter D.leave := Classical.epsilon_spec hmk
  have hc' : StripChart D'.chart D.U D.enter D'.leave := by
    rw [hU, hen]; exact Classical.epsilon_spec hmk'
  set V : Set ℂ := pt ⁻¹' D.U with hV
  have hUV : D.U = pt '' V :=
    (image_preimage_eq_of_subset (hsub.trans (image_subset_range _ _))).symm
  obtain ⟨α, β, hα, hG, hGp⟩ := chart_mobius (V := V) (hUV ▸ hc) (hUV ▸ hc') (hUV ▸ F3)
  obtain ⟨⟨⟨⟨-, -, hfb, -, -⟩, hfc⟩, -, hfp⟩, hinj⟩ := hc
  obtain ⟨⟨⟨⟨-, -, hgb, -, -⟩, hgc⟩, -, hgp⟩, hinj'⟩ := hc'
  have hψp : ∀ u ∈ closure half, D.chart u ≠ pole := fun u hu he =>
    F3 (he ▸ hfb.mapsTo.closure_of_continuousOn hfc hu)
  have hψp' : ∀ u ∈ closure half, D'.chart u ≠ pole := fun u hu he =>
    F3 (he ▸ hgb.mapsTo.closure_of_continuousOn hgc hu)
  have hpole : D.chart pole ∈ I.oneEdge := hfp ▸ F0
  have hpole' : D'.chart pole ∈ I.oneEdge := hgp ▸ F0'
  have hreal : ∀ x : ℝ, β * x + 1 ≠ 0 →
      D'.chart (realPt x) = D.chart (realPt (α * x / (β * x + 1))) := by
    intro x hx
    have h1 := hG (x : ℂ) (by simp) (by exact_mod_cast hx)
    show D'.chart (pt (x : ℂ)) = D.chart (pt ((α * x / (β * x + 1) : ℝ) : ℂ))
    rw [h1]
    congr 2
    push_cast; rfl
  have hstrict : ∀ x : ℝ, β * x + 1 < 0 → D'.chart (realPt x) ∈ I.oneEdge := by
    intro x hx
    have hβ : β ≠ 0 := by
      intro h0; rw [h0] at hx; linarith
    have hx1 : β * x + 1 ≠ 0 := hx.ne
    rw [hreal x hx1]
    have e1 : α * x / (β * x + 1) = (β * x / (β * x + 1)) * (α / β) := by field_simp
    rw [e1]
    refine F1 _ _ (by rw [← hGp hβ]; exact hpole') ?_
    rw [le_div_iff_of_neg hx]; linarith
  have hbeyond : ∀ x : ℝ, β * x + 1 ≤ 0 → D'.chart (realPt x) ∈ I.oneEdge := by
    intro x hx
    rcases hx.lt_or_eq with h1 | h1
    · exact hstrict x h1
    have hβ : β ≠ 0 := by
      intro h0; rw [h0] at h1; linarith
    have hcl : IsClosed {y : ℝ | D'.chart (realPt y) ∈ I.oneEdge ∪ {pole}} :=
      (closed_one I).preimage (hgc.comp_continuous
        (continuous_pt.comp Complex.continuous_ofReal) fun y => realPt_mem y)
    have hx0 : x = -1 / β := by field_simp; linarith
    have hmem : x ∈ closure {y : ℝ | β * y + 1 < 0} := by
      rcases lt_or_gt_of_ne hβ with hn | hn
      · have e1 : {y : ℝ | β * y + 1 < 0} = Ioi (-1 / β) := by
          ext y
          rw [mem_setOf_eq, mem_Ioi, div_lt_iff_of_neg hn]
          constructor <;> intro <;> linarith
        rw [e1, closure_Ioi]; exact hx0.ge
      · have e1 : {y : ℝ | β * y + 1 < 0} = Iio (-1 / β) := by
          ext y
          rw [mem_setOf_eq, mem_Iio, lt_div_iff₀ hn]
          constructor <;> intro <;> linarith
        rw [e1, closure_Iio]; exact hx0.le
    have h2 := closure_minimal (t := {y : ℝ | D'.chart (realPt y) ∈ I.oneEdge ∪ {pole}})
      (fun y hy => Or.inl (hstrict y hy)) hcl hmem
    exact h2.resolve_right (hψp' _ (realPt_mem x))
  have hbad : ∀ (σ : Side) (r : ℝ), 0 ≤ r → w.cum σ r ≤ -2 →
      D.chart (realPt (σ.sign * r)) ∈ I.oneEdge := by
    intro σ r hr h1
    by_contra hn
    rw [hw.2.1 σ r hr hn] at h1
    exact absurd h1 (not_le.2 (base_gt p hp s I A D σ hr))
  set Y : Set ℝ := {y : ℝ | y - fullTurn * (⌊y / fullTurn⌋ : ℤ) ∈ I.rightBank.changes} with hY
  have hYc : Y.Countable := by
    refine (countable_iUnion fun n : ℤ =>
      ((I.rightBank.changes.finite_toSet).countable.image fun c => c + fullTurn * n)).mono ?_
    intro y hy
    exact mem_iUnion.2 ⟨⌊y / fullTurn⌋, _, hy, by ring⟩
  set Z : Set ℝ := {x : ℝ | D'.chart (realPt x)
    ∈ (fun y : ℝ => pt ((I.modulus : ℂ) + y * Complex.I)) '' Y} with hZ
  have hZc : Z.Countable := by
    refine Set.MapsTo.countable_of_injOn (f := fun x => D'.chart (realPt x))
      (t := (fun y : ℝ => pt ((I.modulus : ℂ) + y * Complex.I)) '' Y) (fun x hx => hx) ?_
      (hYc.image _)
    intro a _ b _ hab
    have h1 := hinj' (realPt_mem a) (realPt_mem b) hab
    exact Complex.ofReal_injective (pt_inj h1)
  set B : Set ℝ := {0} ∪ {x | β * x + 1 = 0} ∪ w'.marks
    ∪ {x | β * x + 1 ≠ 0 ∧ α * x / (β * x + 1) ∈ w.marks} ∪ Z with hB
  have hBc : B.Countable := by
    refine ((((countable_singleton _).union ?_).union
      (N7_1H.finite_marks w').countable).union ?_).union hZc
    · refine Set.Subsingleton.countable fun a ha b hb => ?_
      have hβ : β ≠ 0 := by
        intro h0; rw [mem_setOf_eq, h0] at ha; linarith
      exact mul_left_cancel₀ hβ (by rw [mem_setOf_eq] at ha hb; linarith)
    · refine Set.MapsTo.countable_of_injOn (f := fun x => α * x / (β * x + 1)) (t := w.marks)
        (fun x hx => hx.2) ?_ (N7_1H.finite_marks w).countable
      intro a ha b hb hab
      have h1 := (div_eq_div_iff ha.1 hb.1).1 hab
      exact mul_left_cancel₀ hα.ne' (by linear_combination h1)
  have hbr : ∀ (z : Word) (y : ℝ), y ≠ 0 → y ∉ z.marks → y ∉ z.breaks := by
    intro z y h0 h1 h2
    rw [Word.breaks, Finset.mem_insert, List.mem_toFinset, List.mem_map] at h2
    rcases h2 with h2 | ⟨q, hq, rfl⟩
    · exact h0 h2
    rcases List.mem_append.1 hq with hq | hq
    · exact h1 ((N7_1H.mem_marks z _).2 (Or.inr (Or.inl ⟨q, hq, rfl⟩)))
    · exact h1 ((N7_1H.mem_marks z _).2 (Or.inr (Or.inr ⟨q, hq, rfl⟩)))
  have hH : D.chart (pt 0) ∉ I.oneEdge → ∀ x ∉ B, β * x + 1 ≠ 0 ∧ w'.heights p.q x
      = w.heights p.q (α * x / (β * x + 1))
        + chi p.q * (QAbs.τ (α * x / (β * x + 1)) - QAbs.τ x) := by
    intro _ x hx
    rw [hB] at hx
    simp only [mem_union, mem_singleton_iff, mem_setOf_eq, not_or, not_and] at hx
    obtain ⟨⟨⟨⟨hx0, hx1⟩, hxw'⟩, hxw⟩, hxZ⟩ := hx
    have hxw := hxw hx1
    set y := α * x / (β * x + 1) with hy
    have hy0 : y ≠ 0 := div_ne_zero (mul_ne_zero hα.ne' hx0) hx1
    refine ⟨hx1, ?_⟩
    have hchart : D'.chart (realPt x) = D.chart (realPt y) := hreal x hx1
    by_cases hE : D'.chart (realPt x) ∈ I.oneEdge
    · obtain ⟨z, hz, he⟩ := hE
      have hz' : z = (I.modulus : ℂ) + z.im * Complex.I :=
        Complex.ext (by simpa using hz) (by simp)
      have h1 : D'.chart (realPt x) = pt ((I.modulus : ℂ) + z.im * Complex.I) := by
        rw [← he, ← hz']
      have hzY : z.im - fullTurn * (⌊z.im / fullTurn⌋ : ℤ) ∉ I.rightBank.changes :=
        fun hc => hxZ ⟨z.im, hc, h1.symm⟩
      rw [hw'.2.2 x (hbr w' x hx0 hxw') z.im h1 hzY,
        hw.2.2 y (hbr w y hy0 hxw) z.im (hchart ▸ h1) hzY]
      unfold QAbs.τ
      ring
    · have hpos : 0 < β * x + 1 := not_le.1 fun hc => hE (hbeyond x hc)
      have hs1 : 0 < y ↔ 0 < x := by
        rw [hy, div_pos_iff_of_pos_right hpos, mul_pos_iff_of_pos_left hα]
      have hs2 : y < 0 ↔ x < 0 := by
        rw [hy, div_lt_iff₀ hpos, zero_mul]
        exact ⟨fun h => by nlinarith, fun h => mul_neg_of_pos_of_neg hα h⟩
      have hτ : QAbs.τ y = QAbs.τ x := by
        unfold QAbs.τ
        simp only [hs1]
      rw [hτ, sub_self, mul_zero, add_zero]
      have hcum : ∀ σ : Side, 0 ≤ σ.sign * x → w'.cum σ |x| = w.cum σ |y| := by
        intro σ hσ
        have hyc : y = α / (β * x + 1) * x := by rw [hy]; ring
        have hσy : 0 ≤ σ.sign * y := by
          rw [hyc, mul_left_comm]
          exact mul_nonneg (div_pos hα hpos).le hσ
        have habs : ∀ z : ℝ, 0 ≤ σ.sign * z → σ.sign * |z| = z := by
          intro z hz
          cases σ <;> simp only [Side.sign] at hz ⊢
          · rw [abs_of_nonpos (by linarith)]; ring
          · rw [abs_of_nonneg (by linarith)]; ring
        rw [hw'.2.1 σ |x| (abs_nonneg _) (by rw [habs x hσ]; exact hE),
          hw.2.1 σ |y| (abs_nonneg _) (by rw [habs y hσy, ← hchart]; exact hE)]
        cases s
        · unfold AnnularCut.word
          dsimp only
          rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true, ← hen]
          by_cases he : D.enter = I.start false
          · rw [if_pos he, if_pos he]
            obtain ⟨u, hu0, hu⟩ := F2 rfl he σ
            obtain ⟨v, hv0, hv⟩ := F2' rfl (hen ▸ he) σ
            have i1 : InverseOn D.chart (closure half) (pt ((I.nearestBase A σ : ℂ) * Complex.I))
                = realPt u := inv_eq hinj (realPt_mem u) hu
            have i2 : InverseOn D'.chart (closure half) (pt ((I.nearestBase A σ : ℂ) * Complex.I))
                = realPt v := inv_eq hinj' (realPt_mem v) hv
            have hnE : D'.chart (realPt v) ∉ I.oneEdge := by
              rw [hv]
              rintro ⟨z, hz, he'⟩
              rw [pt_inj he'] at hz
              have hm0 : (0 : ℝ) < I.modulus := hI.2.2.2.1
              simp at hz
              exact hm0.ne hz
            have hvpos : 0 < β * v + 1 := not_le.1 fun hc => hnE (hbeyond v hc)
            have huv : u = α * v / (β * v + 1) := by
              have h1 := hinj (realPt_mem u) (realPt_mem _)
                (hu.trans (hv.symm.trans (hreal v hvpos.ne')))
              exact Complex.ofReal_injective (pt_inj h1)
            have hle : |u| ≤ |y| ↔ |v| ≤ |x| := by
              rw [huv, hy]; exact abs_mob_le hα hσ hv0 hpos hvpos
            have hval : ∀ a : ℝ, (value (realPt a)).re = a := fun a => rfl
            rw [cum_start, cum_start]
            cases σ
            · rw [if_pos rfl, if_pos rfl, i1, i2, hval, hval]
              simp only [hle]
            · have hne : ¬ Side.right = Side.left := by decide
              rw [if_neg hne, if_neg hne, i1, i2, hval, hval]
              simp only [hle]
          · rw [if_neg he, if_neg he, PairParameters.word, cum_adjacent _ _ _ (abs_nonneg _),
              cum_adjacent _ _ _ (abs_nonneg _)]
        · unfold AnnularCut.word
          dsimp only
          rw [if_pos rfl, if_pos rfl, PairParameters.word, cum_adjacent _ _ _ (abs_nonneg _),
            cum_adjacent _ _ _ (abs_nonneg _)]
      rw [N14_1.heights_of_unmarked_cum hw'.1.1 p.q hxw',
        N14_1.heights_of_unmarked_cum hw.1.1 p.q hxw]
      simp only [hs2]
      split_ifs with hn
      · rw [hcum .left (by simp only [Side.sign]; linarith)]
      · rw [hcum .right (by simp only [Side.sign]; linarith [not_lt.1 hn])]
  exact word_abs (k := p.q) ⟨hp.1.1, hp.1.2⟩ hw.1 hw'.1 hfc hinj hψp (closed_one I) F1 hpole hgc
    hinj' hψp' hpole' hα hG hGp hbad hBc hH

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
  sorry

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
      (∀ᵐ A ∂P.map G, q A) → (∀ᵐ A ∂Q.map G, q A) → ∀ᵐ A ∂ R.map G, q A := by
    intro G hG q a b
    rw [mapmean G hG]
    exact ae_add_measure_iff.2 ⟨Measure.ae_smul_measure a _, Measure.ae_smul_measure b _⟩
  have sRK := both _ measurable_fst (fun A => I.crossingKernel p A true (K A)) sPK sQK
  have sRL := both _ measurable_snd (fun A => I.crossingKernel p A false (L A)) sPL sQL
  have hRc : ∀ᵐ x ∂ R, I.crossing x :=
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


namespace IGBlueprint.Root782
open IGBlueprint IGBlueprint.AnnularCut MeasureTheory Set Filter Topology Metric
open scoped Real

/-- The receiver sum of a matched constant on one side. -/
noncomputable def recSum (p : PairParameters) (c : ℝ) : Side → ℝ
  | .left => -(c + 3 * π * chi p.q / 2) / lam p.q - 1
  | .right => (c - π * chi p.q / 2) / lam p.q - 1

/-- The first conjunct of `chamber_data`, with the sums of its words. -/
theorem chamber_first_words (I : AnnularCut) (p : PairParameters) (hp : p.good) (hI : I.marked) (hs : I.separated)
    (hm : I.outer.matched p) : ∃ (c : Bool → ℝ) (W : Bool → Ribbon → Word),
      (∀ s, (c s = π*chi p.q/2-lam p.q ∨ c s = lam p.q-3*π*chi p.q/2) ∧
        ∀ a ∈ I.outer.receivers s,
          let x := a+fullTurn*I.outer.offsets s
          let u := x-fullTurn*(⌊x/fullTurn⌋ : ℤ)
          u ∈ Ioo 0 fullTurn → u ∉ I.outer.boundary.changes →
            I.outer.height p x + (if s then p.d else 0) = c s) ∧
      ∀ B C, matchPair I B C → ∀ s : Bool, let Z := if s then C else B
        Trim I s Z →
          (∀ (e : Side) (r : ℝ), 0 ≤ r →
            (Z.chart (realPt (e.sign*r)) ∈ IGBlueprint.Lib.N78_2Host.line 0 →
              (W s Z).cum e r = if s then (match e with | .left => p.left | .right => p.right) else 0) ∧
            (Z.chart (realPt (e.sign*r)) ∈ I.receive s → (W s Z).cum e r = recSum p (c s) e)) ∧
          IsFiniteMeasure (refLaw I p.q s Z (W s Z)) ∧ ∃ G f v, Side773 I p.q s Z (W s Z) G f v := by
  classical
  have hM : 0 < I.modulus := hI.2.2.2.1
  have hcont := AnnularCut.edgeAngle_continuous I hI
  have hmono := AnnularCut.edgeAngle_mono I hI
  have hunb : (∀ B : ℝ, ∃ y, B < I.edgeAngle y) ∧ ∀ B : ℝ, ∃ y, I.edgeAngle y < B := by
    refine IGBlueprint.Lib.N78_2Chamber1.edge_unbounded hM I.diskLog ?_ I.edgeAngle hmono ?_
    · intro w
      have h : Complex.exp (w + (2 * π : ℝ) * Complex.I - I.modulus) = Complex.exp (w - I.modulus) := by
        rw [show w + ((2 * π : ℝ) : ℂ) * Complex.I - I.modulus = w - I.modulus + 2 * π * Complex.I by
            push_cast; ring, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      unfold AnnularCut.diskLog AnnularCut.logPoint
      rw [h]
    · have hz : pt 0 ∈ I.fill := by
        obtain ⟨e, he, hstub, _⟩ := hI.2.2.2.2.2.2.2.1
        show pt 0 ∈ (connectedComponentIn I.stub.traceᶜ pole)ᶜ
        rw [hstub]
        exact IGBlueprint.Lib.N79_2.pt_zero_mem_fill he _
      have h0 : I.outer.diskChart (pt 0) ∉ I.region := by
        rw [hI.1.2.2.1]
        exact fun h => h.2 hz
      have hpole : pole ∉ I.outer.region :=
        IGBlueprint.Lib.N79_2.pole_not_mem_region hI.1.1 _
      have hfits := hI.2.2.2.2.2.2.2.2
      have key := IGBlueprint.Lib.N79_2.stripDisk_edge (m := I.modulus) hM (F := I.map)
        (D := I.outer.diskChart) (U := I.region) (W := I.outer.region) hI.2.2.2.2.1 hI.1.2.2.2.1
        diff_subset h0 hpole hfits.1 hfits.2.2 _ rfl
      exact (key.2 I.edgeAngle rfl).2.2.2.2
  choose c hc hmatch using fun s : Bool => hm.2 s
  set β : Bool → Side → ℝ := fun s e => if s then (match e with | .left => p.left | .right => p.right) else 0
    with hβdef
  have hβ : ∀ s e, -2 < β s e := by
    intro s e
    have hlam : 0 < lam p.q := by
      have h : lam p.q = π / Real.sqrt p.q := by
        unfold lam InteractingSLE.sleLambda
        rfl
      rw [h]
      exact div_pos Real.pi_pos (Real.sqrt_pos.2 hp.1.1)
    cases s
    · simp [hβdef]
    · cases e
      · have h : 0 < (p.r - p.d) / lam p.q := div_pos (sub_pos.2 hp.2.2) hlam
        show -2 < (p.r - p.d) / lam p.q - 2
        linarith
      · have h : 0 < p.d / lam p.q := div_pos hp.2.1 hlam
        show -2 < p.d / lam p.q - 2
        linarith
  set ρ : Bool → Side → ℝ := fun s => recSum p (c s) with hρdef
  have hρ : ∀ s e, crit p.q < ρ s e := by
    intro s e
    have h := IGBlueprint.Lib.N78_2Chamber1.matched_sums hp.1 (hc s)
    cases e
    · exact h.2
    · exact h.1
  set P : Bool → Ribbon → Word → Prop := fun s Z w => w.ready ∧ ∀ e r, 0 ≤ r →
      (Z.chart (realPt (e.sign*r)) ∈ IGBlueprint.Lib.N78_2Host.line 0 → w.cum e r = β s e) ∧
      (Z.chart (realPt (e.sign*r)) ∈ I.receive s → w.cum e r = ρ s e) with hP
  refine ⟨c, fun s Z => Classical.epsilon (P s Z), fun s => ⟨hc s, hmatch s⟩, ?_⟩
  intro B C hBC s Z htrim
  obtain ⟨hBv, hCv, hBr, hCr, hstrip, _, _, hcross⟩ := hBC
  have hZv : Z.valid := by cases s <;> assumption
  have hZr : ribbonFull Z (I.base ∪ I.oneEdge) := by cases s <;> assumption
  have hZs : Z.outer ⊆ I.strip := by
    cases s
    · exact fun z hz => hstrip (Or.inl hz)
    · exact fun z hz => hstrip (Or.inr hz)
  have hmodel : Z.model = if s then C.model else B.model := by cases s <;> rfl
  have hentry' : Z.model.start = Z.entry := hZv.2.2.2.2.2.1
  have hord := hcross.1.1 s
  have hfinish : Z.model.finish ∈ I.receive s := by
    cases s
    · exact hcross.2.1
    · exact hcross.2.2
  have hlanding : trueLanding I.oneEdge (I.receive s) Z.model := by
    refine ⟨hfinish, fun z hz => hz.1, ?_⟩
    rw [hmodel]
    cases s
    · exact hord.2.2.2.2.1
    · exact hord.2.2.2.2.1
  have hentry : Z.entry ∈ IGBlueprint.Lib.N78_2Host.line 0 := by
    have h : Z.model.start = I.start s := by
      rw [hmodel]
      cases s
      · exact hord.2.1
      · exact hord.2.1
    rw [← hentry', h]
    refine ⟨_, ?_, rfl⟩
    show (((if s then I.force else I.driver : ℝ) : ℂ) * Complex.I).re = 0
    simp
  have hrec : I.receive s = IGBlueprint.Lib.N78_2Chamber1.angleSet I.modulus I.edgeAngle
      (fullTurn * I.outer.offsets s) (I.outer.receiverEnds s).1 (I.outer.receiverEnds s).2 := by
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
  have hland := hlanding
  have htr := htrim
  unfold Trim at htr
  rw [hrec] at hland htr
  have hex : ∃ w, P s Z w := by
    have h := IGBlueprint.Lib.N78_2Chamber1.exists_chamberWord hM hmono hunb.1 hunb.2
      (fullTurn * I.outer.offsets s) (I.outer.receiverEnds s).1 (I.outer.receiverEnds s).2 Z hZv hentry
      hland (β s) (ρ s) (hβ s)
    rw [← hrec] at h
    exact h
  have hw := Classical.epsilon_spec hex
  have hw2 := hw.2
  rw [hrec] at hw2
  obtain ⟨ε, hε, _, hsec⟩ := hZr.2.1.2.2
  have h := IGBlueprint.Lib.N78_2Chamber1.chamber_first hM hcont hmono hunb.1 hunb.2
    (fullTurn * I.outer.offsets s) (I.outer.receiverEnds s).1 (I.outer.receiverEnds s).2 hp.1 Z hZv hZs
    hentry htr ⟨ε, hε, hsec⟩ hZr.2.2 hland (β s) (ρ s) (hβ s) (hρ s)
    (Classical.epsilon (P s Z)) hw.1 (fun e r hr => hw2 e r hr)
  rw [← hrec] at h
  obtain ⟨hfin, G, f, v, h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨fun e r hr => ?_, hfin, G, f, v, hZv, hZr.1, h1, hw.1, h2, h3, h4, h5, h6, h7⟩
  have h := hw.2 e r hr
  exact h

end IGBlueprint.Root782

#print axioms IGBlueprint.Root782.chamber_first_words


namespace IGBlueprint.Root782
open IGBlueprint IGBlueprint.AnnularCut MeasureTheory Set Filter Topology Metric
open IGBlueprint.Lib
open IGBlueprint.Lib.N78_LastChamber
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin (Below)
open IGBlueprint.Lib.N77_4 (Cross extPath uc)
open scoped Real

theorem between_sub (c : Curve) (x y : Sph) : (c.between x y).trace ⊆ c.trace := by
  have ha : c.firstTime {x} ∈ Icc (0:ℝ) 1 :=
    ⟨IGBlueprint.Lib.N2_9.firstTime_nonneg _ _, IGBlueprint.Lib.N2_9.firstTime_le_one _ _⟩
  have hb : c.firstTime {y} ∈ Icc (0:ℝ) 1 :=
    ⟨IGBlueprint.Lib.N2_9.firstTime_nonneg _ _, IGBlueprint.Lib.N2_9.firstTime_le_one _ _⟩
  unfold Curve.between Curve.part
  set a := c.firstTime {x}
  set b := c.firstTime {y}
  have m : MapsTo (fun s : ℝ => a + (b - a) * s) unitInterval unitInterval := fun s hs =>
    (convex_Icc (0:ℝ) 1).add_smul_sub_mem ha hb hs |> fun h => by
      simpa [smul_eq_mul, mul_comm] using h
  have cont : ContinuousOn (fun s => c.run (a + (b - a) * s)) unitInterval :=
    (IGBlueprint.Lib.N1_2.continuousOn_run c).comp (by fun_prop) m
  rw [IGBlueprint.Lib.N30_2Trace.trace_ofFun cont]
  rintro _ ⟨s, hs, rfl⟩
  exact ⟨_, m hs, rfl⟩

theorem side_up {f : ℝ → ℂ} (hf : ProperLine f) {W : Set ℂ} (hW : IsPreconnected W)
    (hd : Disjoint W (range f)) {z : ℂ} (hz : z ∈ W) (hu : z ∈ upSet f) : W ⊆ upSet f := by
  obtain ⟨hU, hD, dis, hcov, -⟩ := hf.sides
  refine hW.subset_left_of_subset_union hU hD dis ?_ ⟨z, hz, hu⟩
  rw [hcov]
  exact subset_compl_iff_disjoint_right.2 hd

theorem side_down {f : ℝ → ℂ} (hf : ProperLine f) {W : Set ℂ} (hW : IsPreconnected W)
    (hd : Disjoint W (range f)) {z : ℂ} (hz : z ∈ W) (hu : z ∈ downSet f) : W ⊆ downSet f := by
  obtain ⟨hU, hD, dis, hcov, -⟩ := hf.sides
  refine hW.subset_left_of_subset_union hD hU dis.symm ?_ ⟨z, hz, hu⟩
  rw [union_comm, hcov]
  exact subset_compl_iff_disjoint_right.2 hd

/-- One pocket: the chamber between the two pieces, from the entrance to the far edge. -/
theorem pocket_common {m F h0 H0 H1 : ℝ} (hm : 0 < m) {x b c a0 a1 : ℝ → ℂ} (hx : Cross m F x)
    (hb : IGBlueprint.Lib.N78_LastChamber.Path m F h0 b)
    (hc : IGBlueprint.Lib.N78_LastChamber.Path m F (h0 + 2 * π) c)
    (ha0 : IGBlueprint.Lib.N78_LastChamber.Path m H0 h0 a0)
    (ha1 : IGBlueprint.Lib.N78_LastChamber.Path m H1 (h0 + 2 * π) a1)
    (hbx : range (extPath b) ⊆ closure (downSet (extPath x)))
    (hxc : range (extPath c) ⊆ closure (upSet (extPath x)))
    (S : Set Sph)
    (hS : S = pt '' {z : ℂ | z.re ∈ Ioo 0 m} \ (pt '' (b '' Icc 0 1) ∪ pt '' (c '' Icc 0 1)))
    {D : Set Sph} {e l : Sph} {f : SphereMap} (comp : ∃ z ∈ S, D = connectedComponentIn S z)
    (gap : D ⊆ pt '' (upSet (extPath a0) ∩ downSet (extPath a1))) (ch : StripChart f D e l)
    (meets : (closure D ∩ pt '' {z : ℂ | z.re = m}).Nonempty)
    (ent : e ∈ pt '' (b '' Icc 0 1) ∩ pt '' (c '' Icc 0 1)) :
    IGBlueprint.Lib.N78_LastChamber.Pocket m h0 (h0 + 2 * π) (extPath b) (extPath c) D ∧ e ∈ closure D ∧
      (pt ((F : ℂ) * Complex.I) ∈ closure D → e = pt ((F : ℂ) * Complex.I)) ∧
      (∀ y ∈ Ioo h0 (h0 + 2 * π), pt ((m : ℂ) + y * Complex.I) ∈ closure D ∧
        ∃ r > 0, ∀ z ∈ ball ((m : ℂ) + y * Complex.I) r, z.re < m → pt z ∈ D) ∧
      D ⊆ pt '' (upSet (extPath b) ∩ downSet (extPath c)) := by
  have h01 : h0 < h0 + 2 * π := by linarith [Real.pi_pos]
  have B := hb.bank hm
  have C := hc.bank hm
  have X := hx.properLine hm
  have L0 := ha0.bank hm
  have L1 := ha1.bank hm
  have le : Below (extPath b) (extPath c) := by
    refine ⟨?_, ?_⟩
    · exact (N29_11Fin.down_sub_of_down B.line X hbx).trans
        (N29_11Fin.down_sub_of_up X C.line hxc)
    · exact (N29_11Fin.up_sub X C.line (N29_11Fin.down_sub_of_up X C.line hxc)).trans
        (N29_11Fin.up_sub_of_down B.line X hbx)
  obtain ⟨p, hpS, hD⟩ := comp
  have sub : D ⊆ S := hD ▸ connectedComponentIn_subset _ _
  obtain ⟨model, hent⟩ := disk_model ch
  have P : IGBlueprint.Lib.N78_LastChamber.Pocket m h0 (h0 + 2 * π) (extPath b) (extPath c) D := by
    refine ⟨?_, ?_, ?_, model, ?_, ?_⟩
    · intro v hv
      exact (hS ▸ sub hv : v ∈ pt '' {z : ℂ | z.re ∈ Ioo 0 m} \ _).1
    · intro W hW hsub ⟨v, ⟨w, hw, ew⟩, hv⟩
      have i : IsPreconnected (pt '' W) := hW.image _ OnePoint.continuous_coe.continuousOn
      have s : pt '' W ⊆ S := by
        rintro _ ⟨z, hz, rfl⟩
        obtain ⟨zs, zn⟩ := hsub hz
        rw [hS]
        refine ⟨⟨z, zs, rfl⟩, ?_⟩
        rintro (⟨y, hy, ey⟩ | ⟨y, hy, ey⟩)
        · exact zn (Or.inl ((range_strip hb zs).2 (OnePoint.coe_injective ey ▸ hy)))
        · exact zn (Or.inr ((range_strip hc zs).2 (OnePoint.coe_injective ey ▸ hy)))
      have : pt '' W ⊆ connectedComponentIn S v := i.subset_connectedComponentIn ⟨w, hw, ew⟩ s
      rw [hD] at hv ⊢
      rwa [← connectedComponentIn_eq hv] at this
    · intro z hz
      have h := sub hz
      rw [hS] at h
      obtain ⟨⟨w, hw, ew⟩, hn⟩ := h
      have zs : z.re ∈ Ioo 0 m := OnePoint.coe_injective ew ▸ hw
      exact ⟨fun r => hn (Or.inl (mem_image_of_mem _ ((range_strip hb zs).1 r))),
        fun r => hn (Or.inr (mem_image_of_mem _ ((range_strip hc zs).1 r)))⟩
    · intro z zm hz
      have emb : IsOpenEmbedding pt := OnePoint.isOpenEmbedding_coe
      have zc : z ∈ closure (upSet (extPath a0) ∩ downSet (extPath a1)) := by
        rw [emb.isEmbedding.closure_eq_preimage_closure_image]
        exact closure_mono gap hz
      obtain ⟨-, hD0, dis0, -⟩ := L0.line.sides
      obtain ⟨hU1, -, dis1, -⟩ := L1.line.sides
      constructor
      · by_contra hn
        have lo : z ∈ downSet (extPath a0) := by
          refine L0.line.mem_downSet_of_ray fun t ht r => ?_
          have re : (z - (t : ℂ) * Complex.I).re = m := by simp [zm]
          have := (L0.far _ re.ge).1 r
          simp at this
          exact hn (by linarith)
        have : Disjoint (downSet (extPath a0)) (closure (upSet (extPath a0))) :=
          (dis0.symm).closure_right hD0
        exact this.le_bot ⟨lo, closure_mono inter_subset_left zc⟩
      · by_contra hn
        have hi : z ∈ upSet (extPath a1) := by
          refine L1.line.mem_upSet_of_ray fun t ht r => ?_
          have re : (z + (t : ℂ) * Complex.I).re = m := by simp [zm]
          have := (L1.far _ re.ge).1 r
          simp at this
          exact hn (by linarith)
        have : Disjoint (upSet (extPath a1)) (closure (downSet (extPath a1))) :=
          dis1.closure_right hU1
        exact this.le_bot ⟨hi, closure_mono inter_subset_right zc⟩
    · obtain ⟨v, hv, z, hz, rfl⟩ := meets
      exact ⟨z, hz, hv⟩
  have far : ∀ y ∈ Ioo h0 (h0 + 2 * π), pt ((m : ℂ) + y * Complex.I) ∈ closure D ∧
      ∃ r > 0, ∀ z ∈ ball ((m : ℂ) + y * Complex.I) r, z.re < m → pt z ∈ D := by
    intro y hy
    have h := all_heights P hm h01 B C y hy
    exact ⟨h, half_disk P hm B C (by simp) (by simpa using hy) h⟩
  have start : extPath b 0 = (F : ℂ) * Complex.I ∧ extPath c 0 = (F : ℂ) * Complex.I := by
    refine ⟨?_, ?_⟩
    · rw [IGBlueprint.Lib.N77_4.extPath_mid b (left_mem_Icc.2 zero_le_one)]
      exact hb.zero
    · rw [IGBlueprint.Lib.N77_4.extPath_mid c (left_mem_Icc.2 zero_le_one)]
      exact hc.zero
  have only : pt ((F : ℂ) * Complex.I) ∈ closure D → e = pt ((F : ℂ) * Complex.I) := by
    intro hF
    obtain ⟨⟨z, ⟨s, hs, rfl⟩, rfl⟩, ⟨w, ⟨t, ht, rfl⟩, ew⟩⟩ := ent
    have est : extPath b s = extPath c t := by
      rw [IGBlueprint.Lib.N77_4.extPath_mid b hs, IGBlueprint.Lib.N77_4.extPath_mid c ht]
      exact (OnePoint.coe_injective ew).symm
    rcases eq_or_lt_of_le hs.1 with h | h
    · rw [← h]
      exact congrArg pt hb.zero
    · refine (P.no_later hm h01 B C le (start.1.trans start.2.symm) est h ?_).elim
      rw [start.1]
      exact hF
  refine ⟨P, hent, only, far, ?_⟩
  have hy : h0 + π ∈ Ioo h0 (h0 + 2 * π) := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  set w0 : ℂ := (m : ℂ) + ((h0 + π : ℝ) : ℂ) * Complex.I with hw0
  have w0re : w0.re = m := by simp [hw0]
  have w0im : w0.im = h0 + π := by simp [hw0]
  have up : w0 ∈ upSet (extPath b) := by
    refine B.line.mem_upSet_of_ray fun t ht r => ?_
    have re : (w0 + (t : ℂ) * Complex.I).re = m := by simp [w0re]
    have := (B.far _ re.ge).1 r
    simp [w0im] at this
    linarith [Real.pi_pos]
  have dn : w0 ∈ downSet (extPath c) := by
    refine C.line.mem_downSet_of_ray fun t ht r => ?_
    have re : (w0 - (t : ℂ) * Complex.I).re = m := by simp [w0re]
    have := (C.far _ re.ge).1 r
    simp [w0im] at this
    linarith [Real.pi_pos]
  set W : Set ℂ := pt ⁻¹' D with hW
  have DW : D = pt '' W := by
    refine (image_preimage_eq_of_subset fun v hv => ?_).symm
    obtain ⟨z, -, rfl⟩ := P.strip hv
    exact mem_range_self z
  have Wc : IsPreconnected W := by
    have h : IsPreconnected (pt '' W) := by
      rw [← DW, hD]
      exact isPreconnected_connectedComponentIn
    exact (OnePoint.isOpenEmbedding_coe.isEmbedding.isInducing.isPreconnected_image).1 h
  obtain ⟨z, ⟨zU, zD⟩, zc⟩ : ∃ z, z ∈ upSet (extPath b) ∩ downSet (extPath c) ∧ pt z ∈ D := by
    have o : IsOpen (upSet (extPath b) ∩ downSet (extPath c)) :=
      B.line.sides.1.inter C.line.sides.2.1
    have c0 : w0 ∈ closure W := by
      have h : pt w0 ∈ closure (pt '' W) := by
        rw [← DW]
        exact (far _ hy).1
      rw [OnePoint.isOpenEmbedding_coe.isEmbedding.closure_eq_preimage_closure_image]
      exact h
    obtain ⟨z, hz, hzW⟩ := mem_closure_iff.1 c0 _ o ⟨up, dn⟩
    exact ⟨z, hz, hzW⟩
  have db : Disjoint W (range (extPath b)) :=
    disjoint_left.2 fun v hv => (P.free v hv).1
  have dc : Disjoint W (range (extPath c)) :=
    disjoint_left.2 fun v hv => (P.free v hv).2
  have h1 := side_up B.line Wc db (z := z) zc zU
  have h2 := side_down C.line Wc dc (z := z) zc zD
  rw [DW]
  exact image_mono fun v hv => ⟨h1 hv, h2 hv⟩

/-- A path from the edge at height `F` has left of the edge only the ray at height `F`. -/
theorem left_ray {m F h : ℝ} (hm : 0 < m) {c : ℝ → ℂ} (hc : IGBlueprint.Lib.N78_LastChamber.Path m F h c)
    {z : ℂ} (hz : z ∈ range (extPath c)) (hr : z.re < 0) : z.im = F := by
  rw [IGBlueprint.Lib.N77_4.mem_range_extPath] at hz
  rcases hz with ⟨s, hs, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨s, hs, rfl⟩
  · rw [hc.zero]
    simp
  · exact absurd (hc.re t ht).1 (not_le.2 hr)
  · have h1 := hc.one
    simp [h1] at hr hs
    linarith

theorem edge_above {m F h : ℝ} (hm : 0 < m) {c : ℝ → ℂ} (hc : IGBlueprint.Lib.N78_LastChamber.Path m F h c)
    {y : ℝ} (hy : F < y) (hn : (y : ℂ) * Complex.I ∉ range (extPath c)) :
    (y : ℂ) * Complex.I ∈ upSet (extPath c) := by
  have L := (hc.bank hm).line
  set W : Set ℂ := (fun s : ℝ => (s : ℂ) + (y : ℂ) * Complex.I) '' Icc (-1) 0 with hW
  have Wc : IsPreconnected W := isPreconnected_Icc.image _ (by fun_prop)
  have dis : Disjoint W (range (extPath c)) := by
    rw [disjoint_left]
    rintro _ ⟨s, hs, rfl⟩ r
    rcases eq_or_lt_of_le hs.2 with h0 | h0
    · apply hn
      simpa [h0] using r
    · have := left_ray hm hc r (by simpa using h0)
      simp at this
      exact hy.ne' this
  have z1 : ((-1 : ℝ) : ℂ) + (y : ℂ) * Complex.I ∈ upSet (extPath c) := by
    refine L.mem_upSet_of_ray fun t ht r => ?_
    have := left_ray hm hc r (by simp)
    simp at this
    linarith
  have h := side_up L Wc dis (z := ((-1 : ℝ) : ℂ) + (y : ℂ) * Complex.I)
    ⟨-1, ⟨le_rfl, by norm_num⟩, rfl⟩ z1
  exact h ⟨0, ⟨by norm_num, le_rfl⟩, by simp⟩

theorem edge_below {m F h : ℝ} (hm : 0 < m) {c : ℝ → ℂ} (hc : IGBlueprint.Lib.N78_LastChamber.Path m F h c)
    {y : ℝ} (hy : y < F) (hn : (y : ℂ) * Complex.I ∉ range (extPath c)) :
    (y : ℂ) * Complex.I ∈ downSet (extPath c) := by
  have L := (hc.bank hm).line
  set W : Set ℂ := (fun s : ℝ => (s : ℂ) + (y : ℂ) * Complex.I) '' Icc (-1) 0 with hW
  have Wc : IsPreconnected W := isPreconnected_Icc.image _ (by fun_prop)
  have dis : Disjoint W (range (extPath c)) := by
    rw [disjoint_left]
    rintro _ ⟨s, hs, rfl⟩ r
    rcases eq_or_lt_of_le hs.2 with h0 | h0
    · apply hn
      simpa [h0] using r
    · have := left_ray hm hc r (by simpa using h0)
      simp at this
      exact hy.ne this
  have z1 : ((-1 : ℝ) : ℂ) + (y : ℂ) * Complex.I ∈ downSet (extPath c) := by
    refine L.mem_downSet_of_ray fun t ht r => ?_
    have := left_ray hm hc r (by simp)
    simp at this
    linarith
  have h := side_down L Wc dis (z := ((-1 : ℝ) : ℂ) + (y : ℂ) * Complex.I)
    ⟨-1, ⟨le_rfl, by norm_num⟩, rfl⟩ z1
  exact h ⟨0, ⟨by norm_num, le_rfl⟩, by simp⟩

theorem pocket_open {m F h0 h1 : ℝ} {b c : ℝ → ℂ} (hb : IGBlueprint.Lib.N78_LastChamber.Path m F h0 b)
    (hc : IGBlueprint.Lib.N78_LastChamber.Path m F h1 c) {D : Set Sph}
    (P : IGBlueprint.Lib.N78_LastChamber.Pocket m h0 h1 (extPath b) (extPath c) D) (T : Set Sph)
    (hbc : ∀ z ∈ b '' Icc 0 1 ∪ c '' Icc 0 1, z.re ∈ Ioo 0 m → pt z ∈ T) (W : Set ℂ)
    (hW : IsPreconnected W) (hs : W ⊆ {z : ℂ | z.re ∈ Ioo 0 m}) (hd : ∀ z ∈ W, pt z ∉ T)
    (hne : (pt '' W ∩ D).Nonempty) : pt '' W ⊆ D := by
  refine P.comp W hW (fun z hz => ⟨hs hz, ?_⟩) hne
  rintro (r | r)
  · exact hd z hz (hbc z (Or.inl ((range_strip hb (hs hz)).1 r)) (hs hz))
  · exact hd z hz (hbc z (Or.inr ((range_strip hc (hs hz)).1 r)) (hs hz))

/-- The chamber which reaches the far edge, seen from the held path `A`; `X` is any crossing partner. -/
theorem chamber_pocket (I : AnnularCut) (hI : I.marked) (hs : I.separated) (A X : Curve) (s : Bool)
    (h : I.crossing (if s then (A, X) else (X, A))) (D : Chamber) (hD : D ∈ I.disks A s)
    (e : (closure D.U ∩ I.oneEdge).Nonempty) :
    ∃ h0 : ℝ, h0 = (if s then (uc A 1).im else (uc A 1).im - 2 * π) ∧
      D.U ⊆ pt '' {z : ℂ | z.re ∈ Ioo 0 I.modulus} ∧
      (∀ W : Set ℂ, IsPreconnected W → W ⊆ {z : ℂ | z.re ∈ Ioo 0 I.modulus} →
        (∀ z ∈ W, ∀ k : ℤ, pt z ∉ (A.map (atInfinity (deck k))).trace) →
        (pt '' W ∩ D.U).Nonempty → pt '' W ⊆ D.U) ∧
      (∀ y ∈ Ioo h0 (h0 + 2 * π), pt ((I.modulus : ℂ) + y * Complex.I) ∈ closure D.U ∧
        ∃ r > 0, ∀ z ∈ ball ((I.modulus : ℂ) + y * Complex.I) r, z.re < I.modulus → pt z ∈ D.U) ∧
      D.enter ∈ closure D.U ∧
      (pt (((if s then I.force else I.driver : ℝ) : ℂ) * Complex.I) ∈ closure D.U →
        D.enter = pt (((if s then I.force else I.driver : ℝ) : ℂ) * Complex.I)) ∧
      (s = false →
        I.nearestBase A .right < I.driver ∧ I.driver < I.nearestBase A .left ∧
        pt ((I.nearestBase A .right : ℂ) * Complex.I) ∈ (A.map (atInfinity (deck (-1)))).trace ∧
        pt ((I.nearestBase A .left : ℂ) * Complex.I) ∈ A.trace ∧
        (pt ((I.driver : ℂ) * Complex.I) ∈ closure D.U →
          ∀ y ∈ Icc (I.nearestBase A .right) (I.nearestBase A .left), pt ((y : ℂ) * Complex.I) ∈ closure D.U) ∧
        (∀ y : ℝ, pt ((y : ℂ) * Complex.I) ∈ closure D.U →
          (∀ k : ℤ, pt ((y : ℂ) * Complex.I) ∉ (A.map (atInfinity (deck k))).trace) →
          y ∈ Ioo (I.nearestBase A .right) (I.nearestBase A .left))) := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have sep : I.force - I.driver ∈ Ioo 0 fullTurn := hs
  have turn : fullTurn = 2 * π := rfl
  have key : ∀ C : Chamber, C ∈ I.disks A s →
      IsComp (I.strip \ ((I.pieces A s).1.trace ∪ (I.pieces A s).2.trace)) C.U ∧ C.marked ∧
        C.U ⊆ pt '' I.gap A s ∧ C.enter ∈ (I.pieces A s).1.trace ∩ (I.pieces A s).2.trace :=
    fun C h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  obtain ⟨comp, ⟨f, ch⟩, gap, ent⟩ := key D hD
  have pos : ∀ (Y : Curve) (k : ℤ),
      ((I.extendedLine Y).translate k).pos = extPath (lifted Y k) := by
    intro Y k
    have e : (I.extendedLine Y).pos = extPath (uc Y) :=
      IGBlueprint.Lib.N77_4.pos_eq ⟨I.modulus, I.driver, I.force⟩ Y
    funext t
    show deck k ((I.extendedLine Y).pos t) = _
    rw [e]
    simp only [deck, IGBlueprint.Lib.N77_4.extPath, lifted, fullTurn]
    push_cast
    ring
  have held : ∀ (Y : Curve) (e : Bool), I.ordered (if s then (A, X) else (X, A)) →
      (Y = if e then (if s then (A, X) else (X, A)).2 else (if s then (A, X) else (X, A)).1) →
      pole ∉ Y.trace → Held I.modulus (if e then I.force else I.driver) Y := by
    intro Y e o hY hp
    have q := o.1 e
    rw [← hY] at q
    obtain ⟨q1, q2, q3, q4, q5, -⟩ := q
    exact ⟨q1, q2, q3, q4, q5, hp⟩
  have poles : pole ∉ (if s then (A, X) else (X, A)).1.trace ∧
      pole ∉ (if s then (A, X) else (X, A)).2.trace := by
    have o := h.1
    exact IGBlueprint.Lib.N77_4.no_pole ⟨I.modulus, I.driver, I.force⟩ _ _
      ⟨(o.1 false).1, (o.1 false).2.1, (o.1 false).2.2.1, (o.1 false).2.2.2.1⟩
      ⟨(o.1 true).1, (o.1 true).2.1, (o.1 true).2.2.1, (o.1 true).2.2.2.1⟩
      (fun j => ⟨(o.2.2 j).1, (o.2.2 j).2.1⟩)
  cases s
  · have o : I.ordered (X, A) := h.1
    have hX : Held I.modulus I.driver X := held X false h.1 rfl poles.1
    have hA : Held I.modulus I.force A := held A true h.1 rfl poles.2
    have off0 : pt ((I.driver : ℂ) * Complex.I) ∉ A.openTrace := by
      have q := (o.1 true).2.2.2.2.2 0 false
      have e : pt (deck 0 (value (I.start false))) = pt ((I.driver : ℂ) * Complex.I) := by
        show pt (deck 0 ((I.driver : ℂ) * Complex.I)) = _
        simp [deck]
      rwa [e] at q
    have off1 : pt (((I.driver + 2 * π : ℝ) : ℂ) * Complex.I) ∉ A.openTrace := by
      have q := (o.1 true).2.2.2.2.2 1 false
      have e : pt (deck 1 (value (I.start false))) =
          pt (((I.driver + 2 * π : ℝ) : ℂ) * Complex.I) := by
        show pt (deck 1 ((I.driver : ℂ) * Complex.I)) = _
        congr 1
        simp only [deck, fullTurn]
        push_cast
        ring
      rwa [e] at q
    have low : range (extPath (lifted A (-1))) ⊆ closure (downSet (extPath (uc X))) := by
      have q := (o.2.2 (-1)).2.1.2.2.1
      change range ((I.extendedLine A).translate (-1)).pos ⊆
        closure (downSet ((I.extendedLine X).translate (-1 + 1)).pos) at q
      rw [pos, pos, show (-1 + 1 : ℤ) = 0 by ring, lifted_zero X] at q
      exact q
    have high : range (extPath (uc A)) ⊆ closure (upSet (extPath (uc X))) := by
      have q := (o.2.2 0).1.2.2.2
      change range ((I.extendedLine A).translate 0).pos ⊆
        closure (upSet ((I.extendedLine X).translate 0).pos) at q
      rw [pos, pos, lifted_zero, lifted_zero] at q
      exact q
    set u := I.nearestBase A .right with hu
    set v := I.nearestBase A .left with hv
    obtain ⟨b, c, h1, Pb, Pc, P0, P1, hb, hc, tB, tC⟩ :=
      legs_first hm sep hX hA off0 off1 low high
    have contI : Continuous fun y : ℝ => pt ((y : ℂ) * Complex.I) :=
      OnePoint.continuous_coe.comp (by fun_prop)
    have closed : ∀ d : Curve, IsClosed d.trace := fun d =>
      (isCompact_Icc.image (IGBlueprint.Lib.N17_2Window.continuous_run d)).isClosed
    have umem : u ∈ {y ∈ Icc (I.force - fullTurn) I.driver |
        pt (y * Complex.I) ∈ (A.map (atInfinity (deck (-1)))).trace} := by
      refine IsClosed.csSup_mem (isClosed_Icc.inter ((closed _).preimage contI)) ?_
        ⟨I.driver, fun y hy => hy.1.2⟩
      refine ⟨I.force - fullTurn, ⟨le_rfl, by linarith [sep.2]⟩, ?_⟩
      have st := hA.shift_start (-1)
      have e : I.force - fullTurn = I.force + 2 * Real.pi * ((-1 : ℤ) : ℝ) := by
        rw [turn]; push_cast; ring
      rw [e, ← st]
      exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    have vmem : v ∈ {y ∈ Icc I.driver I.force | pt (y * Complex.I) ∈ A.trace} := by
      refine IsClosed.csInf_mem (isClosed_Icc.inter ((closed _).preimage contI)) ?_
        ⟨I.driver, fun y hy => hy.1.1⟩
      refine ⟨I.force, ⟨by linarith [sep.1], le_rfl⟩, ?_⟩
      rw [← hA.start]
      exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    have usup : ∀ y ∈ Icc (I.force - fullTurn) I.driver,
        pt (y * Complex.I) ∈ (A.map (atInfinity (deck (-1)))).trace → y ≤ u := fun y hy hp =>
      le_csSup ⟨I.driver, fun z hz => hz.1.2⟩ ⟨hy, hp⟩
    have vinf : ∀ y ∈ Icc I.driver I.force, pt (y * Complex.I) ∈ A.trace → v ≤ y := fun y hy hp =>
      csInf_le ⟨I.driver, fun z hz => hz.1.1⟩ ⟨hy, hp⟩
    have height : ∀ y : ℝ, pt ((y : ℂ) * Complex.I) ∈ A.trace →
        pt ((y : ℂ) * Complex.I) ∈ A.openTrace ∨ y = I.force := by
      intro y hy
      rw [hA.trace] at hy
      obtain ⟨_, ⟨t, ht, rfl⟩, ey⟩ := hy
      have ey' : uc A t = (y : ℂ) * Complex.I := OnePoint.coe_injective ey
      rcases eq_or_lt_of_le ht.1 with h0 | h0
      · refine Or.inr ?_
        rw [← h0, (hA.cross hm).zero] at ey'
        simpa using (congrArg Complex.im ey').symm
      rcases eq_or_lt_of_le ht.2 with h1' | h1'
      · rw [h1'] at ey'
        have := (hA.cross hm).one
        rw [ey'] at this
        simp at this
        exact absurd this hm.ne
      · exact Or.inl ⟨t, ⟨h0, h1'⟩, by rw [hA.run ht, ey']⟩
    have udr : u < I.driver := by
      refine lt_of_le_of_ne umem.1.2 fun ee => ?_
      have m1 := umem.2
      rw [ee, hA.shift_trace] at m1
      obtain ⟨_, ⟨t, ht, rfl⟩, et⟩ := m1
      have et' := OnePoint.coe_injective et
      have e2 : uc A t = ((I.driver + 2 * π : ℝ) : ℂ) * Complex.I := by
        unfold lifted at et'
        push_cast at et' ⊢
        linear_combination et'
      have m2 : pt (((I.driver + 2 * π : ℝ) : ℂ) * Complex.I) ∈ A.trace := by
        rw [hA.trace, ← e2]
        exact ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      rcases height _ m2 with m3 | m3
      · exact off1 m3
      · have := sep.2
        rw [turn] at this
        linarith
    have dvr : I.driver < v := by
      refine lt_of_le_of_ne vmem.1.1 fun ee => ?_
      have m1 := vmem.2
      rw [← ee] at m1
      rcases height _ m1 with m3 | m3
      · exact off0 m3
      · linarith [sep.1]
    set Tu := (A.map (atInfinity (deck (-1)))).between (pt (u * Complex.I))
      (A.map (atInfinity (deck (-1)))).finish with hTu
    set Tv := A.between (pt (v * Complex.I)) A.finish with hTv
    have stu : Tu.start = pt (u * Complex.I) := by
      rw [hTu]
      unfold Curve.between
      rw [IGBlueprint.Lib.N1_1J.part_start]
      exact (IGBlueprint.Lib.N17_2Step.firstTime_spec umem.2).2
    have stv : Tv.start = pt (v * Complex.I) := by
      rw [hTv]
      unfold Curve.between
      rw [IGBlueprint.Lib.N1_1J.part_start]
      exact (IGBlueprint.Lib.N17_2Step.firstTime_spec vmem.2).2
    have Bu : pt '' (b '' Icc 0 1) =
        pt '' ((fun t : ℝ => (t : ℂ) * Complex.I) '' uIcc I.driver u) ∪ Tu.trace := by
      rw [← tB]
      exact trace_leg _ _ _ stu
    have Cv : pt '' (c '' Icc 0 1) =
        pt '' ((fun t : ℝ => (t : ℂ) * Complex.I) '' uIcc I.driver v) ∪ Tv.trace := by
      rw [← tC]
      exact trace_leg _ _ _ stv
    have eB : (I.pieces A false).1.trace = pt '' (b '' Icc 0 1) := tB
    have eC : (I.pieces A false).2.trace = pt '' (c '' Icc 0 1) := tC
    rw [eB, eC] at comp ent
    have g : D.U ⊆ pt '' (upSet (extPath (lifted A (-1))) ∩ downSet (extPath (uc A))) := by
      have eg : I.gap A false =
          upSet ((I.extendedLine A).translate (-1)).pos ∩
            downSet ((I.extendedLine A).translate 0).pos := by
        have z : (I.extendedLine A).translate 0 = I.extendedLine A := by
          show ({I.extendedLine A with pos := deck 0 ∘ (I.extendedLine A).pos} : Passage) = _
          have : deck 0 = id := by funext w; simp [deck]
          rw [this]
          rfl
        rw [z]
        rfl
      rwa [eg, pos, pos, lifted_zero] at gap
    have e1 : h1 = h1 - 2 * π + 2 * π := by ring
    have Pc' : IGBlueprint.Lib.N78_LastChamber.Path I.modulus I.driver (h1 - 2 * π + 2 * π) c := by
      rwa [← e1]
    have P1' : IGBlueprint.Lib.N78_LastChamber.Path I.modulus I.force (h1 - 2 * π + 2 * π) (uc A) := by
      rwa [← e1]
    obtain ⟨P, hent, only, far, hside⟩ :=
      pocket_common hm (hX.cross hm) Pb Pc' P0 P1' hb hc _ rfl comp g ch e ent
    have lifts : ∀ z ∈ b '' Icc 0 1 ∪ c '' Icc 0 1, z.re ∈ Ioo 0 I.modulus →
        pt z ∈ {w : Sph | ∃ k : ℤ, w ∈ (A.map (atInfinity (deck k))).trace} := by
      have ax : ∀ (z : ℂ) (S : Set ℝ), z.re ∈ Ioo 0 I.modulus →
          pt z ∉ pt '' ((fun t : ℝ => (t : ℂ) * Complex.I) '' S) := by
        rintro z S zr ⟨_, ⟨t, -, rfl⟩, ee⟩
        rw [← OnePoint.coe_injective ee] at zr
        simp at zr
      rintro z (hz | hz) zr
      · have m1 : pt z ∈ pt '' (b '' Icc 0 1) := mem_image_of_mem _ hz
        rw [Bu] at m1
        exact ⟨-1, between_sub _ _ _ (m1.resolve_left (ax z _ zr))⟩
      · have m1 : pt z ∈ pt '' (c '' Icc 0 1) := mem_image_of_mem _ hz
        rw [Cv] at m1
        refine ⟨0, ?_⟩
        rw [zero_shift]
        exact between_sub _ _ _ (m1.resolve_left (ax z _ zr))
    have xoff : ∀ y ∈ Icc (I.force - fullTurn) I.force, y ≠ I.driver →
        (y : ℂ) * Complex.I ∉ range (extPath (uc X)) := by
      intro y hy ne r
      rw [IGBlueprint.Lib.N77_4.mem_range_extPath] at r
      have Xc := hX.cross hm
      rcases r with ⟨t, ht, et⟩ | ⟨t, ht, et⟩ | ⟨t, ht, et⟩
      · rw [Xc.zero] at et
        have := congrArg Complex.im et
        simp at this
        exact ne this.symm
      · have m1 : pt ((y : ℂ) * Complex.I) ∈ X.trace \ {X.start} := by
          refine ⟨?_, fun ee => ne ?_⟩
          · rw [hX.trace, ← et]
            exact ⟨_, ⟨t, ht, rfl⟩, rfl⟩
          · rw [mem_singleton_iff, hX.start] at ee
            simpa using congrArg Complex.im (OnePoint.coe_injective ee)
        exact o.2.1.le_bot ⟨m1, _, ⟨y, hy, rfl⟩, rfl⟩
      · have := congrArg Complex.re et
        have h1' := Xc.one
        simp [h1'] at this
        have h2 : (0 : ℝ) ≤ t := by simpa using ht
        linarith
    have both : ∀ y : ℝ, pt ((y : ℂ) * Complex.I) ∈ pt '' (b '' Icc 0 1) →
        pt ((y : ℂ) * Complex.I) ∈ pt '' (c '' Icc 0 1) → y ∈ Icc (I.force - fullTurn) I.force →
        y = I.driver := by
      rintro y ⟨z, ⟨t, ht, rfl⟩, ez⟩ ⟨z', ⟨t', ht', rfl⟩, ez'⟩ hy
      by_contra ne
      have ez := OnePoint.coe_injective ez
      have ez' := OnePoint.coe_injective ez'
      have rb : (y : ℂ) * Complex.I ∈ range (extPath b) :=
        ⟨t, by rw [IGBlueprint.Lib.N77_4.extPath_mid b ht, ez]⟩
      have rc : (y : ℂ) * Complex.I ∈ range (extPath c) :=
        ⟨t', by rw [IGBlueprint.Lib.N77_4.extPath_mid c ht', ez']⟩
      have Xl := (hX.cross hm).properLine hm
      obtain ⟨hU, hD, dis, hcov, -⟩ := Xl.sides
      have m0 : (y : ℂ) * Complex.I ∈ upSet (extPath (uc X)) ∪ downSet (extPath (uc X)) := by
        rw [hcov]
        exact xoff y hy ne
      rcases m0 with m0 | m0
      · exact (dis.closure_right hU).le_bot ⟨m0, hb rb⟩
      · exact (dis.symm.closure_right hD).le_bot ⟨m0, hc rc⟩
    have axb : ∀ y ∈ uIcc I.driver u, pt ((y : ℂ) * Complex.I) ∈ pt '' (b '' Icc 0 1) := fun y hy => by
      rw [Bu]
      exact Or.inl ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    have axc : ∀ y ∈ uIcc I.driver v, pt ((y : ℂ) * Complex.I) ∈ pt '' (c '' Icc 0 1) := fun y hy => by
      rw [Cv]
      exact Or.inl ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    have uge : I.force - fullTurn ≤ u := umem.1.1
    have vle : v ≤ I.force := vmem.1.2
    have free : ∀ y ∈ Ioo u v, pt ((y : ℂ) * Complex.I) ∉ Tu.trace ∪ Tv.trace := by
      have s2 := sep.2
      have s1 := sep.1
      intro y hy
      have yw : y ∈ Icc (I.force - fullTurn) I.force := ⟨uge.trans hy.1.le, hy.2.le.trans vle⟩
      rintro (m1 | m1)
      · rcases le_or_gt y I.driver with yd | yd
        · have := usup y ⟨yw.1, yd⟩ (between_sub _ _ _ m1)
          linarith [hy.1]
        · have e1 := both y (by rw [Bu]; exact Or.inr m1)
            (axc y (by rw [uIcc_of_le dvr.le]; exact ⟨yd.le, hy.2.le⟩)) yw
          linarith
      · rcases le_or_gt I.driver y with yd | yd
        · have := vinf y ⟨yd, yw.2⟩ (between_sub _ _ _ m1)
          linarith [hy.2]
        · have e1 := both y (axb y (by rw [uIcc_of_ge udr.le]; exact ⟨hy.1.le, yd.le⟩))
            (by rw [Cv]; exact Or.inr m1) yw
          linarith
    refine ⟨h1 - 2 * π, ?_, P.strip, ?_, far, hent, only, fun _ => ⟨udr, dvr, umem.2, vmem.2, ?_, ?_⟩⟩
    · have := P1.top
      simp only [Bool.false_eq_true, if_false]
      linarith
    · intro W hW hWs hd hne
      exact pocket_open Pb Pc' P _ lifts W hW hWs (fun z hz ⟨k, hk⟩ => hd z hz k hk) hne
    · intro hdr
      set K : Set ℂ := closure ((b '' Icc 0 1 ∪ c '' Icc 0 1) ∩ {z : ℂ | 0 < z.re}) with hK
      have KT : K ⊆ pt ⁻¹' (Tu.trace ∪ Tv.trace) := by
        refine closure_minimal ?_ (((closed Tu).union (closed Tv)).preimage OnePoint.continuous_coe)
        rintro z ⟨hz | hz, zr⟩
        · have m1 : pt z ∈ pt '' (b '' Icc 0 1) := mem_image_of_mem _ hz
          rw [Bu] at m1
          refine Or.inl (m1.resolve_left ?_)
          rintro ⟨_, ⟨t, -, rfl⟩, ee⟩
          rw [← OnePoint.coe_injective ee] at zr
          simp at zr
        · have m1 : pt z ∈ pt '' (c '' Icc 0 1) := mem_image_of_mem _ hz
          rw [Cv] at m1
          refine Or.inr (m1.resolve_left ?_)
          rintro ⟨_, ⟨t, -, rfl⟩, ee⟩
          rw [← OnePoint.coe_injective ee] at zr
          simp at zr
      have SS : pt '' ({z : ℂ | z.re ∈ Ioo 0 I.modulus} \ K) ⊆
          pt '' {z : ℂ | z.re ∈ Ioo 0 I.modulus} \ (pt '' (b '' Icc 0 1) ∪ pt '' (c '' Icc 0 1)) := by
        rintro _ ⟨z, ⟨zs, zk⟩, rfl⟩
        refine ⟨⟨z, zs, rfl⟩, ?_⟩
        rintro (⟨w, hw, ew⟩ | ⟨w, hw, ew⟩)
        · rw [OnePoint.coe_injective ew] at hw
          exact zk (subset_closure ⟨Or.inl hw, zs.1⟩)
        · rw [OnePoint.coe_injective ew] at hw
          exact zk (subset_closure ⟨Or.inr hw, zs.1⟩)
      have inner : ∀ y ∈ Ioo u v, pt ((y : ℂ) * Complex.I) ∈ closure D.U := by
        intro y hy
        refine IGBlueprint.Lib.N78_2Sits.edge_segment_closure hm isClosed_closure SS diff_subset comp
          (a := I.driver) (fun t ht k => ?_) hdr
        have tm : t ∈ Ioo u v :=
          (convex_Ioo u v).ordConnected.uIcc_subset ⟨udr, dvr⟩ hy ht
        exact free t tm (KT k)
      have uv : u < v := udr.trans dvr
      intro y hy
      have sub : Icc u v ⊆ (fun y : ℝ => pt ((y : ℂ) * Complex.I)) ⁻¹' closure D.U := by
        rw [← closure_Ioo uv.ne]
        exact closure_minimal inner (isClosed_closure.preimage contI)
      exact sub hy
    · intro y hy hn
      have emb : IsOpenEmbedding pt := OnePoint.isOpenEmbedding_coe
      set W : Set ℂ := pt ⁻¹' D.U with hW
      have DW : D.U = pt '' W := by
        refine (image_preimage_eq_of_subset fun v hv => ?_).symm
        obtain ⟨z, -, rfl⟩ := P.strip hv
        exact mem_range_self z
      have zc : (y : ℂ) * Complex.I ∈ closure W := by
        rw [emb.isEmbedding.closure_eq_preimage_closure_image]
        show pt ((y : ℂ) * Complex.I) ∈ closure (pt '' W)
        rw [← DW]
        exact hy
      have WS : W ⊆ upSet (extPath b) ∩ downSet (extPath c) := by
        intro w hw
        obtain ⟨w', hw', ew⟩ := hside hw
        rwa [OnePoint.coe_injective ew] at hw'
      have n0 : pt ((y : ℂ) * Complex.I) ∉ A.trace := by
        have := hn 0
        rwa [zero_shift] at this
      constructor
      · by_contra le
        rw [not_lt] at le
        have ne : y ≠ u := fun ee => hn (-1) (ee ▸ umem.2)
        have yu : y < u := lt_of_le_of_ne le ne
        have nr : (y : ℂ) * Complex.I ∉ range (extPath b) := by
          intro r
          rw [IGBlueprint.Lib.N77_4.mem_range_extPath] at r
          rcases r with ⟨t, ht, et⟩ | ⟨t, ht, et⟩ | ⟨t, ht, et⟩
          · rw [Pb.zero] at et
            have := congrArg Complex.im et
            simp at this
            linarith
          · have m1 : pt ((y : ℂ) * Complex.I) ∈ pt '' (b '' Icc 0 1) :=
              ⟨_, ⟨t, ht, et⟩, rfl⟩
            rw [Bu] at m1
            rcases m1 with ⟨_, ⟨t', ht', rfl⟩, ee⟩ | m1
            · have := congrArg Complex.im (OnePoint.coe_injective ee)
              simp at this
              rw [this, uIcc_of_ge udr.le] at ht'
              linarith [ht'.1]
            · exact hn (-1) (between_sub _ _ _ m1)
          · have := congrArg Complex.re et
            simp [Pb.one] at this
            have h2 : (0 : ℝ) ≤ t := by simpa using ht
            linarith
        have dn := edge_below hm Pb (yu.trans udr) nr
        obtain ⟨w, hw1, hw2⟩ := mem_closure_iff.1 zc _ (Pb.bank hm).line.sides.2.1 dn
        obtain ⟨hU, -, dis, -⟩ := (Pb.bank hm).line.sides
        exact dis.le_bot ⟨(WS hw2).1, hw1⟩
      · by_contra le
        rw [not_lt] at le
        have ne : y ≠ v := fun ee => n0 (ee ▸ vmem.2)
        have vy : v < y := lt_of_le_of_ne le ne.symm
        have nr : (y : ℂ) * Complex.I ∉ range (extPath c) := by
          intro r
          rw [IGBlueprint.Lib.N77_4.mem_range_extPath] at r
          rcases r with ⟨t, ht, et⟩ | ⟨t, ht, et⟩ | ⟨t, ht, et⟩
          · rw [Pc.zero] at et
            have := congrArg Complex.im et
            simp at this
            linarith
          · have m1 : pt ((y : ℂ) * Complex.I) ∈ pt '' (c '' Icc 0 1) :=
              ⟨_, ⟨t, ht, et⟩, rfl⟩
            rw [Cv] at m1
            rcases m1 with ⟨_, ⟨t', ht', rfl⟩, ee⟩ | m1
            · have := congrArg Complex.im (OnePoint.coe_injective ee)
              simp at this
              rw [this, uIcc_of_le dvr.le] at ht'
              linarith [ht'.2]
            · exact n0 (between_sub _ _ _ m1)
          · have := congrArg Complex.re et
            simp [Pc.one] at this
            have h2 : (0 : ℝ) ≤ t := by simpa using ht
            linarith
        have up := edge_above hm Pc (dvr.trans vy) nr
        obtain ⟨w, hw1, hw2⟩ := mem_closure_iff.1 zc _ (Pc.bank hm).line.sides.1 up
        obtain ⟨-, -, dis, -⟩ := (Pc.bank hm).line.sides
        exact dis.le_bot ⟨hw1, (WS hw2).2⟩
  · have o : I.ordered (A, X) := h.1
    have hA : Held I.modulus I.driver A := held A false h.1 rfl poles.1
    have hX : Held I.modulus I.force X := held X true h.1 rfl poles.2
    have low : range (extPath (uc A)) ⊆ closure (downSet (extPath (uc X))) := by
      have q := (o.2.2 0).1.2.2.1
      change range ((I.extendedLine A).translate 0).pos ⊆
        closure (downSet ((I.extendedLine X).translate 0).pos) at q
      rw [pos, pos, lifted_zero, lifted_zero] at q
      exact q
    have high : range (extPath (lifted A 1)) ⊆ closure (upSet (extPath (uc X))) := by
      have q := (o.2.2 0).2.1.2.2.2
      change range ((I.extendedLine A).translate (0 + 1)).pos ⊆
        closure (upSet ((I.extendedLine X).translate 0).pos) at q
      rw [pos, pos, show (0 + 1 : ℤ) = 1 by ring, lifted_zero X] at q
      exact q
    obtain ⟨b, c, h0, Pb, Pc, P0, P1, hb, hc, tB, tC⟩ :=
      legs_second hm sep hA hX o.2.1 low high
    have eB : (I.pieces A true).1.trace = pt '' (b '' Icc 0 1) := tB
    have eC : (I.pieces A true).2.trace = pt '' (c '' Icc 0 1) := tC
    have Bu : pt '' (b '' Icc 0 1) =
        pt '' ((fun t : ℝ => (t : ℂ) * Complex.I) '' uIcc I.force I.driver) ∪ A.trace := by
      rw [← tB]
      exact trace_leg _ _ _ hA.start
    have st1 : (A.map (atInfinity (deck 1))).start =
        pt (((I.driver + fullTurn : ℝ) : ℂ) * Complex.I) := by
      have := hA.shift_start 1
      simpa only [Int.cast_one, mul_one, turn] using this
    have Cv : pt '' (c '' Icc 0 1) =
        pt '' ((fun t : ℝ => (t : ℂ) * Complex.I) '' uIcc I.force (I.driver + fullTurn)) ∪
          (A.map (atInfinity (deck 1))).trace := by
      rw [← tC]
      exact trace_leg _ _ _ st1
    rw [eB, eC] at comp ent
    have g : D.U ⊆ pt '' (upSet (extPath (uc A)) ∩ downSet (extPath (lifted A 1))) := by
      have eg : I.gap A true =
          upSet ((I.extendedLine A).translate 0).pos ∩
            downSet ((I.extendedLine A).translate 1).pos := by
        have z : (I.extendedLine A).translate 0 = I.extendedLine A := by
          show ({I.extendedLine A with pos := deck 0 ∘ (I.extendedLine A).pos} : Passage) = _
          have : deck 0 = id := by funext w; simp [deck]
          rw [this]
          rfl
        rw [z]
        rfl
      rwa [eg, pos, pos, lifted_zero] at gap
    obtain ⟨P, hent, only, far, -⟩ :=
      pocket_common hm (hX.cross hm) Pb Pc P0 P1 hb hc _ rfl comp g ch e ent
    have lifts : ∀ z ∈ b '' Icc 0 1 ∪ c '' Icc 0 1, z.re ∈ Ioo 0 I.modulus →
        pt z ∈ {w : Sph | ∃ k : ℤ, w ∈ (A.map (atInfinity (deck k))).trace} := by
      have ax : ∀ (z : ℂ) (S : Set ℝ), z.re ∈ Ioo 0 I.modulus →
          pt z ∉ pt '' ((fun t : ℝ => (t : ℂ) * Complex.I) '' S) := by
        rintro z S zr ⟨_, ⟨t, -, rfl⟩, ee⟩
        rw [← OnePoint.coe_injective ee] at zr
        simp at zr
      rintro z (hz | hz) zr
      · have m1 : pt z ∈ pt '' (b '' Icc 0 1) := mem_image_of_mem _ hz
        rw [Bu] at m1
        refine ⟨0, ?_⟩
        rw [zero_shift]
        exact m1.resolve_left (ax z _ zr)
      · have m1 : pt z ∈ pt '' (c '' Icc 0 1) := mem_image_of_mem _ hz
        rw [Cv] at m1
        exact ⟨1, m1.resolve_left (ax z _ zr)⟩
    refine ⟨h0, ?_, P.strip, ?_, far, hent, only, fun hf => absurd hf (by simp)⟩
    · have := P0.top
      simp only [if_true]
      exact this.symm
    · intro W hW hWs hd hne
      exact pocket_open Pb Pc P _ lifts W hW hWs (fun z hz ⟨k, hk⟩ => hd z hz k hk) hne

theorem edge_facts (I : AnnularCut) (hI : I.marked) :
    Continuous I.edgeAngle ∧ StrictMono I.edgeAngle ∧
      (∀ (y : ℝ) (n : ℤ), I.edgeAngle (y + n * (2 * π)) = I.edgeAngle y + n * (2 * π)) ∧
      ∀ y ∈ Ioo (0:ℝ) (2 * π), I.edgeAngle y ∈ Ioo (0:ℝ) (2 * π) := by
  have hM : 0 < I.modulus := hI.2.2.2.1
  have hcont := AnnularCut.edgeAngle_continuous I hI
  have hmono := AnnularCut.edgeAngle_mono I hI
  have hper : ∀ w, I.diskLog (w + (2 * π : ℝ) * Complex.I) = I.diskLog w := by
    intro w
    have h : Complex.exp (w + (2 * π : ℝ) * Complex.I - I.modulus) = Complex.exp (w - I.modulus) := by
      rw [show w + ((2 * π : ℝ) : ℂ) * Complex.I - I.modulus = w - I.modulus + 2 * π * Complex.I by
          push_cast; ring, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    unfold AnnularCut.diskLog AnnularCut.logPoint
    rw [h]
  have hz : pt 0 ∈ I.fill := by
    obtain ⟨e, he, hstub, _⟩ := hI.2.2.2.2.2.2.2.1
    show pt 0 ∈ (connectedComponentIn I.stub.traceᶜ pole)ᶜ
    rw [hstub]
    exact IGBlueprint.Lib.N79_2.pt_zero_mem_fill he _
  have h0 : I.outer.diskChart (pt 0) ∉ I.region := by
    rw [hI.1.2.2.1]
    exact fun h => h.2 hz
  have hpole : pole ∉ I.outer.region := IGBlueprint.Lib.N79_2.pole_not_mem_region hI.1.1 _
  have hfits := hI.2.2.2.2.2.2.2.2
  have key := IGBlueprint.Lib.N79_2.stripDisk_edge (m := I.modulus) hM (F := I.map)
    (D := I.outer.diskChart) (U := I.region) (W := I.outer.region) hI.2.2.2.2.1 hI.1.2.2.2.1
    diff_subset h0 hpole hfits.1 hfits.2.2 _ rfl
  obtain ⟨-, -, e0, er, elim⟩ := key.2 I.edgeAngle rfl
  exact ⟨hcont, hmono, IGBlueprint.Lib.N78_2Sits.edge_period hM hper hcont hmono e0 er elim, er⟩

/-- The receiver of the moving path lies in one turn above (or below) the landing height of the held path. -/
theorem receive_window (I : AnnularCut) (p : PairParameters) (hI : I.marked) (hm : I.outer.matched p)
    (s : Bool) {yA y : ℝ} (hA : pt ((I.modulus : ℂ) + yA * Complex.I) ∈ I.receive (!s))
    (hy : pt ((I.modulus : ℂ) + y * Complex.I) ∈ I.receive s) :
    y ∈ Ioo (if s then yA else yA - 2 * π) ((if s then yA else yA - 2 * π) + 2 * π) := by
  obtain ⟨-, mono, per, -⟩ := edge_facts I hI
  have val : ∀ y : ℝ, (value (pt ((I.modulus : ℂ) + y * Complex.I))).im = y := by
    intro y
    show ((I.modulus : ℂ) + y * Complex.I).im = y
    simp
  have win : ∀ a b : ℝ, I.edgeAngle b - I.edgeAngle a ∈ Ioo 0 fullTurn → a < b ∧ b < a + 2 * π := by
    intro a b h
    have turn : fullTurn = 2 * π := rfl
    refine ⟨?_, ?_⟩
    · by_contra hn
      have := mono.monotone (not_lt.1 hn)
      linarith [h.1]
    · by_contra hn
      have := mono.monotone (not_lt.1 hn)
      have e1 := per a 1
      push_cast at e1
      rw [one_mul] at e1
      rw [e1] at this
      linarith [h.2]
  have e1 := hA.2
  have e2 := hy.2
  rw [val] at e1 e2
  cases s
  · have h := hm.1 _ e2 _ e1
    simp only [Bool.not_false, Bool.not_true, sub_add_cancel] at h
    obtain ⟨h1, h2⟩ := win _ _ h
    simp only [Bool.false_eq_true, if_false]
    exact ⟨by linarith, by linarith⟩
  · have h := hm.1 _ e1 _ e2
    simp only [Bool.not_false, Bool.not_true, sub_add_cancel] at h
    obtain ⟨h1, h2⟩ := win _ _ h
    simp only [if_true]
    exact ⟨h1, h2⟩

/-- A half disk of the ribbon at a point of its left flank, or at its entrance on the left edge. -/
theorem flank_half (I : AnnularCut) (Y : Ribbon) (hv : Y.valid) (hr : ribbonFull Y (I.base ∪ I.oneEdge))
    (hsub : Y.outer ⊆ I.strip) (z0 : ℂ) (hq : pt z0 ∈ Y.endFlanks ∨ pt z0 = Y.entry) :
    ∃ r > 0, ∀ z ∈ ball z0 r, z.re ∈ Ioo 0 I.modulus → pt z ∈ Y.outer := by
  obtain ⟨⟨⟨hu, hcont⟩, f0, f1⟩, hio, -, hef, -, hms, -, hmo⟩ := hv
  obtain ⟨-, hVo, fbij, -, -⟩ := hu
  rcases hq with hq | hq
  · have fr := hef hq
    have im : pt z0 ∈ Y.chart '' closure half := by
      have cl : IsClosed (Y.chart '' closure half) :=
        (isClosed_closure.isCompact.image_of_continuousOn hcont).isClosed
      refine closure_minimal (fun w hw => ?_) cl fr.1
      obtain ⟨x, hx, e⟩ := fbij.surjOn hw
      exact ⟨x, subset_closure hx, e⟩
    obtain ⟨u, hu', eu⟩ := im
    have un : u ∉ half := by
      intro h
      have : Y.chart u ∈ Y.outer := fbij.mapsTo h
      rw [eu] at this
      exact fr.2 (hVo.1.interior_eq.symm ▸ this)
    obtain ⟨δ, hδ, hc⟩ := hr.2.2 u ⟨hu', un⟩ (eu ▸ hq)
    have ne := IGBlueprint.Lib.N78_2Host.nhdsWithin_half_neBot hu'
    have ht : Tendsto Y.chart (𝓝[half] u) (𝓝 (pt z0)) :=
      eu ▸ (hcont u hu').mono_left (nhdsWithin_mono _ subset_closure)
    rw [eu] at hc
    refine IGBlueprint.Lib.N78_2Host.halfDisk hδ ht ?_ hc
    filter_upwards [self_mem_nhdsWithin] with x hx using hsub (fbij.mapsTo hx)
  · obtain ⟨ε, hε, h1, -⟩ := hr.2.1.2.2
    have ht : Tendsto Y.model.run (𝓝[>] (0:ℝ)) (𝓝 (pt z0)) := by
      have c := (IGBlueprint.Lib.N1_2.continuousOn_run Y.model) 0 ⟨le_rfl, zero_le_one⟩
      have e : Y.model.run 0 = pt z0 := by
        rw [hq, ← hms]
        rfl
      rw [← e]
      exact c.mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsGT zero_lt_one))
    have mo : ∀ᶠ t in 𝓝[>] (0:ℝ), Y.model.run t ∈ Y.inner := by
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht using hmo ⟨t, ht, rfl⟩
    rw [← hq] at h1
    obtain ⟨r, hr0, h⟩ := IGBlueprint.Lib.N78_2Host.halfDisk (M := I.modulus) (T := Y.inner) hε ht
      (mo.mono fun t h => hsub (hio h)) h1
    exact ⟨r, hr0, fun z hz hr' => hio (h z hz hr')⟩

theorem curve_points (A : Curve) {q : Sph} (hq : q ∈ A.trace) :
    q = A.start ∨ q = A.finish ∨ q ∈ A.openTrace := by
  obtain ⟨t, ht, rfl⟩ := hq
  rcases eq_or_lt_of_le ht.1 with h | h
  · exact Or.inl (by rw [← h]; rfl)
  rcases eq_or_lt_of_le ht.2 with h' | h'
  · exact Or.inr (Or.inl (by rw [h']; rfl))
  · exact Or.inr (Or.inr ⟨t, ⟨h, h'⟩, rfl⟩)

theorem deck_pt (k : ℤ) (w : ℂ) : atInfinity (deck k) (pt w) = pt (w + 2 * π * k * Complex.I) := by
  show pt (deck k w) = _
  congr 1
  simp only [deck, fullTurn]
  push_cast
  ring

theorem deck_back (k : ℤ) (x : Sph) : atInfinity (deck k) (atInfinity (deck (-k)) x) = x := by
  induction x using OnePoint.rec with
  | infty => rfl
  | coe w =>
    show atInfinity (deck k) (atInfinity (deck (-k)) (pt w)) = pt w
    rw [deck_pt, deck_pt]
    congr 1
    push_cast
    ring

theorem pair_disjoint (I : AnnularCut) (s : Bool) (Z Y : Ribbon)
    (hpair : matchPair I (if s then Y else Z) (if s then Z else Y)) (k : ℤ) :
    Disjoint Z.outer (atInfinity (deck k) '' Y.outer) := by
  obtain ⟨-, -, -, -, -, h, -⟩ := hpair
  cases s
  · exact h k
  · have h1 := h (-k)
    simp only [if_true] at h1
    rw [disjoint_left]
    rintro _ hz ⟨y, hy, rfl⟩
    refine disjoint_left.1 h1 hy ⟨_, hz, ?_⟩
    have := deck_back (-k) y
    rwa [neg_neg] at this

/-- The outer set of the moving ribbon meets no lift of the held path. -/
theorem outer_off (I : AnnularCut) (Z Y : Ribbon) (hY : Y.valid) (hZs : Z.outer ⊆ I.strip)
    (hZo : IsOpen Z.outer) {t : Bool} {σ : ℝ} {A : Curve} (hX : Held I.modulus σ A) (hA : lands I Y t A)
    (hdis : ∀ k : ℤ, Disjoint Z.outer (atInfinity (deck k) '' Y.outer)) (z : ℂ) (hz : pt z ∈ Z.outer)
    (k : ℤ) : pt z ∉ (A.map (atInfinity (deck k))).trace := by
  intro h
  rw [IGBlueprint.Lib.N30_2Trace.trace_map _ (deck_cont k)] at h
  obtain ⟨q, hq, e⟩ := h
  have zs : z.re ∈ Ioo 0 I.modulus := by
    obtain ⟨w, hw, ew⟩ := hZs hz
    exact OnePoint.coe_injective ew ▸ hw
  rcases curve_points A hq with h | h | h
  · rw [h, hX.start, deck_pt] at e
    have := congrArg Complex.re (OnePoint.coe_injective e)
    simp at this
    rw [← this] at zs
    exact lt_irrefl _ zs.1
  · obtain ⟨w, hw, ew⟩ := hX.finish
    rw [h, ← ew, deck_pt] at e
    have := congrArg Complex.re (OnePoint.coe_injective e)
    simp at this
    rw [← this, hw] at zs
    exact lt_irrefl _ zs.2
  · have cl : q ∈ closure Y.outer := by
      rcases hA.2.1 h with h | h
      · exact subset_closure (hY.2.1 h)
      · exact (hY.2.2.2.1 h).1
    have : pt z ∈ closure (atInfinity (deck k) '' Y.outer) :=
      e ▸ image_closure_subset_closure_image (deck_cont k) ⟨q, cl, rfl⟩
    obtain ⟨w, hw1, hw2⟩ := mem_closure_iff.1 this _ hZo hz
    exact (hdis k).le_bot ⟨hw1, hw2⟩

/-- The moving ribbon lies in the chamber and starts where the chamber is entered. -/
theorem moving_inside (I : AnnularCut) (p : PairParameters) (hI : I.marked) (hm : I.outer.matched p)
    (s : Bool) (Z Y : Ribbon) (hpair : matchPair I (if s then Y else Z) (if s then Z else Y)) (A : Curve)
    (hA : lands I Y (!s) A) {σ : ℝ} (hX : Held I.modulus σ A) (D : Chamber) (h0 : ℝ)
    (hh0 : h0 = (if s then (uc A 1).im else (uc A 1).im - 2 * π))
    (comp : ∀ W : Set ℂ, IsPreconnected W → W ⊆ {z : ℂ | z.re ∈ Ioo 0 I.modulus} →
        (∀ z ∈ W, ∀ k : ℤ, pt z ∉ (A.map (atInfinity (deck k))).trace) →
        (pt '' W ∩ D.U).Nonempty → pt '' W ⊆ D.U)
    (far : ∀ y ∈ Ioo h0 (h0 + 2 * π), pt ((I.modulus : ℂ) + y * Complex.I) ∈ closure D.U ∧
        ∃ r > 0, ∀ z ∈ ball ((I.modulus : ℂ) + y * Complex.I) r, z.re < I.modulus → pt z ∈ D.U)
    (only : pt (((if s then I.force else I.driver : ℝ) : ℂ) * Complex.I) ∈ closure D.U →
        D.enter = pt (((if s then I.force else I.driver : ℝ) : ℂ) * Complex.I)) :
    I.receive s ⊆ closure D.U ∧ Z.outer ⊆ D.U ∧ Z.entry = I.start s ∧ D.enter = Z.entry ∧
      Z.entry ∈ closure D.U ∧
      ∃ yZ ∈ Ioo h0 (h0 + 2 * π), Z.exit = pt ((I.modulus : ℂ) + yZ * Complex.I) := by
  have hM : 0 < I.modulus := hI.2.2.2.1
  have hmp := hpair
  obtain ⟨hBv, hCv, hBr, hCr, hstrip, -, -, hcross⟩ := hmp
  have hZv : Z.valid := by cases s <;> assumption
  have hYv : Y.valid := by cases s <;> assumption
  have hZs : Z.outer ⊆ I.strip := by
    cases s
    · exact fun z hz => hstrip (Or.inl hz)
    · exact fun z hz => hstrip (Or.inr hz)
  have hZv' := hZv
  obtain ⟨⟨⟨hu, hcont⟩, f0, f1⟩, hio, -, -, -, hms, hmf, hmo⟩ := hZv'
  obtain ⟨-, hVo, fbij, -, -⟩ := hu
  have hstart : Z.model.start = I.start s := by
    have h := (hcross.1.1 s).2.1
    cases s <;> exact h
  have hfin : Z.model.finish ∈ I.receive s := by
    cases s
    · exact hcross.2.1
    · exact hcross.2.2
  have one : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have Afin : A.finish = pt ((I.modulus : ℂ) + (uc A 1).im * Complex.I) := by
    show A.run 1 = _
    rw [hX.run one]
    congr 1
    have h1 := (hX.cross hM).one
    rw [← h1]
    exact (Complex.re_add_im _).symm
  have Arec : pt ((I.modulus : ℂ) + (uc A 1).im * Complex.I) ∈ I.receive (!s) := Afin ▸ hA.2.2.1
  have onedge : ∀ w ∈ I.receive s, ∃ y ∈ Ioo h0 (h0 + 2 * π), w = pt ((I.modulus : ℂ) + y * Complex.I) := by
    intro w hw
    obtain ⟨v, hv, ev⟩ := hw.1
    have e : (I.modulus : ℂ) + v.im * Complex.I = v := by
      rw [← (hv : v.re = I.modulus)]
      exact Complex.re_add_im v
    refine ⟨v.im, ?_, by rw [e, ev]⟩
    rw [hh0]
    exact receive_window I p hI hm s Arec (by rw [e, ev]; exact hw)
  have recD : I.receive s ⊆ closure D.U := by
    intro w hw
    obtain ⟨y, hy, rfl⟩ := onedge w hw
    exact (far y hy).1
  obtain ⟨yZ, hyZ, eZ⟩ := onedge _ hfin
  have Zopen : Z.outer ⊆ D.U := by
    obtain ⟨r, hr, disk⟩ := (far yZ hyZ).2
    have ht : Tendsto Z.model.run (𝓝[<] (1:ℝ)) (𝓝 (pt ((I.modulus : ℂ) + yZ * Complex.I))) := by
      have c := (IGBlueprint.Lib.N1_2.continuousOn_run Z.model) 1 one
      have e : Z.model.run 1 = pt ((I.modulus : ℂ) + yZ * Complex.I) := eZ
      rw [← e]
      exact c.mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsLT zero_lt_one))
    have nb : pt '' ball ((I.modulus : ℂ) + yZ * Complex.I) r ∈
        𝓝 (pt ((I.modulus : ℂ) + yZ * Complex.I)) :=
      (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball).mem_nhds ⟨_, mem_ball_self hr, rfl⟩
    have ev : ∀ᶠ t in 𝓝[<] (1:ℝ), Z.model.run t ∈ Z.outer ∩ D.U := by
      filter_upwards [ht nb, Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with t h1 h2
      have zo : Z.model.run t ∈ Z.outer := hio (hmo ⟨t, h2, rfl⟩)
      obtain ⟨z, hz, ez⟩ := h1
      refine ⟨zo, ?_⟩
      have zs : z.re ∈ Ioo 0 I.modulus := by
        obtain ⟨w, hw, ew⟩ := hZs (ez ▸ zo)
        exact OnePoint.coe_injective ew ▸ hw
      rw [← ez]
      exact disk z hz zs.2
    obtain ⟨t, ht1, ht2⟩ := ev.exists
    set W : Set ℂ := pt ⁻¹' Z.outer with hW
    have ZW : Z.outer = pt '' W := by
      refine (image_preimage_eq_of_subset fun v hv => ?_).symm
      obtain ⟨z, -, rfl⟩ := hZs hv
      exact mem_range_self z
    have Zc : IsPreconnected Z.outer := hVo.2.isPreconnected
    have Wc : IsPreconnected W := by
      have h : IsPreconnected (pt '' W) := ZW ▸ Zc
      exact (OnePoint.isOpenEmbedding_coe.isEmbedding.isInducing.isPreconnected_image).1 h
    have Ws : W ⊆ {z : ℂ | z.re ∈ Ioo 0 I.modulus} := by
      intro z hz
      obtain ⟨w, hw, ew⟩ := hZs hz
      exact OnePoint.coe_injective ew ▸ hw
    have off := outer_off I Z Y hYv hZs hVo.1 hX hA (pair_disjoint I s Z Y hpair)
    have := comp W Wc Ws (fun z hz k => off z hz k) ⟨_, ZW ▸ ht1, ht2⟩
    rwa [← ZW] at this
  have entry : Z.entry = I.start s := hms ▸ hstart
  have ecl : Z.entry ∈ closure D.U := by
    refine closure_mono Zopen ?_
    rw [← fbij.image_eq, ← f0]
    exact ((hcont _ IGBlueprint.Lib.N78_2Host.pt_zero_mem_closure_half).mono
      subset_closure).mem_closure_image IGBlueprint.Lib.N78_2Host.pt_zero_mem_closure_half
  have enter : D.enter = Z.entry := by
    rw [entry]
    exact only (by
      have := ecl
      rwa [entry] at this)
  exact ⟨recD, Zopen, entry, enter, ecl, yZ, hyZ, hmf ▸ eZ⟩

/-- A point of the left flank of the moving ribbon lies on no lift of the held path. -/
theorem base_off (I : AnnularCut) (hI : I.marked) (s : Bool) (Z Y : Ribbon)
    (hpair : matchPair I (if s then Y else Z) (if s then Z else Y)) {t : Bool} {σ : ℝ} {A : Curve}
    (hX : Held I.modulus σ A) (hA : lands I Y t A) (y : ℝ) (hy : pt ((y : ℂ) * Complex.I) ∈ Z.endFlanks)
    (k : ℤ) : pt ((y : ℂ) * Complex.I) ∉ (A.map (atInfinity (deck k))).trace := by
  intro h
  have hM : 0 < I.modulus := hI.2.2.2.1
  have hdis := pair_disjoint I s Z Y hpair k
  obtain ⟨hBv, hCv, hBr, hCr, hstrip, -, -, -⟩ := hpair
  have hZv : Z.valid := by cases s <;> assumption
  have hYv : Y.valid := by cases s <;> assumption
  have hZr : ribbonFull Z (I.base ∪ I.oneEdge) := by cases s <;> assumption
  have hYr : ribbonFull Y (I.base ∪ I.oneEdge) := by cases s <;> assumption
  have hZs : Z.outer ⊆ I.strip := by
    cases s
    · exact fun z hz => hstrip (Or.inl hz)
    · exact fun z hz => hstrip (Or.inr hz)
  have hYs : Y.outer ⊆ I.strip := by
    cases s
    · exact fun z hz => hstrip (Or.inr hz)
    · exact fun z hz => hstrip (Or.inl hz)
  rw [IGBlueprint.Lib.N30_2Trace.trace_map _ (deck_cont k)] at h
  obtain ⟨q, hq, e⟩ := h
  set z1 : ℂ := (y : ℂ) * Complex.I - 2 * π * k * Complex.I with hz1
  have qe : q = pt z1 := by
    have h := deck_back (-k) q
    rw [neg_neg] at h
    rw [← h, e, deck_pt]
    congr 1
    rw [hz1]
    push_cast
    ring
  have z1re : z1.re = 0 := by simp [hz1]
  have mem : pt z1 ∈ Y.endFlanks ∨ pt z1 = Y.entry := by
    rcases curve_points A hq with h | h | h
    · right
      rw [← qe, h, hA.1]
    · obtain ⟨w, hw, ew⟩ := hX.finish
      rw [h, ← ew] at qe
      have := congrArg Complex.re (OnePoint.coe_injective qe)
      rw [z1re, hw] at this
      exact absurd this hM.ne'
    · left
      rcases hA.2.1 h with h | h
      · obtain ⟨w, hw, ew⟩ := hYs (hYv.2.1 h)
        rw [qe] at ew
        have := OnePoint.coe_injective ew ▸ hw
        have h1 : (0:ℝ) < z1.re := this.1
        rw [z1re] at h1
        exact absurd h1 (lt_irrefl _)
      · exact qe ▸ h
  obtain ⟨r1, hr1, d1⟩ := flank_half I Y hYv hYr hYs z1 mem
  obtain ⟨r2, hr2, d2⟩ := flank_half I Z hZv hZr hZs ((y : ℂ) * Complex.I) (Or.inl hy)
  set a : ℝ := min (min r1 r2) I.modulus / 2 with ha
  have a0 : 0 < a := by
    have := lt_min (lt_min hr1 hr2) hM
    positivity
  have al : a < r1 ∧ a < r2 ∧ a < I.modulus := by
    have h0 := lt_min (lt_min hr1 hr2) hM
    have h1 : a < min (min r1 r2) I.modulus := half_lt_self h0
    exact ⟨h1.trans_le ((min_le_left _ _).trans (min_le_left _ _)),
      h1.trans_le ((min_le_left _ _).trans (min_le_right _ _)), h1.trans_le (min_le_right _ _)⟩
  have near : ∀ c : ℂ, dist (c + a) c = a := by
    intro c
    rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg a0.le]
  have re1 : ∀ c : ℂ, c.re = 0 → (c + a).re ∈ Ioo 0 I.modulus := by
    intro c hc
    have : (c + (a:ℂ)).re = a := by simp [hc]
    rw [this]
    exact ⟨a0, al.2.2⟩
  have m1 := d1 (z1 + a) (by rw [mem_ball, near]; exact al.1) (re1 _ z1re)
  have m2 := d2 ((y : ℂ) * Complex.I + a) (by rw [mem_ball, near]; exact al.2.1) (re1 _ (by simp))
  refine hdis.le_bot ⟨m2, _, m1, ?_⟩
  rw [deck_pt]
  congr 1
  rw [hz1]
  ring

end IGBlueprint.Root782

namespace IGBlueprint.Root782
open IGBlueprint IGBlueprint.AnnularCut MeasureTheory Set Filter Topology Metric
open IGBlueprint.Lib
open IGBlueprint.Lib.N77_4 (uc)
open IGBlueprint.Lib.N78_2Host (line)
open IGBlueprint.Lib.N78_LastChamber
open scoped Real

theorem two_ordered (a b l r : ℝ) (ha : a ≤ 0) (hb : 0 ≤ b) : (⟨[(a,l)],[(b,r)]⟩ : Word).ordered := by
  unfold Word.ordered
  refine ⟨fun i j _ => ?_, fun i => ?_, fun i j _ => ?_, fun j => ?_⟩
  · have e : i = j := by
      ext
      have hi : i.val < 1 := i.isLt
      have hj : j.val < 1 := j.isLt
      omega
    exact le_of_eq (by rw [e])
  · have e : i = ⟨0, Nat.zero_lt_one⟩ := by
      ext
      have hi : i.val < 1 := i.isLt
      show i.val = 0
      omega
    rw [e]
    exact ha
  · have e : i = j := by
      ext
      have hi : i.val < 1 := i.isLt
      have hj : j.val < 1 := j.isLt
      omega
    exact le_of_eq (by rw [e])
  · have e : j = ⟨0, Nat.zero_lt_one⟩ := by
      ext
      have hi : j.val < 1 := j.isLt
      show j.val = 0
      omega
    rw [e]
    exact hb

theorem two_cum (a b l r t : ℝ) (σ : Side) :
    (⟨[(a,l)],[(b,r)]⟩ : Word).cum σ t =
      match σ with
      | .left => if |a| ≤ t then l else 0
      | .right => if |b| ≤ t then r else 0 := by
  rw [N78_2Mark.cum_eq_sum]
  cases σ <;> simp [Word.atSide, Side.select]

theorem simple_between {c : Curve} (h : c.Simple) : c.between c.start c.finish = c := by
  have I0 : (0:ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  have I1 : (1:ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  have a : c.firstTime {c.start} = 0 := by
    refine le_antisymm (csInf_le ⟨0, ?_⟩ (mem_insert_of_mem _ ⟨I0, rfl⟩))
      (IGBlueprint.Lib.N2_9.firstTime_nonneg _ _)
    rintro t (rfl | ht)
    exacts [zero_le_one, ht.1.1]
  have b : c.firstTime {c.finish} = 1 := by
    refine le_antisymm (IGBlueprint.Lib.N2_9.firstTime_le_one _ _) (le_csInf (insert_nonempty _ _) ?_)
    rintro t (rfl | ⟨ht, hv⟩)
    · exact le_rfl
    · exact (h ht I1 hv).ge
  unfold Curve.between
  rw [a, b, N1_1.part_zero_one]

theorem held_pair (I : AnnularCut) (A X : Curve) (s : Bool) (h : I.crossing (if s then (A, X) else (X, A))) :
    Held I.modulus (if s then I.driver else I.force) A := by
  have o : I.ordered (if s then (A, X) else (X, A)) := h.1
  have poles : pole ∉ (if s then (A, X) else (X, A)).1.trace ∧
      pole ∉ (if s then (A, X) else (X, A)).2.trace :=
    IGBlueprint.Lib.N77_4.no_pole ⟨I.modulus, I.driver, I.force⟩ _ _
      ⟨(o.1 false).1, (o.1 false).2.1, (o.1 false).2.2.1, (o.1 false).2.2.2.1⟩
      ⟨(o.1 true).1, (o.1 true).2.1, (o.1 true).2.2.1, (o.1 true).2.2.2.1⟩
      (fun j => ⟨(o.2.2 j).1, (o.2.2 j).2.1⟩)
  cases s
  · obtain ⟨q1, q2, q3, q4, q5, -⟩ := o.1 true
    exact ⟨q1, q2, q3, q4, q5, poles.2⟩
  · obtain ⟨q1, q2, q3, q4, q5, -⟩ := o.1 false
    exact ⟨q1, q2, q3, q4, q5, poles.1⟩

/-- A chamber re-marked at another point of the far edge is again a chamber. -/
theorem remark_disk (I : AnnularCut) (A : Curve) (s : Bool) (D : Chamber) (hD : D ∈ I.disks A s)
    (q : Sph) (hq : q ∈ closure D.U) (hqU : q ∉ D.U) (hqe : q ∈ I.oneEdge) (hq0 : q ≠ D.enter)
    (hp : pole ∉ closure D.U) : (⟨D.U, D.enter, q⟩ : Chamber) ∈ I.disks A s := by
  have comp : IsComp (I.strip \ ((I.pieces A s).1.trace ∪ (I.pieces A s).2.trace)) D.U := hD.1
  have mk : D.marked := hD.2.1
  have gap : D.U ⊆ pt '' I.gap A s := hD.2.2.1
  have ent : D.enter ∈ (I.pieces A s).1.trace ∩ (I.pieces A s).2.trace := hD.2.2.2.1
  obtain ⟨f, ch⟩ := mk
  have new : ∃ g, StripChart g D.U D.enter q := by
    have img := N78_2Mark.chart_image ch
    rw [← img] at hq
    obtain ⟨z, hz, hfz⟩ := hq
    by_cases hzp : z = pole
    · have e : q = D.leave := by
        rw [← hfz, hzp]
        exact ch.1.2.2
      rw [e]
      exact ⟨f, ch⟩
    · have hzh : z ∉ half := fun h => hqU (hfz ▸ ch.1.1.1.2.2.1.1 h)
      rw [N78_2Host.closure_half_eq] at hz
      rcases hz with h | ⟨w, hw, rfl⟩
      · exact absurd h hzp
      have him : w.im = 0 := le_antisymm (le_of_not_gt fun h => hzh (N78_2Mark.mem_half'.2 h)) hw
      have ew : pt w = realPt w.re := by
        show pt w = pt (w.re : ℂ)
        congr 1
        exact Complex.ext rfl (by simp [him])
      rw [ew] at hfz
      have hx : w.re ≠ 0 := by
        intro h0
        apply hq0
        rw [← hfz, h0]
        exact ch.1.2.1
      have hU : pole ∉ D.U := fun h => hp (subset_closure h)
      refine ⟨f ∘ N78_2Mark.markH w.re hx, ?_⟩
      have := N78_2Mark.stripChart_remark ch hU w.re hx
      rwa [show f (pt (w.re : ℂ)) = q from hfz] at this
  exact ⟨comp, new, gap, ent, Or.inl hqe⟩

/-- The terminal word of a chamber whose far mark is on the outer edge. -/
theorem term_word (I : AnnularCut) (p : PairParameters) (hp : p.good) (hI : I.marked) (s : Bool) (A : Curve)
    (C : Chamber) (c : ℝ)
    (hmatch : ∀ a ∈ I.outer.receivers s, let x := a+fullTurn*I.outer.offsets s
      let u := x-fullTurn*(⌊x/fullTurn⌋ : ℤ)
      u ∈ Ioo 0 fullTurn → u ∉ I.outer.boundary.changes → I.outer.height p x + (if s then p.d else 0) = c)
    (ch : StripChart C.chart C.U C.enter C.leave) (hpole : pole ∉ closure C.U)
    (sub : C.U ⊆ N78_2Host.band I.modulus) (yZ : ℝ) (hex : C.leave = pt ((I.modulus:ℂ) + yZ*Complex.I))
    (half_disk : ∃ r > 0, ∀ z ∈ ball ((I.modulus : ℂ) + yZ * Complex.I) r, z.re < I.modulus → pt z ∈ C.U)
    (hent : C.enter = pt (((if s then I.force else I.driver : ℝ):ℂ)*Complex.I))
    (hup : ∀ x t : ℝ, C.chart (realPt x) ∈ I.oneEdge → 1 ≤ t → C.chart (realPt (t*x)) ∈ I.oneEdge)
    (vready : (word p s I A C).ready)
    (hrec : ∃ O : Set Sph, IsOpen O ∧ I.receive s = O ∩ line I.modulus) :
    ∃ w : Word, terminalWord p s I A C w ∧ ∀ (σ : Side) (t : ℝ), 0 ≤ t →
      C.chart (realPt (σ.sign*t)) ∈ I.receive s → w.cum σ t = recSum p c σ := by
  classical
  have hM : 0 < I.modulus := hI.2.2.2.1
  have hlam : lam p.q = π / Real.sqrt p.q := by
    unfold lam InteractingSLE.sleLambda
    rfl
  have hlam0 : 0 < lam p.q := by
    rw [hlam]
    exact div_pos Real.pi_pos (Real.sqrt_pos.2 hp.1.1)
  have ent0 : C.enter ∉ line I.modulus := by
    rw [hent]
    rintro ⟨w, hw, h⟩
    have e := OnePoint.coe_injective h
    have hw' : w.re = I.modulus := hw
    rw [e] at hw'
    simp at hw'
    exact hM.ne hw'
  have ev : ∀ σ : Side, ∀ᶠ r in atTop, C.chart (realPt (σ.sign*r)) ∈ line I.modulus := fun σ =>
    N78_2Mark.eventually_far ch sub hex (by simp) half_disk σ
  have thr : ∀ σ : Side, ∃ T > 0, ∀ r, 0 ≤ r → (C.chart (realPt (σ.sign*r)) ∈ line I.modulus ↔ T ≤ r) :=
    fun σ => N78_2Mark.far_threshold ch hpole ent0 σ hup (ev σ)
  choose T hT0 hT using thr
  obtain ⟨cont, mono, per, er⟩ := edge_facts I hI
  have hbv : ∀ x x', x ≤ x' → (∀ a ∈ I.outer.boundary.changes, a ∉ Ioc x x') →
      I.outer.boundary.value x' = I.outer.boundary.value x := by
    intro x x' hxx h
    show (I.outer.jumps.map fun m => if m.1 ≤ x' then m.2 else 0).sum =
      (I.outer.jumps.map fun m => if m.1 ≤ x then m.2 else 0).sum
    refine congrArg List.sum (List.map_congr_left fun m hm => ?_)
    have mem : m.1 ∈ I.outer.boundary.changes := List.mem_toFinset.2 (List.mem_map_of_mem hm)
    by_cases h1 : m.1 ≤ x
    · rw [if_pos h1, if_pos (h1.trans hxx)]
    · rw [if_neg h1, if_neg fun h2 => h _ mem ⟨not_le.1 h1, h2⟩]
  have hC0 : (0:ℝ) ∈ I.rightBank.changes := Finset.mem_insert_self _ _
  have hC : ∀ t ∈ Ico (0:ℝ) (2*π), I.edgeAngle t ∈ I.outer.boundary.changes → t ∈ I.rightBank.changes := by
    intro t ht hb
    refine Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨I.edgeAngle t, hb, ?_⟩)
    have h : ∃ y, y ∈ Ico 0 fullTurn ∧ I.edgeAngle y = I.edgeAngle t := ⟨t, ht, rfl⟩
    exact mono.injective (Classical.epsilon_spec h).2
  have bank := N78_2Sits.bank_facts cont mono I.outer.boundary.changes I.outer.boundary.value hbv
    I.rightBank.changes hC0 hC
  set Ch : Set ℝ := {u | u - 2*π*(⌊u/(2*π)⌋ : ℤ) ∈ I.rightBank.changes} with hCh
  have fin : ∀ R, (Ch ∩ Icc (-R) R).Finite := bank.1
  have step : ∀ y y', (∀ z ∈ uIcc y y', z ∉ Ch) → ⌊y'/(2*π)⌋ = ⌊y/(2*π)⌋ ∧
      I.outer.boundary.value (I.edgeAngle (y' - 2*π*(⌊y'/(2*π)⌋ : ℤ))) =
        I.outer.boundary.value (I.edgeAngle (y - 2*π*(⌊y/(2*π)⌋ : ℤ))) := bank.2.1
  have ins : ∀ u ∉ Ch, u - 2*π*(⌊u/(2*π)⌋ : ℤ) ∈ Ioo 0 (2*π) := bank.2.2
  have rh : ∀ u ∉ Ch, I.rightHeight p u =
      I.outer.boundary.value (I.edgeAngle (u - 2*π*(⌊u/(2*π)⌋ : ℤ))) - (⌊u/(2*π)⌋ : ℤ)*p.r := by
    intro u hu
    have h : u - fullTurn*(⌊u/fullTurn⌋ : ℤ) ∈ Ioo 0 fullTurn := ins u hu
    show (if u - fullTurn*(⌊u/fullTurn⌋ : ℤ) ∈ Ioo 0 fullTurn then
      I.outer.boundary.value (I.edgeAngle (u - fullTurn*(⌊u/fullTurn⌋ : ℤ))) else 0) - _ = _
    rw [if_pos h]
    rfl
  set F : Side → ℝ → ℝ := fun σ u => σ.sign*(I.rightHeight p u + (if s then p.d else 0) -
      chi p.q*(if σ = .right then π/2 else -(3*π/2)))/lam p.q - 1 with hFdef
  have hF : ∀ σ y y', (∀ z ∈ uIcc y y', z ∉ Ch) → F σ y' = F σ y := by
    intro σ y y' h
    have q := step y y' h
    have e : I.rightHeight p y' = I.rightHeight p y := by
      rw [rh y (h y left_mem_uIcc), rh y' (h y' right_mem_uIcc), q.2, q.1]
    simp only [hFdef, e]
  obtain ⟨w, wr, wnear, wfar⟩ := N78_2Mark.exists_farWord ch hpole Ch fin F hF T hT0 hT _ vready
  have hrecv : ∀ σ u, u ∉ Ch → pt ((I.modulus:ℂ) + u*Complex.I) ∈ I.receive s → F σ u = recSum p c σ := by
    intro σ u hu hm
    set n : ℤ := ⌊u/(2*π)⌋ with hn
    set v0 := u - 2*π*(n:ℤ) with hv0
    have v0m : v0 ∈ Ioo 0 (2*π) := ins u hu
    have ev0 := er v0 v0m
    have eu : I.edgeAngle u = I.edgeAngle v0 + (n:ℝ)*(2*π) := by
      rw [← per v0 n]
      congr 1
      rw [hv0]
      ring
    have val : (value (pt ((I.modulus : ℂ) + u * Complex.I))).im = u := by
      show ((I.modulus : ℂ) + u * Complex.I).im = u
      simp
    have ha : I.edgeAngle u - fullTurn*I.outer.offsets s ∈ I.outer.receivers s := by
      have q := hm.2
      rwa [val] at q
    have hx : I.edgeAngle u - fullTurn*I.outer.offsets s + fullTurn*I.outer.offsets s = I.edgeAngle u := by ring
    have fl : ⌊I.edgeAngle u/fullTurn⌋ = n := by
      rw [Int.floor_eq_iff]
      have h2 : (0:ℝ) < 2*π := by positivity
      show (n:ℝ) ≤ I.edgeAngle u/(2*π) ∧ I.edgeAngle u/(2*π) < n+1
      rw [le_div_iff₀ h2, div_lt_iff₀ h2, eu]
      constructor
      · linarith [ev0.1]
      · linarith [ev0.2]
    have red : I.edgeAngle u - fullTurn*(n:ℤ) = I.edgeAngle v0 := by
      show I.edgeAngle u - 2*π*(n:ℤ) = _
      rw [eu]
      ring
    have q := hmatch _ ha
    simp only [hx, fl] at q
    rw [red] at q
    have q2 := q ev0 (fun h => hu (hC v0 ⟨v0m.1.le, v0m.2⟩ h))
    have hh : I.outer.height p (I.edgeAngle u) = I.rightHeight p u := by
      rw [rh u hu]
      show I.outer.boundary.value (I.edgeAngle u - fullTurn*(⌊I.edgeAngle u/fullTurn⌋ : ℤ)) -
        (⌊I.edgeAngle u/fullTurn⌋ : ℤ)*p.r = _
      rw [fl, red]
    rw [hh] at q2
    have e2 : F σ u = σ.sign*(c - chi p.q*(if σ = .right then π/2 else -(3*π/2)))/lam p.q - 1 := by
      simp only [hFdef, q2]
    rw [e2]
    cases σ
    · simp only [recSum, Side.sign, reduceCtorEq, if_false]
      ring
    · simp only [recSum, Side.sign, if_true]
      ring
  have recval : ∀ (σ : Side) (t : ℝ), 0 ≤ t → C.chart (realPt (σ.sign*t)) ∈ I.receive s →
      w.cum σ t = recSum p c σ := fun σ t ht h =>
    N78_2Sits.far_value ch hrec ent0 Ch fin F (recSum p c) w hup wfar hrecv σ t ht h
  refine ⟨w, ⟨wr, fun σ r hr h => wnear σ r hr h, ?_⟩, recval⟩
  intro x hx y hxy hy
  have x0 : x ≠ 0 := by
    rintro rfl
    exact hx (by simp [Word.breaks])
  have yCh : y ∉ Ch := hy
  rw [N78_2Mark.heights_eq_cum wr.1 p.q hx]
  have key : ∀ σ : Side, σ.sign*(σ.sign*x) = x → 0 ≤ σ.sign*x → w.cum σ (σ.sign*x) = F σ y := by
    intro σ e h0
    refine wfar σ (σ.sign*x) y h0 ?_ yCh
    rw [e]
    exact hxy
  rcases lt_or_gt_of_ne x0 with h | h
  · have k := key .left (by simp [Side.sign]) (by simp [Side.sign]; exact h.le)
    have e : Side.sign .left * x = -x := by simp [Side.sign]
    rw [e] at k
    rw [if_pos h, if_neg (not_lt.2 h.le), k, ← hlam]
    simp only [hFdef, Side.sign, reduceCtorEq, if_false]
    field_simp
    ring
  · have k := key .right (by simp [Side.sign]) (by simp [Side.sign]; exact h.le)
    have e : Side.sign .right * x = x := by simp [Side.sign]
    rw [e] at k
    rw [if_neg (not_lt.2 h.le), if_pos h, k, ← hlam]
    simp only [hFdef, Side.sign, if_true]
    field_simp
    ring

theorem ordered_no_pole (I : AnnularCut) (P : DirectedPair) (o : I.ordered P) :
    pole ∉ P.1.trace ∧ pole ∉ P.2.trace :=
  IGBlueprint.Lib.N77_4.no_pole ⟨I.modulus, I.driver, I.force⟩ _ _
    ⟨(o.1 false).1, (o.1 false).2.1, (o.1 false).2.2.1, (o.1 false).2.2.2.1⟩
    ⟨(o.1 true).1, (o.1 true).2.1, (o.1 true).2.2.1, (o.1 true).2.2.2.1⟩
    (fun j => ⟨(o.2.2 j).1, (o.2.2 j).2.1⟩)

/-- The kernel on the landing event is the stopped chord of one terminal word in one chart. -/
theorem kernel_read (I : AnnularCut) (p : PairParameters) (hp : p.good) (hI : I.marked) (hs : I.separated)
    (hm : I.outer.matched p) (s : Bool) (Z Y : Ribbon)
    (hpair : matchPair I (if s then Y else Z) (if s then Z else Y)) (htrim : Trim I s Z)
    (c : ℝ) (hc : c = π*chi p.q/2-lam p.q ∨ c = lam p.q-3*π*chi p.q/2)
    (hmatch : ∀ a ∈ I.outer.receivers s, let x := a+fullTurn*I.outer.offsets s
      let u := x-fullTurn*(⌊x/fullTurn⌋ : ℤ)
      u ∈ Ioo 0 fullTurn → u ∉ I.outer.boundary.changes → I.outer.height p x + (if s then p.d else 0) = c)
    (W : Word) (hWc : ∀ (e : Side) (r : ℝ), 0 ≤ r →
      (Z.chart (realPt (e.sign*r)) ∈ line 0 →
        W.cum e r = if s then (match e with | .left => p.left | .right => p.right) else 0) ∧
      (Z.chart (realPt (e.sign*r)) ∈ I.receive s → W.cum e r = recSum p c e))
    (G : Region) (f : SphereMap) (v : Word) (hside : Side773 I p.q s Z W G f v)
    (A : Curve) (J : Measure Curve) (hA : lands I Y (!s) A) (hk : I.crossingKernel p A s J) :
    ∃ G f v, Side773 I p.q s Z W G f v ∧
      Equivalent (J.restrict {X | lands I Z s X}) (Z.stopped (closure I.oneEdge) (I.receive s) f p.q v) := by
  classical
  obtain ⟨hZv, hZe, -, hWr, -, -, -, hland, hatTop, -⟩ := hside
  obtain ⟨ν, hν, -, ⟨D, hD, hDe, w0, hw0, hgiven⟩, -, hord, hpos, hJ⟩ := hk
  obtain ⟨X, hXE⟩ := nonempty_of_measure_ne_zero hpos.ne'
  have h : I.crossing (if s then (A, X) else (X, A)) := hXE.2
  have hM : 0 < I.modulus := hI.2.2.2.1
  obtain ⟨h0, hh0, sub, comp, far, entcl, only, rest⟩ := chamber_pocket I hI hs A X s h D hD hDe
  have hX := held_pair I A X s h
  obtain ⟨recD, Zsub, Zentry, Denter, entcl2, yZ, hyZ, Zexit⟩ :=
    moving_inside I p hI hm s Z Y hpair A hA hX D h0 hh0 comp far only
  have Dfacts := chamber_facts I hI hs A X s h D hD hDe
  have hpole : pole ∉ closure D.U := Dfacts.2.2.2
  have enter_start : D.enter = I.start s := Denter.trans Zentry
  have eq_entry : D.enter = pt (((if s then I.force else I.driver : ℝ):ℂ)*Complex.I) := enter_start
  have on_far : ∀ y : ℝ, pt ((I.modulus:ℂ) + y*Complex.I) ∈ I.oneEdge := fun y => ⟨_, by simp, rfl⟩
  have offU : ∀ q ∈ I.oneEdge, q ∉ D.U := by
    rintro q ⟨w, hw, rfl⟩ h
    obtain ⟨z, hz, e⟩ := sub h
    rw [OnePoint.coe_injective e] at hz
    have e1 : w.re = I.modulus := hw
    have e2 : w.re < I.modulus := (show w.re ∈ Ioo 0 I.modulus from hz).2
    linarith
  have on_base : ∀ y : ℝ, pt ((y:ℂ)*Complex.I) ∉ D.U := by
    intro y h
    obtain ⟨z, hz, e⟩ := sub h
    rw [OnePoint.coe_injective e] at hz
    have e2 : 0 < ((y:ℂ)*Complex.I).re := (show ((y:ℂ)*Complex.I).re ∈ Ioo 0 I.modulus from hz).1
    simp at e2
  have entry_ne : ∀ q ∈ I.oneEdge, q ≠ D.enter := by
    rintro q ⟨w, hw, rfl⟩ h
    rw [eq_entry] at h
    have e := OnePoint.coe_injective h
    have e1 : w.re = I.modulus := hw
    rw [e] at e1
    simp at e1
    exact hM.ne e1
  have exit_far : Z.exit ∈ I.oneEdge := Zexit ▸ on_far yZ
  have exit_cl : Z.exit ∈ closure D.U := by
    rw [Zexit]
    exact (far yZ hyZ).1
  obtain ⟨D', hD', eU, een, elv⟩ : ∃ D' : Chamber, D' ∈ I.disks A s ∧ D'.U = D.U ∧ D'.enter = D.enter ∧
      D'.leave = Z.exit :=
    ⟨_, remark_disk I A s D hD Z.exit exit_cl (offU _ exit_far) exit_far (entry_ne _ exit_far) hpole,
      rfl, rfl, rfl⟩
  have hD'e : (closure D'.U ∩ I.oneEdge).Nonempty := by
    rw [eU]
    exact hDe
  have D'facts := chamber_facts I hI hs A X s h D' hD' hD'e
  have ch' : StripChart D'.chart D'.U D'.enter D'.leave := Classical.epsilon_spec hD'.2.1
  have hpole' : pole ∉ closure D'.U := by
    rw [eU]
    exact hpole
  have sub' : D'.U ⊆ N78_2Host.band I.modulus := by
    rw [eU]
    exact sub
  have hl : -2 < p.left := by
    have hlam : 0 < lam p.q := by
      have h : lam p.q = π / Real.sqrt p.q := by
        unfold lam InteractingSLE.sleLambda
        rfl
      rw [h]
      exact div_pos Real.pi_pos (Real.sqrt_pos.2 hp.1.1)
    have h : 0 < (p.r - p.d) / lam p.q := div_pos (sub_pos.2 hp.2.2) hlam
    show -2 < (p.r - p.d) / lam p.q - 2
    linarith
  have hr : -2 < p.right := by
    have hlam : 0 < lam p.q := by
      have h : lam p.q = π / Real.sqrt p.q := by
        unfold lam InteractingSLE.sleLambda
        rfl
      rw [h]
      exact div_pos Real.pi_pos (Real.sqrt_pos.2 hp.1.1)
    have h : 0 < p.d / lam p.q := div_pos hp.2.1 hlam
    show -2 < p.d / lam p.q - 2
    linarith
  have marks : s = false → ∃ x : Side → ℝ,
      word p s I A D' = ⟨[(x .left,p.right)],[(x .right,p.left)]⟩ ∧
      ∀ σ : Side, x σ ≠ 0 ∧ 0 ≤ σ.sign*x σ ∧ D'.chart (realPt (x σ)) = pt ((I.nearestBase A σ : ℂ)*Complex.I) := by
    intro hsf
    have hen : D'.enter = I.start false := by rw [een, enter_start, hsf]
    have ex := D'facts.2.2.1 hsf hen
    choose x hx0 hx using ex
    have nd : ∀ σ : Side, I.nearestBase A σ ≠ I.driver := by
      intro σ
      have r := rest hsf
      cases σ
      · exact r.2.1.ne'
      · exact r.1.ne
    have x0 : ∀ σ : Side, x σ ≠ 0 := by
      intro σ h
      apply nd σ
      have q := hx σ
      rw [h] at q
      have e0 : D'.chart (realPt 0) = D'.enter := by
        show D'.chart (pt ((0:ℝ):ℂ)) = _
        rw [Complex.ofReal_zero]
        exact ch'.1.2.1
      rw [e0, hen] at q
      have := congrArg Complex.im (OnePoint.coe_injective q)
      simp at this
      exact this.symm
    refine ⟨x, ?_, fun σ => ⟨x0 σ, hx0 σ, hx σ⟩⟩
    have val : ∀ σ : Side,
        (value (InverseOn D'.chart (closure half) (pt ((I.nearestBase A σ:ℂ)*Complex.I)))).re = x σ := by
      intro σ
      have ex : ∃ z, z ∈ closure half ∧ D'.chart z = pt ((I.nearestBase A σ:ℂ)*Complex.I) :=
        ⟨_, N78_2Mark.realPt_mem_closure _, hx σ⟩
      have q := Classical.epsilon_spec ex
      have e : InverseOn D'.chart (closure half) (pt ((I.nearestBase A σ:ℂ)*Complex.I)) = realPt (x σ) :=
        ch'.2 q.1 (N78_2Mark.realPt_mem_closure _) (q.2.trans (hx σ).symm)
      rw [e]
      rfl
    unfold AnnularCut.word
    simp only [hsf, Bool.false_eq_true, if_false, if_pos hen, val]
  have same : s = true → word p s I A D' = ⟨[(0,p.left)],[(0,p.right)]⟩ := by
    intro hst
    unfold AnnularCut.word
    simp only [hst, if_true]
    rfl
  have vready : (word p s I A D').ready := by
    rcases Bool.eq_false_or_eq_true s with hst | hsf
    · rw [same hst]
      refine N78_2Mark.ready_of (two_ordered 0 0 _ _ le_rfl le_rfl) fun σ => ?_
      rw [two_cum]
      cases σ <;> simp [hl, hr]
    · obtain ⟨x, e, hx⟩ := marks hsf
      rw [e]
      have xl : x .left ≤ 0 := by
        have := (hx .left).2.1
        simp [Side.sign] at this
        exact this
      have xr : 0 ≤ x .right := by
        have := (hx .right).2.1
        simpa [Side.sign] using this
      refine N78_2Mark.ready_of (two_ordered _ _ _ _ xl xr) fun σ => ?_
      rw [two_cum]
      cases σ <;> simp [(hx .left).1, (hx .right).1]
  have hrec : ∃ O : Set Sph, IsOpen O ∧ I.receive s = O ∩ line I.modulus := by
    have e : I.receive s = N78_2Chamber1.angleSet I.modulus I.edgeAngle
        (fullTurn * I.outer.offsets s) (I.outer.receiverEnds s).1 (I.outer.receiverEnds s).2 := by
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
    rw [e]
    exact N78_2Chamber1.angleSet_relOpen _ (edge_facts I hI).1 _ _ _
  obtain ⟨w', hw', recval⟩ := term_word I p hp hI s A D' c hmatch ch' hpole' sub' yZ (elv.trans Zexit)
    (by rw [eU]; exact (far yZ hyZ).2) (een.trans eq_entry) D'facts.2.1 vready hrec
  have B_ok : ∀ B : Curve, I.ordered (if s then (A, B) else (B, A)) → B.Simple ∧ B.start = I.start s := by
    intro B hB
    cases s
    · obtain ⟨q1, q2, -⟩ := hB.1 false
      exact ⟨q1, q2⟩
    · obtain ⟨q1, q2, -⟩ := hB.1 true
      exact ⟨q1, q2⟩
  have law : ν = (inChart D'.chart (chordal p.q w')).map (fun B => B.through I.oneEdge) := by
    have e1 : ν = (inChart D.chart (chordal p.q w0)).map (fun B => B.through I.oneEdge) := by
      refine law_of_given_start ν _ D.enter ?_ hgiven
      filter_upwards [hord] with B hB
      exact ⟨(B_ok B hB).1, (B_ok B hB).2.trans enter_start.symm⟩
    rw [e1]
    exact word_law I p hp hI hs hm A X s h D D' hD hD' hDe hD'e w0 w' hw0 hw' eU.symm een.symm Dfacts D'facts
  have maps : MapsTo D'.chart (closure half) (closure D'.U) := fun z hz => by
    rw [← N78_2Mark.chart_image ch']
    exact mem_image_of_mem _ hz
  have law2 : ν = (inChart D'.chart (chordal p.q w')).map (fun B => B.through (closure I.oneEdge)) := by
    rw [law]
    refine Measure.map_congr ?_
    have ord : ordinary p.q := ⟨hp.1.1, hp.1.2.le⟩
    have tr := N17_2Big.ae_trace_in ch'.1.1.2 isClosed_closure maps (N11_3Fin.ae_trace_half ord hw'.1)
    filter_upwards [tr] with B hB
    exact N78_2Mark.through_far fun h => hpole' (hB h)
  have ch'' : StripChart D'.chart D'.U Z.entry Z.exit := by
    have q := ch'
    rwa [een.trans Denter, elv] at q
  have hZr : ribbonFull Z (I.base ∪ I.oneEdge) := by
    obtain ⟨-, -, hBr, hCr, -⟩ := hpair
    cases s <;> assumption
  have hflank : Z.endFlanks ⊆ line 0 ∪ line I.modulus := fun q hq => (htrim hq).imp id fun h => h.1
  obtain ⟨sit, acc⟩ := N78_2Sits.sits_host Z hZv ch'' (by rw [eU]; exact Zsub) sub' hflank hZr.2.2
  have disj : Disjoint (closure I.oneEdge) D'.U := by
    have open_U : IsOpen D'.U := ch'.1.1.1.2.1.1
    have d : Disjoint I.oneEdge D'.U := disjoint_left.2 fun q hq h => offU q hq (eU ▸ h)
    exact d.closure_left open_U
  have front := N78_2Sits.receiver_frontier hrec sub' (by rw [eU]; exact recD)
  have hcrit : crit p.q < -2 := by
    unfold crit
    linarith [hp.1.2]
  have flank : ∀ (σ : Side) (r t : ℝ), 0 ≤ r → 0 ≤ t → Z.chart (realPt (σ.sign * r)) ∈ Z.endFlanks →
      Z.access D'.chart (realPt (σ.sign * r)) (realPt (σ.sign * t)) →
        crit p.q < W.cum σ r ∧ W.cum σ r = w'.cum σ t := by
    intro σ r t hr0 ht0 hfl hacc
    obtain ⟨ht, heq⟩ := acc _ (N78_2Mark.realPt_mem_closure _) _ hfl hacc
    rcases htrim hfl with hb | hrc
    swap
    · have a := (hWc σ r hr0).2 hrc
      have b := recval σ t ht0 (by rw [heq]; exact hrc)
      rw [a, b]
      refine ⟨?_, rfl⟩
      have q := N78_2Chamber1.matched_sums hp.1 hc
      cases σ
      · exact q.2
      · exact q.1
    have a := (hWc σ r hr0).1 hb
    have nf : D'.chart (realPt (σ.sign * t)) ∉ I.oneEdge := by
      rw [heq]
      intro h
      obtain ⟨z, hz, e⟩ := hb
      obtain ⟨z', hz', e'⟩ := h
      have e3 := OnePoint.coe_injective (e'.trans e.symm)
      have e1 : z'.re = I.modulus := hz'
      have e2 : z.re = 0 := hz
      rw [e3, e2] at e1
      exact hM.ne e1
    have b := hw'.2.1 σ t ht0 nf
    rw [a, b]
    rcases Bool.eq_false_or_eq_true s with hst | hsf
    · rw [same hst, two_cum]
      cases σ
      · simp only [hst, if_true, abs_zero, if_pos ht0, and_true]
        linarith
      · simp only [hst, if_true, abs_zero, if_pos ht0, and_true]
        linarith
    have zero : (word p s I A D').cum σ t = 0 := by
      obtain ⟨x, evw, hx⟩ := marks hsf
      rw [evw, two_cum]
      suffices hlt : t < |x σ| by
        cases σ <;> simp [not_le.2 hlt]
      obtain ⟨w, hw, ew⟩ := hb
      obtain ⟨y, eiy⟩ : ∃ y : ℝ, Z.chart (realPt (σ.sign * r)) = pt ((y:ℂ)*Complex.I) := by
        refine ⟨w.im, ?_⟩
        rw [← ew]
        have e2 : w.re = 0 := hw
        congr 1
        exact Complex.ext (by simp [e2]) (by simp)
      have en : D'.enter = pt ((I.driver:ℂ)*Complex.I) := by
        rw [een, enter_start, hsf]
        rfl
      have e0 : D'.chart (pt 0) = D'.enter := ch'.1.2.1
      by_cases hy0 : y = I.driver
      · have e1 : realPt (σ.sign * t) = pt 0 :=
          ch'.2 ht N78_2Host.pt_zero_mem_closure_half (by rw [heq, eiy, hy0, e0, en])
        have e2 : ((σ.sign * t : ℝ) : ℂ) = 0 := OnePoint.coe_injective e1
        have e3 : σ.sign * t = 0 := by exact_mod_cast e2
        have t0 : t = 0 := by
          cases σ <;> simp [Side.sign] at e3 <;> exact e3
        rw [t0]
        exact abs_pos.2 (hx σ).1
      have r' := rest hsf
      have dcl : pt ((I.driver:ℂ)*Complex.I) ∈ closure D.U := by
        have q := entcl2
        rw [Zentry, hsf] at q
        exact q
      have seg := r'.2.2.2.2.1 dcl
      have iycl : pt ((y:ℂ)*Complex.I) ∈ closure D.U := by
        rw [← eiy, ← heq, ← eU]
        exact maps ht
      have yint : y ∈ Ioo (I.nearestBase A .right) (I.nearestBase A .left) :=
        r'.2.2.2.2.2 y iycl (base_off I hI s Z Y hpair hX hA y (eiy ▸ hfl))
      have dint : I.driver ∈ Icc (I.nearestBase A .right) (I.nearestBase A .left) := ⟨r'.1.le, r'.2.1.le⟩
      have common : ∀ σ' : Side,
          I.nearestBase A σ' ∈ Icc (I.nearestBase A .right) (I.nearestBase A .left) →
          I.nearestBase A σ' ≠ I.driver → y ≠ I.nearestBase A σ' →
          (∃ τ ∈ Icc (0:ℝ) 1, y = I.driver + τ*(I.nearestBase A σ' - I.driver)) → t < |x σ'| ∧ σ = σ' := by
        intro σ' nin nne yne ⟨τ, hτ, yτ⟩
        set n := I.nearestBase A σ' with hn
        set φ : ℝ → Sph := fun τ => pt (((I.driver + τ*(n - I.driver) : ℝ):ℂ)*Complex.I) with hφ
        have φc : ContinuousOn φ (Icc 0 1) := (OnePoint.continuous_coe.comp (by fun_prop)).continuousOn
        have φi : InjOn φ (Icc 0 1) := by
          intro a _ b _ h
          have q := congrArg Complex.im (OnePoint.coe_injective h)
          simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_im, Complex.I_re,
            mul_one, mul_zero, add_zero] at q
          exact mul_right_cancel₀ (sub_ne_zero.2 nne) (add_left_cancel q)
        have h0' : φ 0 = D'.enter := by
          rw [en]
          show pt (((I.driver + 0*(n - I.driver) : ℝ):ℂ)*Complex.I) = _
          rw [zero_mul, add_zero]
        have h1' : φ 1 = D'.chart (realPt (x σ')) := by
          rw [(hx σ').2.2]
          show pt (((I.driver + 1*(n - I.driver) : ℝ):ℂ)*Complex.I) = _
          rw [one_mul, add_sub_cancel]
        have mem : ∀ τ ∈ Icc (0:ℝ) 1, φ τ ∈ closure D'.U ∧ φ τ ∉ D'.U := by
          intro τ hτ
          rw [eU]
          exact ⟨seg _ ((convex_Icc _ _).add_smul_sub_mem dint nin hτ), on_base _⟩
        have hb' : ∀ τ ∈ Icc (0:ℝ) 1, φ τ ≠ D'.leave := by
          intro τ _ h
          rw [elv, Zexit] at h
          have q := congrArg Complex.re (OnePoint.coe_injective h)
          simp at q
          exact hM.ne q
        have inimg : D'.chart (realPt (σ.sign * t)) ∈ φ '' Icc 0 1 := by
          refine ⟨τ, hτ, ?_⟩
          rw [heq, eiy, yτ]
        obtain ⟨τ', hτ', eτ⟩ := N78_2Mark.preimage_arc ch' φ φc φi h0' h1' mem hb' ht inimg
        have e1' : ((σ.sign * t : ℝ) : ℂ) = (τ' : ℂ) := OnePoint.coe_injective eτ
        have e1 : σ.sign * t = τ' := Complex.ofReal_injective e1'
        rw [← e1] at hτ'
        have tpos : 0 < t := by
          refine lt_of_le_of_ne ht0 fun h => hy0 ?_
          have q : D'.chart (realPt (σ.sign * t)) = D'.enter := by
            rw [← h, mul_zero]
            show D'.chart (pt ((0:ℝ):ℂ)) = _
            rw [Complex.ofReal_zero]
            exact e0
          rw [heq, eiy, en] at q
          have := congrArg Complex.im (OnePoint.coe_injective q)
          simpa using this
        have sx := (hx σ').2.1
        have hs2 : σ'.sign * x σ' = |x σ'| := by
          cases σ'
          · simp only [Side.sign] at sx ⊢
            rw [abs_of_nonpos (by linarith)]
            ring
          · simp only [Side.sign] at sx ⊢
            rw [abs_of_nonneg (by linarith), one_mul]
        have key : σ = σ' ∧ t ≤ |x σ'| := by
          rw [← hs2]
          rcases mem_uIcc.1 hτ' with ⟨a, b⟩ | ⟨a, b⟩ <;> cases σ <;> cases σ' <;>
            simp only [Side.sign] at a b sx ⊢ <;>
            first
              | exact ⟨rfl, by linarith⟩
              | exact ⟨trivial, by linarith⟩
              | linarith
              | (exfalso; linarith)
        refine ⟨lt_of_le_of_ne key.2 fun h => yne ?_, key.1⟩
        have e2 : σ.sign * t = x σ' := by
          rw [key.1, h, ← hs2]
          cases σ' <;> simp [Side.sign]
        have q := heq
        rw [e2, (hx σ').2.2, eiy] at q
        have := congrArg Complex.im (OnePoint.coe_injective q)
        simp at this
        exact this.symm
      have uv : I.nearestBase A .right ≤ I.nearestBase A .left := r'.1.le.trans r'.2.1.le
      rcases lt_or_gt_of_ne hy0 with hlt | hgt
      · have nne : I.nearestBase A .right - I.driver < 0 := by linarith [r'.1]
        obtain ⟨k1, k2⟩ := common .right ⟨le_rfl, uv⟩ r'.1.ne yint.1.ne'
          ⟨(y - I.driver)/(I.nearestBase A .right - I.driver),
            ⟨div_nonneg_of_nonpos (by linarith) nne.le,
              (div_le_one_of_neg nne).2 (by linarith [yint.1])⟩,
            by rw [div_mul_cancel₀ _ nne.ne]; ring⟩
        rw [k2]
        exact k1
      · have nne : 0 < I.nearestBase A .left - I.driver := by linarith [r'.2.1]
        obtain ⟨k1, k2⟩ := common .left ⟨uv, le_rfl⟩ r'.2.1.ne' yint.2.ne
          ⟨(y - I.driver)/(I.nearestBase A .left - I.driver),
            ⟨div_nonneg (by linarith) nne.le, (div_le_one nne).2 (by linarith [yint.2])⟩,
            by rw [div_mul_cancel₀ _ nne.ne']; ring⟩
        rw [k2]
        exact k1
    rw [zero]
    simp only [hsf, Bool.false_eq_true, if_false, and_true]
    linarith
  refine ⟨D'.U, D'.chart, w', ⟨hZv, hZe, sit, hWr, hw'.1, disj, front, hland, hatTop, flank⟩, ?_⟩
  have stop : Z.stopped (closure I.oneEdge) (I.receive s) D'.chart p.q w' = ν.restrict
      {B | B.start = Z.entry ∧ B.openTrace ⊆ Z.inner ∪ Z.endFlanks ∧
        trueLanding (closure I.oneEdge) (I.receive s) B} := by
    rw [law2]
    rfl
  rw [stop, hJ]
  have sets : ({B | lands I Z s B} : Set Curve) =ᵐ[ν]
      ({B | B.start = Z.entry ∧ B.openTrace ⊆ Z.inner ∪ Z.endFlanks ∧
        trueLanding (closure I.oneEdge) (I.receive s) B} : Set Curve) := by
    filter_upwards [hord] with B hB
    have hp' : pole ∉ B.trace := by
      have q := ordered_no_pole I _ hB
      cases s
      · exact q.1
      · exact q.2
    have e : B.firstTime (closure I.oneEdge) = B.firstTime I.oneEdge := by
      have e' : {t ∈ unitInterval | B.run t ∈ closure I.oneEdge} = {t ∈ unitInterval | B.run t ∈ I.oneEdge} := by
        ext t
        constructor
        · rintro ⟨ht, h⟩
          rcases N78_2Host.closure_line_subset I.modulus h with h1 | h1
          · exact absurd ⟨t, ht, h1⟩ hp'
          · exact ⟨ht, h1⟩
        · rintro ⟨ht, h⟩
          exact ⟨ht, subset_closure h⟩
      unfold Curve.firstTime
      rw [e']
    show lands I Z s B = _
    apply propext
    constructor
    · rintro ⟨a, b, c1, c2, c3⟩
      exact ⟨a, b, c1, c2.trans subset_closure, e.trans c3⟩
    · rintro ⟨a, b, c1, -, c3⟩
      exact ⟨a, b, c1, fun z hz => hz.1, e.symm.trans c3⟩
  rw [← Measure.restrict_congr_set sets]
  refine N78_2Mark.equivalent_normalize ν _ _ hpos ?_
  filter_upwards [hord] with B hB hL
  obtain ⟨hst, hop, hfin, -, hft⟩ := hL
  have hsim := (B_ok B hB).1
  have cross : I.crossing (if s then (A, B) else (B, A)) := by
    refine ⟨hB, ?_⟩
    have a := hA.2.2.1
    cases s
    · exact ⟨hfin, a⟩
    · exact ⟨a, hfin⟩
  have far_B : B.finish ∈ I.oneEdge := hfin.1
  have hDB := remark_disk I A s D hD B.finish (recD hfin) (offU _ far_B) far_B (entry_ne _ far_B) hpole
  refine ⟨⟨_, hDB, ?_⟩, cross⟩
  have piece : (⟨D.U, D.enter, B.finish⟩ : Chamber).piece B = B := by
    show B.between D.enter B.finish = B
    rw [enter_start, ← (B_ok B hB).2]
    exact simple_between hsim
  have near : ∃ u ∈ Ioo (0:ℝ) 1, (B.part u 1).openTrace ⊆ D.U := by
    have nb : B.finish ∉ closure I.base := by
      intro h
      obtain ⟨w, hw, ew⟩ := far_B
      rcases N78_2Host.closure_line_subset 0 h with h1 | ⟨z, hz, ez⟩
      · rw [← ew] at h1
        exact OnePoint.coe_ne_infty _ h1
      · have e3 := OnePoint.coe_injective (ez.trans ew.symm)
        have e1 : w.re = I.modulus := hw
        have e2 : z.re = 0 := hz
        rw [← e3, e2] at e1
        exact hM.ne e1
    have cw : Tendsto B.run (𝓝[Ioo (0:ℝ) 1] 1) (𝓝 B.finish) :=
      (N1_2.continuousOn_run B 1 ⟨zero_le_one, le_rfl⟩).mono_left (nhdsWithin_mono _ Ioo_subset_Icc_self)
    have evb : ∀ᶠ t in 𝓝[Ioo (0:ℝ) 1] 1, B.run t ∉ closure I.base :=
      cw.eventually (isClosed_closure.isOpen_compl.mem_nhds nb)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at evb
    obtain ⟨δ, δ0, hδ⟩ := evb
    have u0 : (0:ℝ) < max (1 - δ/2) (1/2) := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    have u1 : max (1 - δ/2) (1/2) < (1:ℝ) := max_lt (by linarith) (by norm_num)
    refine ⟨_, ⟨u0, u1⟩, ?_⟩
    rw [N15_1.openTrace_part' hsim u0.le u1 le_rfl]
    rintro _ ⟨t, ht, rfl⟩
    have t01 : t ∈ Ioo (0:ℝ) 1 := ⟨u0.trans ht.1, ht.2⟩
    have tδ : dist t 1 < δ := by
      have q : 1 - δ/2 < t := lt_of_le_of_lt (le_max_left _ _) ht.1
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.2]
    have nbt := hδ tδ t01
    have nfar : B.run t ∉ I.oneEdge := by
      intro h
      have q : B.firstTime I.oneEdge ≤ t :=
        csInf_le ⟨0, by rintro a (rfl | ha); exacts [zero_le_one, ha.1.1]⟩
          (mem_insert_of_mem _ ⟨⟨t01.1.le, t01.2.le⟩, h⟩)
      rw [hft] at q
      exact absurd q (not_le.2 t01.2)
    rcases hop ⟨t, t01, rfl⟩ with h | h
    · exact Zsub (hZv.2.1 h)
    · rcases htrim h with h1 | h1
      · exact absurd (subset_closure h1) nbt
      · exact absurd h1.1 nfar
  unfold AnnularCut.firstMatch
  simp only [piece]
  exact ⟨hfin, ⟨hfin, fun z hz => hz.1, hft⟩, near⟩

/-- `chamber_data` of the root, from `chamber_facts` and `word_law`. -/
theorem chamber_data_proof (I : AnnularCut) (p : PairParameters) (hp : p.good) (hI : I.marked) (hs : I.separated)
    (hm : I.outer.matched p) : ∃ W : Bool → Ribbon → Word, ∀ B C, matchPair I B C →
      (∀ s : Bool, let Z := if s then C else B
        Trim I s Z → IsFiniteMeasure (refLaw I p.q s Z (W s Z)) ∧ ∃ G f v, Side773 I p.q s Z (W s Z) G f v) ∧
      (Trim I true C → ∀ A J, lands I B false A → I.crossingKernel p A true J →
        ∃ G f v, Side773 I p.q true C (W true C) G f v ∧
          Equivalent (J.restrict {X | lands I C true X}) (C.stopped (closure I.oneEdge) (I.receive true) f p.q v)) ∧
      (Trim I false B → ∀ A J, lands I C true A → I.crossingKernel p A false J →
        ∃ G f v, Side773 I p.q false B (W false B) G f v ∧
          Equivalent (J.restrict {X | lands I B false X}) (B.stopped (closure I.oneEdge) (I.receive false) f p.q v)) := by
  obtain ⟨c, W, hc, h⟩ := chamber_first_words I p hp hI hs hm
  refine ⟨W, fun B C hBC => ⟨fun s => ?_, fun htrim A J hA hk => ?_, fun htrim A J hA hk => ?_⟩⟩
  · intro Z htrim
    exact (h B C hBC s htrim).2
  · obtain ⟨sums, -, G, f, v, hside⟩ := h B C hBC true htrim
    exact kernel_read I p hp hI hs hm true C B hBC htrim (c true) (hc true).1 (hc true).2 (W true C) sums
      G f v hside A J hA hk
  · obtain ⟨sums, -, G, f, v, hside⟩ := h B C hBC false htrim
    exact kernel_read I p hp hI hs hm false B C hBC htrim (c false) (hc false).1 (hc false).2 (W false B) sums
      G f v hside A J hA hk

#print axioms IGBlueprint.Root782.chamber_data_proof

/-- `sub_ribbons` of the root. -/
theorem sub_ribbons_proof (I : AnnularCut) (hI : I.marked) (hs : I.separated) (Z : Ribbon) (s : Bool) (hZ : Z.valid)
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

/-! Both statements are the root's, and the sorried declarations under them. -/
example : type_of% @IGBlueprint.Root782.chamber_data := @IGBlueprint.Root782.chamber_data_proof
example : type_of% @IGBlueprint.Root782.sub_ribbons := @IGBlueprint.Root782.sub_ribbons_proof

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for root in [``IGBlueprint.Root782.chamber_data_proof, ``IGBlueprint.Root782.sub_ribbons_proof] do
    let mut seen : NameSet := {}
    let mut stack : List Name := [root]
    let mut found : Array Name := #[]
    repeat
      match stack with
      | [] => break
      | n :: rest =>
        stack := rest
        if !seen.contains n then
          seen := seen.insert n
          if let some ci := env.find? n then
            let cs := ci.type.getUsedConstants ++
              ((ci.value? (allowOpaque := true)).map Expr.getUsedConstants |>.getD #[])
            if cs.contains ``sorryAx then found := found.push n
            stack := cs.toList ++ stack
    logInfo m!"SORRIED under {root}: {found}"

end IGBlueprint.Root782

