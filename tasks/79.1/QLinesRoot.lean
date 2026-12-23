import IGBlueprint.Lib.N79_1Nest
import IGBlueprint.Lib.N79_1DrivenPrefix
import IGBlueprint.Lib.N20_1LevelStop
import IGBlueprint.Lib.N79_1FollowedRestart
import IGBlueprint.Lib.N79_1ForceTip
import IGBlueprint.Lib.N79_1Angle
import IGBlueprint.Lib.N79_1RayMember
import IGBlueprint.Lib.N79_1Edge
import IGBlueprint.Lib.N25_6WindowReadMeas
import IGBlueprint.Lib.N79_1Cut
import IGBlueprint.Lib.N79_1Edges
import IGBlueprint.Lib.N79_1Hopp
import IGBlueprint.Lib.N79_1Transfer
import IGBlueprint.S77OrderedData
import IGBlueprint.S76LimitData
import IGBlueprint.S29ConesData
import IGBlueprint.S29BanksData
import IGBlueprint.S30AccessData
import IGBlueprint.S60ShoreData
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.N22_1MarkovCore
import IGBlueprint.Lib.N17_2Window
import IGBlueprint.Lib.N31_6
import IGBlueprint.S22
import IGBlueprint.Lib.N22_1AdmissibleBall
import IGBlueprint.Lib.N27_1_FromFrame
import IGBlueprint.Lib.PlaneTurn
import IGBlueprint.Lib.N79_1RayWindow
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import IGBlueprint.Lib.N27_1PrefixState
import IGBlueprint.Lib.N4_1Pull
import IGBlueprint.Lib.N79_2CutMaps
import IGBlueprint.Lib.N79_2Cover
import IGBlueprint.Lib.N79_2EdgeArg
import IGBlueprint.Lib.N79_2DiskTurn
import IGBlueprint.Lib.N79_2Glue
import IGBlueprint.Lib.N79_2EdgeLimit
import IGBlueprint.Lib.N79_2Collar
import IGBlueprint.Lib.N1_1Prefix
import IGBlueprint.Lib.N4_1Transfer
import IGBlueprint.Lib.N21_1Final
import IGBlueprint.Lib.N27_1CapChart
import IGBlueprint.Lib.AeFactor
import IGBlueprint.Lib.RadTransfer
import IGBlueprint.Lib.N79_1RefTail
import IGBlueprint.Lib.N79_1DriverGlue
import IGBlueprint.Lib.N79_1RefCurve
import IGBlueprint.Lib.N79_1RayTransport
import IGBlueprint.Lib.N79_1ForceWord
import IGBlueprint.Lib.N14_1Field
import IGBlueprint.Lib.N27_5Germ
import IGBlueprint.Lib.N79_1GapMoves
import IGBlueprint.Lib.N29_8PropLaw
import IGBlueprint.Lib.PlaneFieldChartCore
import IGBlueprint.Lib.N21_2AnchorRestrict
import IGBlueprint.Lib.N27_5PlainRead
import IGBlueprint.Lib.CurvePartClock
import IGBlueprint.Lib.N46_1LoopCurves
import IGBlueprint.Lib.N21_2FinTurn


section File_S77SupportData

set_option autoImplicit false
noncomputable section Nc_S77SupportData

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- A ribbon and its buffered enlargement, with the two end
flanks carried in a common marked chart. -/
structure Ribbon where
  inner : Region
  outer : Region
  chart : SphereMap
  entry : Sph
  exit : Sph
  endFlanks : Region
  model : Curve

def Ribbon.valid (B : Ribbon) :=
  ChordChart B.chart B.outer B.entry B.exit ∧
    B.inner ⊆ B.outer ∧ closure B.inner \ B.endFlanks ⊆ B.outer ∧
    B.endFlanks ⊆ frontier B.outer ∧
    B.model.Simple ∧ B.model.start = B.entry ∧ B.model.finish = B.exit ∧
    B.model.openTrace ⊆ B.inner

def Ribbon.confined (B : Ribbon) (A : Curve) :=
  A.start = B.entry ∧ A.finish = B.exit ∧ A.openTrace ⊆ B.inner ∪ B.endFlanks

def Ribbon.reference (B : Ribbon) (q : ℝ) (w : Word) :=
  let M := inChart B.chart (chordal q w)
  M.restrict {A | B.confined A}

def supportAt (P : Measure Curve) (A : Curve) :=
  ∀ ε > 0, Positive P {B | A.fd B < ε}

def middleChord (A : Curve) (S T : PrefixStop) :=
  A.between (S.cut A).finish (T.cut ((A.after (S.cut A)).rev)).finish

def twoStopped (A : Curve) (S T : PrefixStop) :=
  (S.cut A,T.cut ((A.after (S.cut A)).rev))

def trueLanding (B : Region) (I : Region) (A : Curve) :=
  A.finish ∈ I ∧ I ⊆ B ∧ A.firstTime B = 1

def ribbonsCompatible (B C : Ribbon) (A D : Curve) (j : ℤ) :=
  B.valid ∧ C.valid ∧
    Disjoint B.outer C.outer ∧ Disjoint (B.outer ∪ C.outer) (A.trace ∪ D.trace) ∧
    B.entry = A.finish ∧ B.exit = D.start ∧
    middleTurns ((A.join B.model).join D) (A.join B.model |>.firstTime {B.entry})
      ((A.join B.model).join D |>.firstTime {B.exit}) = j

def inRibbons (B C : Ribbon) (x : DirectedPair) :=
  B.confined (x.1.between B.entry B.exit) ∧ C.confined (x.2.between C.entry C.exit)

def tipFull (B : Ribbon) (R : Region) : Prop :=
  IsOpen B.inner ∧ B.endFlanks ⊆ R ∧
    ∃ ε > 0, ∀ v ∈ ({B.entry, B.exit} : Set Sph), (sBall v ε \ R) ∩ half ⊆ B.inner

def endsFull (B : Ribbon) : Prop :=
  IsOpen B.inner ∧ (∀ᶠ u in 𝓝[half] (pt 0) ⊔ 𝓝[half] pole, B.chart u ∈ B.inner) ∧
    ∃ c : Curve, c.Simple ∧ IsChord half (pt 0) pole c ∧ c.map B.chart = B.model

/-- `z` is the place, in the chart `f` of a larger disk, of the boundary access which `B.chart` reads at `u`. -/
def Ribbon.access (B : Ribbon) (f : SphereMap) (u z : Sph) : Prop :=
  Tendsto (InverseOn f half ∘ B.chart) (𝓝[half] u) (𝓝 z)

/-- The disk `G` with chart `f` contains the disk of the ribbon and has the same two ends. Near the flanks nothing of
`G` is missing in `B.outer`. -/
def Ribbon.sitsIn (B : Ribbon) (f : SphereMap) (G : Region) : Prop :=
  ChordChart f G B.entry B.exit ∧ B.outer ⊆ G ∧
    B.access f (pt 0) (pt 0) ∧ B.access f pole pole ∧
    ∀ u ∈ closure half \ half, ∀ z, B.chart u ∈ B.endFlanks → B.access f u z →
      ∀ᶠ x in 𝓝[half] z, f x ∈ B.outer

/-- The chord of the word `w` in the chart `f` up to its first visit of `U`, confined to the ribbon, with end in `I`. -/
def Ribbon.stopped (B : Ribbon) (U I : Region) (f : SphereMap) (q : ℝ) (w : Word) : Measure Curve :=
  ((inChart f (chordal q w)).map fun A => A.through U).restrict
    {A | A.start = B.entry ∧ A.openTrace ⊆ B.inner ∪ B.endFlanks ∧ trueLanding U I A}

def twoRibbonSupport (P : Measure DirectedPair) (A D : Curve) (j : ℤ) (q : ℝ) :=
  let admissible := fun (B C : Ribbon) => ribbonsCompatible B C A D j
  (∀ᵐ x ∂P, ∀ B C : Ribbon, admissible B C →
    (x.1.between B.entry B.exit).fd B.model < 1 →
    ∀ ε > 0, Positive P {y | (y.1.between B.entry B.exit).fd B.model < ε ∧
      (y.2.between C.entry C.exit).fd C.model < ε}) ∧
  (∀ B C, admissible B C → Positive P {x | inRibbons B C x} →
    Equivalent ((P.restrict {x | inRibbons B C x}).map
      (fun x => (x.1.between B.entry B.exit,x.2.between C.entry C.exit)))
      ((B.reference q .bare).prod (C.reference q .bare)))

end IGBlueprint

end Nc_S77SupportData
end File_S77SupportData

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

end IGBlueprint

end Nc_S78AnnulusData
end File_S78AnnulusData

section File_S78Annulus

set_option autoImplicit false
noncomputable section Nc_S78Annulus

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

theorem n78_2 (I : AnnularCut) (p : PairParameters) (hp : p.good)
    (hI : I.marked) (hs : I.separated) (hm : I.outer.matched p) :
    ∀ P Q : Measure DirectedPair, I.twoRules p P → I.twoRules p Q → P = Q := by
  sorry

theorem n78_1 (p : PairParameters) (P : Measure DirectedPair)
    (hp : p.good) (hP : OrderedResampling p P) :
    ∃ N : ℕ,
      (∃ s t : ℚ, s ≤ -(N : ℚ) ∧ t ≤ -(N : ℚ) ∧ 0 < P {x | singleEnds x.1 s t}) ∧
      ∀ s t : ℚ, s ≤ -(N : ℚ) → t ≤ -(N : ℚ) →
      let F := fun x : DirectedPair => retainedPair x.1 s t
      let J := P.restrict {x | singleEnds x.1 s t}
      ∃ (R : ℕ → Measure OuterTrial) (L : ℕ → (Curve × Curve × ℤ) → Measure OuterTrial),
        (∀ n, (R n).map OuterTrial.full = J ∧ OuterTrial.observationKernel p (R n) ∧
          Given (R n) (fun x => F x.full) id (L n) ∧ ∀ D : ℝ, ∃ R', OuterTrial.deeper p (R n) R' D) ∧
        ∀ᵐ z ∂J.map F, ∃ n, 0 < L n z {x | x.test = true} := by
  sorry

end IGBlueprint

end Nc_S78Annulus
end File_S78Annulus

section File_S79GaussianData


set_option autoImplicit false
noncomputable section Nc_S79GaussianData

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
namespace AnnularCut

def leftHeight (p : PairParameters) (I : AnnularCut) (y : ℝ) :=
  let n : ℤ := ⌊(y-I.driver)/fullTurn⌋
  let t := y-fullTurn*n
  (-π*chi p.q/2) + (if t < I.force then -lam p.q else lam p.q-p.r) - n*p.r

def bankMean (b : ℝ → ℝ) := (∫ x in (0 : ℝ)..fullTurn, b x)/fullTurn

def slope (p : PairParameters) (I : AnnularCut) :=
  (bankMean (fun y => leftHeight p I y+γ p*y) -
    bankMean (fun y => rightHeight p I y+γ p*y))/I.modulus

def harmonicCylinder (p : PairParameters) (I : AnnularCut) (m : ℂ → ℝ) :=
  let U := {z : ℂ | z.re ∈ Ioo 0 I.modulus}
  Harmonic U m ∧ (∀ z ∈ U, m (deck 1 z) = m z) ∧
    (∃ C, ∀ z ∈ U, |m z| ≤ C) ∧
    (∀ y : ℝ, (∀ j : ℤ, y ≠ I.driver+fullTurn*j ∧ y ≠ I.force+fullTurn*j) →
      Tendsto (fun x : ℝ => m (x+y*Complex.I)) (𝓝[>] 0)
        (𝓝 (leftHeight p I y+γ p*y))) ∧
    (∀ y : ℝ, y-fullTurn*(⌊y/fullTurn⌋ : ℤ) ∉ I.rightBank.changes →
      Tendsto (fun x : ℝ => m (x+y*Complex.I)) (𝓝[<] I.modulus)
        (𝓝 (rightHeight p I y+γ p*y)))

def regularMean (p : PairParameters) (I : AnnularCut) :=
  Classical.epsilon (harmonicCylinder p I)

/-- Mean of the regular disk field of IG.tex, Section "The entrance seen on a fixed circle", read at the
physical point. All three terms have the period of the strip, so the choice of `w` does not matter. -/
def physicalMean (p : PairParameters) (I : AnnularCut) (z : ℂ) :=
  let w := Classical.epsilon fun w : ℂ =>
    w.re ∈ Ioo 0 I.modulus ∧ w.im ∈ Ico 0 fullTurn ∧ I.logPoint w = pt z
  I.regularMean p w + γ p*((I.diskLift w).im-w.im) + chi p.q*I.diskTurn w

def gaussian (p : PairParameters) (I : AnnularCut) :=
  gffLaw I.window (I.physicalMean p)

/-- Its mean is `I.regularMean p w - γ p*w.im`, continuous across every height. -/
def angularField (p : PairParameters) (I : AnnularCut) (h : Fld I.window) (U : Window) :=
  pullAdd U (localCoord (I.logPoint ∘ value))
    (fun w => -γ p*(I.diskLift w).im-chi p.q*I.diskTurn w) h

/-! ### 1. The two graphs -/

def pathAngle (p : PairParameters) (s : Bool) : ℝ := if s then p.d/(chi p.q) else 0

/-- One measurable function of the field in `O` that gives the ray from `z` up to its first exit from `V`, fixed before
the field is seen. `V`, `O`, `U` are balls of the strip with `V` inside `O` inside `U`, read here in the coordinate centred
at `z`. It is specified under the field with zero boundary values on `U`; the laws of that field and of
the field of the strip agree up to equivalence in `O`, not in all of `U`.
The field of the strip is regular at `z`, so the seed is that of an ordinary interior point, not `p.seed`. -/
def RayVersion (p : PairParameters) (V O U : Window) (z : ℂ) (F : Fld (around O z) → Curve) :=
  Measurable F ∧ ∀ᵐ x ∂exitJoint (.flow p.q 0 0) (fun _ => 0) (around V z) (around U z),
    F (restrictField (around O z) x.2) = x.1.exitPath (around V z)

/-- The ray of the path `s` from `z`, up to its first exit from `V`, in the coordinate of the strip. -/
def localRay (p : PairParameters) (I : AnnularCut) (s : Bool) (V O U : Window) (z : ℂ) (h : Fld I.window) : Curve :=
  (Classical.epsilon (RayVersion p V O U z)
    (moveField (around O z) z (pathAngle p s*chi p.q) (I.angularField p h O))).map (translate z)

/-- Half disc at the height `c` of the left edge, in the coordinate `ζ` with `w = -iζ`: the height `y` is the real point `-y`. -/
def halfDisc (c ε : ℝ) : Window := win {ζ : ℂ | 0 < ζ.im ∧ ‖ζ+c‖ < ε}

/-- The field of the strip in that half disc. The last term is the derivative rule for `w = -iζ`. -/
def edgeField (p : PairParameters) (I : AnnularCut) (h : Fld I.window) (c ε : ℝ) : Fld (halfDisc c ε) :=
  pullAdd (halfDisc c ε) (fun ζ => localCoord (I.logPoint ∘ value) (-Complex.I*ζ))
    (fun ζ => -γ p*(I.diskLift (-Complex.I*ζ)).im-chi p.q*I.diskTurn (-Complex.I*ζ)+π*chi p.q/2) h

instance : Nonempty Steps := ⟨⟨fun _ => 0, ∅⟩⟩

/-- Finitely many steps on the real line: the data of the left edge at heights within `2ε` of `c`, constant beyond. -/
def edgeSteps (p : PairParameters) (I : AnnularCut) (c ε : ℝ) : Steps :=
  Classical.epsilon fun b => b.valid ∧ ∀ x : ℝ, x ∉ b.changes →
    b.value x = I.leftHeight p (max (c-2*ε) (min (c+2*ε) (-x)))+π*chi p.q/2

/-- One measurable function of the field in the half disc. For the half-plane field with the data `edgeSteps` it gives the line
from the height `y`, up to its first exit from the half disc. The laws of the two fields in the half disc are equivalent. -/
def EdgeVersion (p : PairParameters) (I : AnnularCut) (s : Bool) (c ε y : ℝ)
    (F : Fld (halfDisc c ε) → Curve) :=
  let b := I.edgeSteps p c ε
  Measurable F ∧ ∀ᵐ h ∂b.law, F (restrictField (halfDisc c ε) h) =
    (b.line p.q (-y) (pathAngle p s) h).through (pt '' {ζ : ℂ | 0 ≤ ζ.im ∧ ‖ζ+c‖ < ε})ᶜ

def edgeLine (p : PairParameters) (I : AnnularCut) (s : Bool) (c ε y : ℝ) (h : Fld I.window) : Curve :=
  (Classical.epsilon (I.EdgeVersion p s c ε y) (I.edgeField p h c ε)).map
    (fun x => pt (-Complex.I*value x))

/-- the last two clauses of graphAt, unchanged: interior clause and edge clause -/
def follows (p : PairParameters) (I : AnnularCut) (h : Fld I.window) (s : Bool) (A : Curve) : Prop :=
    (∀ t ∈ Ioo (0 : ℝ) 1, A.run t ∈ I.strip →
      ∃ (c z : ℂ) (δ η ε : ℚ) (a b : ℝ), ratPoint c ∧ ratPoint z ∧ δ < η ∧ η < ε ∧ 2*(ε : ℝ) < π ∧
        let V := win (Metric.ball c δ)
        let O := win (Metric.ball c η)
        let U := win (Metric.ball c ε)
        z ∈ points V ∧ onSphere U ⊆ I.strip ∧ 0 < a ∧ a < t ∧ t < b ∧ b < 1 ∧
          (A.part a b).subarc (I.localRay p s V O U z h)) ∧
    ∀ t ∈ Ico (0 : ℝ) 1, A.run t ∈ I.base →
      ∃ (c ε : ℚ) (y a b : ℝ), 0 < ε ∧ 2*(ε : ℝ) < min π I.modulus ∧ |y-c| < ε ∧
        ((t = 0 ∧ a = 0 ∧ y = if s then I.force else I.driver) ∨
          (0 < a ∧ a < t ∧ ∃ x : ℚ, y = x)) ∧
        ((I.edgeSteps p c ε).word p.q (-y) (pathAngle p s)).ready ∧ t < b ∧ b < 1 ∧
          (A.part a b).subarc (I.edgeLine p s c ε y h)

/-- In the strip the path runs along rays from rational points. On the left edge it runs along lines from rational heights, and at
time 0 along the line from its own start. All these are countably many functions of the field. -/
def graphAt (p : PairParameters) (I : AnnularCut) (h : Fld I.window) (s : Bool) (A : Curve) :=
  A.Simple ∧ A.start = I.start s ∧ A.finish ∈ I.oneEdge ∧
    A.firstTime I.oneEdge = 1 ∧ A.trace ⊆ I.strip ∪ I.base ∪ I.oneEdge ∧
    I.follows p h s A

/-- the line of path s, stopped at a point of the open strip; it need not land -/
def lineBefore (p : PairParameters) (I : AnnularCut) (h : Fld I.window) (s : Bool) (A : Curve) :=
  A.Simple ∧ A.start = I.start s ∧ A.finish ∈ I.strip ∧ A.trace ⊆ I.strip ∪ I.base ∧ I.follows p h s A

def lineOrConst (p : PairParameters) (I : AnnularCut) (h : Fld I.window) (s : Bool) (A : Curve) :=
  I.graphAt p h s A ∨ (A = Curve.const (I.start s) ∧ ∀ C, ¬ I.graphAt p h s C)

def twoGraphs (p : PairParameters) (I : AnnularCut) (A : Fld I.window → DirectedPair) :=
  AEMeasurable A (I.gaussian p) ∧
    ∀ᵐ h ∂I.gaussian p, I.lineOrConst p h false (A h).1 ∧ I.lineOrConst p h true (A h).2

def experiment (p : PairParameters) (I : AnnularCut) :=
  Classical.epsilon (twoGraphs p I)

def successProbability (p : PairParameters) (I : AnnularCut) :=
  (I.gaussian p) {h | I.crossing (I.experiment p h)}

def selected (p : PairParameters) (I : AnnularCut) : Measure DirectedPair :=
  normalize (((I.gaussian p).map (I.experiment p)).restrict {x | I.crossing x})

/-- `J` continues `I` along the arc `A` in the strip of `I`. `Φ` reads the strip of `J` in the strip of `I`, with the
outer edges matched at height 0. The driver of `J` is the end of `A` on the same lift. The force mark of `J` separates the
two arms of the held pair for the second path: `[O,W]` followed by `A`, and `[O,W+2πi]` followed by `A+2πi`. -/
def grownAlong (I : AnnularCut) (A : Curve) (J : AnnularCut) :=
  ∃ Φ : ℂ → ℂ, ContinuousOn Φ J.openStrip ∧
    (∀ w ∈ J.openStrip, Φ w ∈ I.openStrip ∧ I.logPoint (Φ w) = J.logPoint w) ∧
    Tendsto Φ (𝓝[J.openStrip] (J.modulus : ℂ)) (𝓝 (I.modulus : ℂ)) ∧
    Tendsto Φ (𝓝[J.openStrip] (J.driver*Complex.I)) (𝓝 (value A.finish)) ∧
    (∀ y ∈ Icc J.driver J.force, ∃ z, pt z ∈ (I.pieces A true).1.trace ∧
      Tendsto Φ (𝓝[J.openStrip] (y*Complex.I)) (𝓝 z)) ∧
    ∀ y ∈ Icc J.force (J.driver+fullTurn), ∃ z, pt z ∈ (I.pieces A true).2.trace ∧
      Tendsto Φ (𝓝[J.openStrip] (y*Complex.I)) (𝓝 z)

def growthCut (I : AnnularCut) (A : Curve) (s : ℝ) (J : AnnularCut) :=
  J.outer = I.outer ∧ J.marked ∧ J.modulus = s ∧ J.time > I.time ∧
    I.stub.StrictPrefix J.stub ∧
    ∃ T ∈ Ioo (0 : ℝ) 1, J.stub = I.stub.join ((A.part 0 T).map (I.logPoint ∘ value)) ∧
      I.grownAlong (A.part 0 T) J

def grownIn (p : PairParameters) (I : AnnularCut) (h : Fld I.window) (s : ℝ) (J : AnnularCut) :=
  ∃ A, I.lineBefore p h false A ∧ I.growthCut A s J

def grows (p : PairParameters) (I : AnnularCut) (s : ℝ)
    (F : Fld I.window → AnnularCut) :=
  AEMeasurable F (I.gaussian p) ∧
    (∀ᵐ h ∂I.gaussian p, I.grownIn p h s (F h)) ∧
    Conditional (I.gaussian p) F id
      (fun J R => HasLawOn R (restrictField J.window) (J.gaussian p) ∧
        (J.separated → J.twoGraphs p (J.experiment p)))

def unselectedGrowth (p : PairParameters) (I : AnnularCut) (s : ℝ) :=
  letI : Nonempty AnnularCut := ⟨I⟩
  Classical.epsilon (I.grows p s)

def growthLaw (p : PairParameters) (I : AnnularCut) (s : ℝ) :=
  (I.gaussian p).map (I.unselectedGrowth p s)

/-! ### 2. Added clause of 79.1 -/

/-- Restart at level `s`: the success test of `I` is the test of the grown cut `J`, and later growth of `I` is growth of `J`. -/
def restarts (p : PairParameters) (I : AnnularCut) (s : ℝ) :=
  Conditional (I.gaussian p) (I.unselectedGrowth p s) id (fun J R => J.separated →
    ∀ᵐ h ∂ R, (I.crossing (I.experiment p h) ↔
      J.crossing (J.experiment p (restrictField J.window h)))) ∧
  ∀ u ∈ Ioo 0 s, Conditional (I.gaussian p) (I.unselectedGrowth p s) id fun J R => J.separated →
    ∀ᵐ h ∂ R, I.unselectedGrowth p u h = J.unselectedGrowth p u (restrictField J.window h)

/-- On success the grown cut continues the stub along the first crossing itself. -/
def growsAlong (p : PairParameters) (I : AnnularCut) (s : ℝ) :=
  ∀ᵐ h ∂I.gaussian p, I.crossing (I.experiment p h) →
    I.growthCut (I.experiment p h).1 s (I.unselectedGrowth p s h)

/-- Growth depends measurably on the cut and the level, under every finite law of good pairs. -/
def growthMeasurable (p : PairParameters) : Prop :=
  ∀ R : Measure (AnnularCut × ℝ), IsFiniteMeasure R →
    (∀ᵐ z ∂ R, z.1.marked ∧ z.1.separated ∧ z.1.outer.matched p ∧ z.2 ∈ Ioo 0 z.1.modulus) →
    AEMeasurable (fun z : AnnularCut × ℝ => z.1.growthLaw p z.2) R ∧
      AEMeasurable (fun z : AnnularCut × ℝ => z.1.successProbability p) R

end AnnularCut

end IGBlueprint

end Nc_S79GaussianData
end File_S79GaussianData

section File_w2_Cylinder
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric Complex IGBlueprint.Lib.N79_2
open scoped Real

namespace IGBlueprint
namespace AnnularCut

/-! ### w2: `harmonicCylinder` exists, is unique, and has its left data as a two dimensional limit -/

theorem edgeAngle_props {I : AnnularCut} (hI : I.marked) :
    Continuous I.edgeAngle ∧ StrictMono I.edgeAngle := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have ho := hI.1
  have hc : Extended I.outer.diskChart disc I.outer.region := ho.2.2.2.1
  obtain ⟨e, hg, hs⟩ := hI.2.2.2.2.2.2.2.1
  have h0 : pt 0 ∈ I.fill := by
    have h := pt_zero_mem_fill hg I.time
    rw [← hs.1] at h
    exact h
  have h0' : I.outer.diskChart (pt 0) ∉ I.region := by
    rw [ho.2.2.1]
    exact fun h => h.2 h0
  have h := ((stripDisk_edge hm hI.2.2.2.2.1 hc (show I.region ⊆ I.outer.region from sdiff_subset)
    h0' (pole_not_mem_region ho.1 _) hI.2.2.2.2.2.2.2.2.1 hI.2.2.2.2.2.2.2.2.2.2 _ rfl).2
    I.edgeAngle rfl)
  exact ⟨h.1, h.2.1⟩

/-- `harmonicCylinder` is `IsCylinder`. -/
theorem harmonicCylinder_iff (p : PairParameters) (I : AnnularCut) (u : ℂ → ℝ) :
    harmonicCylinder p I u ↔ IsCylinder I.modulus p.r I.driver I.force (-π * chi p.q / 2)
      (-lam p.q) (lam p.q - p.r) I.rightBank u := by
  have hd (z : ℂ) : deck 1 z = z + (2 * π : ℝ) * Complex.I := by
    simp [deck, fullTurn]
  unfold harmonicCylinder IsCylinder Harmonic
  simp only [hd]
  rfl

theorem exists_harmonicCylinder (p : PairParameters) {I : AnnularCut} (hI : I.marked) :
    ∃ u, harmonicCylinder p I u := by
  obtain ⟨hc, hm⟩ := edgeAngle_props hI
  obtain ⟨u, hu⟩ := exists_isCylinder hI.2.2.2.1 p.r I.driver I.force (-π * chi p.q / 2)
    (-lam p.q) (lam p.q - p.r) I.outer.jumps hc hm.injective
  exact ⟨u, (harmonicCylinder_iff p I u).2 hu⟩

theorem regularMean_spec (p : PairParameters) {I : AnnularCut} (hI : I.marked) :
    harmonicCylinder p I (I.regularMean p) :=
  Classical.epsilon_spec (exists_harmonicCylinder p hI)

theorem harmonicCylinder_unique (p : PairParameters) {I : AnnularCut} (hI : I.marked)
    {u : ℂ → ℝ} (hu : harmonicCylinder p I u) : EqOn u (I.regularMean p) I.openStrip :=
  isCylinder_unique hI.2.2.2.1 ((harmonicCylinder_iff p I u).1 hu)
    ((harmonicCylinder_iff p I _).1 (regularMean_spec p hI))

theorem regularMean_bounded (p : PairParameters) {I : AnnularCut} (hI : I.marked) :
    ∃ C, ∀ w ∈ I.openStrip, |I.regularMean p w| ≤ C :=
  (regularMean_spec p hI).2.2.1

theorem regularMean_bank (p : PairParameters) {I : AnnularCut} (hI : I.marked) :
    ∀ y : ℝ, (∀ j : ℤ, y ≠ I.driver + fullTurn * j ∧ y ≠ I.force + fullTurn * j) →
      Tendsto (I.regularMean p) (𝓝[I.openStrip] ((y : ℂ) * Complex.I))
        (𝓝 (leftHeight p I y + γ p * y)) := fun _ hy =>
  tendsto_cylinder_left hI.2.2.2.1 ((harmonicCylinder_iff p I _).1 (regularMean_spec p hI)) hy

end AnnularCut
end IGBlueprint
end
end File_w2_Cylinder

section
set_option autoImplicit false
noncomputable section Nc_NestRoot
open MeasureTheory Set Filter Topology IGBlueprint.Lib.N79_1Nest
open scoped Real

namespace IGBlueprint
namespace AnnularCut

/-- Index of a reference line: a small disc ray, or a line from the left edge. -/
abbrev RefIx := (ℂ × ℂ × ℚ × ℚ × ℚ) ⊕ (ℚ × ℚ × ℝ)

def startHeight (I : AnnularCut) (s : Bool) : ℝ := if s then I.force else I.driver

def refLine (p : PairParameters) (I : AnnularCut) (h : Fld I.window) (s : Bool) : RefIx → Curve
  | .inl (c,z,δ,η,ε) => I.localRay p s (win (Metric.ball c δ)) (win (Metric.ball c η)) (win (Metric.ball c ε)) z h
  | .inr (c,ε,y) => I.edgeLine p s c ε y h

/-- The indices which `follows` can use. -/
def refOk (p : PairParameters) (I : AnnularCut) (s : Bool) : RefIx → Prop
  | .inl (c,z,δ,η,ε) => ratPoint c ∧ ratPoint z ∧ δ < η ∧ η < ε ∧ 2*(ε : ℝ) < π ∧
      z ∈ points (win (Metric.ball c δ)) ∧ onSphere (win (Metric.ball c ε)) ⊆ I.strip
  | .inr (c,ε,y) => 0 < ε ∧ 2*(ε : ℝ) < min π I.modulus ∧ |y-c| < ε ∧ (y = I.startHeight s ∨ ∃ x : ℚ, y = x) ∧
      ((I.edgeSteps p c ε).word p.q (-y) (pathAngle p s)).ready

structure NestInput (p : PairParameters) (I : AnnularCut) (h : Fld I.window) (s : Bool) : Prop where
  /-- I1 -/
  simple : ∀ i, I.refOk p s (.inr i) → (I.refLine p h s (.inr i)).Simple
  /-- I2: simple pieces of two disc rays do not branch. -/
  rays : ∀ i j, I.refOk p s (.inl i) → I.refOk p s (.inl j) → ∀ u v u' v' : ℝ,
    0 ≤ u → u ≤ v → v ≤ 1 → 0 ≤ u' → u' ≤ v' → v' ≤ 1 →
    ((I.refLine p h s (.inl i)).part u v).Simple → ((I.refLine p h s (.inl j)).part u' v').Simple →
    NoBranch ((I.refLine p h s (.inl i)).part u v) ((I.refLine p h s (.inl j)).part u' v')
  /-- I3: two left edge lines do not branch -/
  edges : ∀ i j, I.refOk p s (.inr i) → I.refOk p s (.inr j) →
    NoBranch (I.refLine p h s (.inr i)) (I.refLine p h s (.inr j))
  /-- I4: the edge lines from the start of the path start there and begin together -/
  start : ∀ c ε c' ε' : ℚ, I.refOk p s (.inr (c,ε,I.startHeight s)) → I.refOk p s (.inr (c',ε',I.startHeight s)) →
    (I.edgeLine p s c ε (I.startHeight s) h).run 0 = I.start s ∧
      ∃ u ∈ Ioc (0 : ℝ) 1, ∃ v ∈ Ioc (0 : ℝ) 1,
        (I.edgeLine p s c ε (I.startHeight s) h).run '' Icc 0 u =
          (I.edgeLine p s c' ε' (I.startHeight s) h).run '' Icc 0 v

/-- A line which starts at the start, stays in the strip and the left edge before time one, and follows the field. -/
structure Follower (p : PairParameters) (I : AnnularCut) (h : Fld I.window) (s : Bool) (A : Curve) : Prop where
  simple : A.Simple
  start : A.run 0 = I.start s
  inside : ∀ t ∈ Ico (0 : ℝ) 1, A.run t ∈ I.strip ∨ A.run t ∈ I.base
  follows : I.follows p h s A

theorem start_base (I : AnnularCut) (s : Bool) : I.start s ∈ I.base :=
  ⟨(I.startHeight s : ℂ)*Complex.I, by simp, rfl⟩

theorem strip_base_false (I : AnnularCut) {x : Sph} (h : x ∈ I.strip) (h' : x ∈ I.base) : False := by
  obtain ⟨z, hz, rfl⟩ := h
  obtain ⟨w, hw, e⟩ := h'
  have : w = z := OnePoint.coe_injective e
  subst this
  exact hz.1.ne' hw

variable {p : PairParameters} {I : AnnularCut} {h : Fld I.window} {s : Bool} {A B : Curve}

/-- The first piece of a follower is a piece of an edge line from the start. -/
theorem Follower.first (hA : I.Follower p h s A) :
    ∃ (c ε : ℚ) (b : ℝ), b ∈ Ioc (0 : ℝ) 1 ∧ I.refOk p s (.inr (c,ε,I.startHeight s)) ∧
      (A.part 0 b).subarc (I.edgeLine p s c ε (I.startHeight s) h) := by
  have h0 : A.run 0 ∈ I.base := hA.start ▸ I.start_base s
  obtain ⟨c, ε, y, a, b, hε, h2, hy, hcase, hr, hb, hb1, hsub⟩ := hA.follows.2 0 ⟨le_rfl, one_pos⟩ h0
  rcases hcase with ⟨_, ha, hys⟩ | ⟨ha, hat, _⟩
  · subst ha hys
    exact ⟨c, ε, b, ⟨hb, hb1.le⟩, ⟨hε, h2, hy, Or.inl rfl, hr⟩, hsub⟩
  · exact absurd (ha.trans hat) (lt_irrefl _)

/-- A piece of a reference line with its ends, usable at `x`: a part of a disc ray for a point of the strip,
a whole edge line for a point of the left edge. -/
def pieceOk (p : PairParameters) (I : AnnularCut) (s : Bool) (x : Sph) (i : RefIx × ℝ × ℝ) : Prop :=
  I.refOk p s i.1 ∧ 0 ≤ i.2.1 ∧ i.2.1 ≤ i.2.2 ∧ i.2.2 ≤ 1 ∧
    (x ∈ I.strip ∧ i.1.isLeft ∨ x ∈ I.base ∧ i.1.isRight ∧ i.2.1 = 0 ∧ i.2.2 = 1)

/-- Every time in `(0,1)` lies in a piece which is usable at the point. -/
theorem Follower.pieces (hI : I.NestInput p h s) (hA : I.Follower p h s A) :
    ∀ t ∈ Ioo (0 : ℝ) 1, ∃ (i : RefIx × ℝ × ℝ) (a b : ℝ), 0 ≤ a ∧ a < t ∧ t < b ∧ b ≤ 1 ∧
      I.pieceOk p s (A.run t) i ∧ ((I.refLine p h s i.1).part i.2.1 i.2.2).Simple ∧
      (A.part a b).subarc ((I.refLine p h s i.1).part i.2.1 i.2.2) := by
  intro t ht
  rcases hA.inside t ⟨ht.1.le, ht.2⟩ with hs | hb
  · obtain ⟨c, z, δ, η, ε, a, b, hc, hz, h1, h2, h3, hzV, hU, ha, hat, htb, hb1, hsub⟩ :=
      hA.follows.1 t ht hs
    have ok : I.refOk p s (.inl (c,z,δ,η,ε)) := ⟨hc, hz, h1, h2, h3, hzV, hU⟩
    obtain ⟨u, hu, v, hv, he⟩ := hsub
    have hsim : (A.part a b).Simple := IGBlueprint.Lib.N4_5B.simple_part hA.simple ha.le (hat.trans htb) hb1.le
    refine ⟨(.inl (c,z,δ,η,ε), u, v), a, b, ha.le, hat, htb, hb1.le,
      ⟨ok, hu.1, hv.1, hv.2, Or.inl ⟨hs, rfl⟩⟩, ?_, ?_⟩
    · change ((I.refLine p h s (.inl (c,z,δ,η,ε))).part u v).Simple
      rw [show (I.refLine p h s (.inl (c,z,δ,η,ε))).part u v = A.part a b from he]; exact hsim
    · change (A.part a b).subarc ((I.refLine p h s (.inl (c,z,δ,η,ε))).part u v)
      rw [show (I.refLine p h s (.inl (c,z,δ,η,ε))).part u v = A.part a b from he]
      exact ⟨0, unitInterval.zero_mem, 1, ⟨zero_le_one, le_rfl⟩, part_one _⟩
  · obtain ⟨c, ε, y, a, b, hε, h2, hy, hcase, hr, htb, hb1, hsub⟩ := hA.follows.2 t ⟨ht.1.le, ht.2⟩ hb
    rcases hcase with ⟨h0, _, _⟩ | ⟨ha, hat, hx⟩
    · exact absurd h0 ht.1.ne'
    have ok : I.refOk p s (.inr (c,ε,y)) := ⟨hε, h2, hy, Or.inr hx, hr⟩
    refine ⟨(.inr (c,ε,y), 0, 1), a, b, ha.le, hat, htb, hb1.le,
      ⟨ok, le_rfl, zero_le_one, le_rfl, Or.inr ⟨hb, rfl, rfl, rfl⟩⟩, ?_, ?_⟩
    · rw [part_one]; exact hI.simple _ ok
    · rw [part_one]; exact hsub

theorem Follower.nested (hI : I.NestInput p h s) (hA : I.Follower p h s A) (hB : I.Follower p h s B) :
    A.Prefix B ∨ B.Prefix A := by
  have h0 : A.run 0 = B.run 0 := hA.start.trans hB.start.symm
  obtain ⟨c, ε, a, ha, ok, hpA⟩ := hA.first
  obtain ⟨c', ε', b, hb, ok', hpB⟩ := hB.first
  have h1 := hI.start c ε c' ε' ok ok'
  have h2 := hI.start c' ε' c ε ok' ok
  refine nested_of_pieces (fun i : RefIx × ℝ × ℝ => (I.refLine p h s i.1).part i.2.1 i.2.2)
    (I.pieceOk p s) hA.simple hB.simple h0 ?_ (hA.pieces hI) (hB.pieces hI) ?_
  · exact beg_of_pieces hA.simple hB.simple (hI.simple _ ok) (hI.simple _ ok') ha hb hpA hpB
      (h1.1.trans hA.start.symm) (h2.1.trans hB.start.symm) h0 h1.2
  · rintro x ⟨i | i, u, v⟩ ⟨j | j, u', v'⟩ ⟨hi, hu, huv, hv, hxi⟩ ⟨hj, hu', huv', hv', hxj⟩ hSi hSj
    · exact hI.rays i j hi hj u v u' v' hu huv hv hu' huv' hv' hSi hSj
    · rcases hxi with ⟨hxi, _⟩ | ⟨_, h, _⟩
      · rcases hxj with ⟨_, h⟩ | ⟨hxj, _⟩
        · simp at h
        · exact (I.strip_base_false hxi hxj).elim
      · simp at h
    · rcases hxj with ⟨hxj, _⟩ | ⟨_, h, _⟩
      · rcases hxi with ⟨_, h⟩ | ⟨hxi, _⟩
        · simp at h
        · exact (I.strip_base_false hxj hxi).elim
      · simp at h
    · rcases hxi with ⟨_, h⟩ | ⟨_, _, rfl, rfl⟩
      · simp at h
      rcases hxj with ⟨_, h⟩ | ⟨_, _, rfl, rfl⟩
      · simp at h
      simp only [part_one]
      exact hI.edges i j hi hj

theorem follower_of_lineBefore (hA : I.lineBefore p h s A) : I.Follower p h s A :=
  ⟨hA.1, hA.2.1, fun _ ht => hA.2.2.2.1 (mem_image_of_mem _ ⟨ht.1, ht.2.le⟩), hA.2.2.2.2⟩

theorem follower_of_graphAt (hA : I.graphAt p h s A) : I.Follower p h s A := by
  obtain ⟨h1, h2, _, h4, h5, h6⟩ := hA
  refine ⟨h1, h2, fun t ht => ?_, h6⟩
  rcases h5 (mem_image_of_mem A.run ⟨ht.1, ht.2.le⟩) with h7 | h7
  · exact h7
  · have : A.firstTime I.oneEdge ≤ t := by
      refine csInf_le ⟨0, ?_⟩ (mem_insert_of_mem _ ⟨⟨ht.1, ht.2.le⟩, h7⟩)
      rintro x (rfl | hx)
      exacts [zero_le_one, hx.1.1]
    exact absurd (h4 ▸ this) (not_le.2 ht.2)

theorem lineBefore_nested (hI : I.NestInput p h s) (hA : I.lineBefore p h s A) (hB : I.lineBefore p h s B) :
    A.Prefix B ∨ B.Prefix A :=
  (follower_of_lineBefore hA).nested hI (follower_of_lineBefore hB)

theorem graphAt_unique (hI : I.NestInput p h s) (hA : I.graphAt p h s A) (hB : I.graphAt p h s B) : A = B := by
  rcases (follower_of_graphAt hA).nested hI (follower_of_graphAt hB) with h1 | h1
  · exact eq_of_prefix_of_firstTime hA.2.2.1 hB.2.2.2.1 h1
  · exact (eq_of_prefix_of_firstTime hB.2.2.1 hA.2.2.2.1 h1).symm

end AnnularCut
end IGBlueprint
end Nc_NestRoot
end

section
set_option autoImplicit false
noncomputable section Nc_RaysRoot
open MeasureTheory Set Filter Topology Metric IGBlueprint.Lib.N79_1Nest IGBlueprint.Lib.N79_1Angle
open scoped Real

namespace IGBlueprint
namespace AnnularCut

/-- The facts on a cut used for the disc rays: the window is admissible, and on the open strip the conformal map
`logPoint` is holomorphic, takes values in the window, is injective on heights less than one turn, and the mean and
the correction of the angle are harmonic. -/
structure RayFacts (p : PairParameters) (I : AnnularCut) : Prop where
  admissible : LQGMetric.ZBAdmissible I.window
  mean : Harmonic (points I.window) (I.physicalMean p)
  diff : DifferentiableOn ℂ (localCoord (I.logPoint ∘ value)) I.openStrip
  inj : ∀ x ∈ I.openStrip, ∀ y ∈ I.openStrip, localCoord (I.logPoint ∘ value) x = localCoord (I.logPoint ∘ value) y →
    |x.im - y.im| < fullTurn → x = y
  maps : MapsTo (localCoord (I.logPoint ∘ value)) I.openStrip (points I.window)
  angle : Harmonic I.openStrip fun w => -γ p*(I.diskLift w).im - chi p.q*I.diskTurn w

/-- **I2.** For almost every field, simple pieces of two disc rays do not branch. -/
theorem rays_ae (p : PairParameters) (I : AnnularCut) (s : Bool) (hp : p.good) (hI : I.RayFacts p) :
    ∀ᵐ h ∂I.gaussian p, ∀ i j, I.refOk p s (.inl i) → I.refOk p s (.inl j) → ∀ u v u' v' : ℝ,
      0 ≤ u → u ≤ v → v ≤ 1 → 0 ≤ u' → u' ≤ v' → v' ≤ 1 →
      ((I.refLine p h s (.inl i)).part u v).Simple → ((I.refLine p h s (.inl j)).part u' v').Simple →
      NoBranch ((I.refLine p h s (.inl i)).part u v) ((I.refLine p h s (.inl j)).part u' v') := by
  set R : Set ℂ := range (fun x : ℚ × ℚ => (x.1 : ℂ) + (x.2 : ℂ)*Complex.I) with hR
  have hRc : R.Countable := countable_range _
  set T : Set (ℂ × ℂ × ℚ × ℚ × ℚ) := R ×ˢ (R ×ˢ univ) with hT
  have hTc : T.Countable := hRc.prod (hRc.prod countable_univ)
  have hmem : ∀ i, I.refOk p s (.inl i) → i ∈ T := by
    rintro ⟨c,z,δ,η,ε⟩ h
    obtain ⟨⟨a, b, hc⟩, ⟨a', b', hz⟩, -⟩ := h
    exact ⟨⟨(a, b), hc.symm⟩, ⟨(a', b'), hz.symm⟩, mem_univ _⟩
  have hG : PlaneGraph (.flow p.q 0 0) := (IGBlueprint.n28_3 p.q 0 0 hp.1 (Lib.N79_1.flow_zero hp.1)).2.2.1
  suffices H : ∀ᵐ h ∂I.gaussian p, ∀ i ∈ T, ∀ j ∈ T, I.refOk p s (.inl i) → I.refOk p s (.inl j) →
      ∀ u v u' v' : ℝ, 0 ≤ u → u < v → v ≤ 1 → 0 ≤ u' → u' < v' → v' ≤ 1 →
      ((I.refLine p h s (.inl i)).part u v).Simple → ((I.refLine p h s (.inl j)).part u' v').Simple →
      NoBranch ((I.refLine p h s (.inl i)).part u v) ((I.refLine p h s (.inl j)).part u' v') by
    filter_upwards [H] with h hh i j hi hj u v u' v' hu huv hv hu' huv' hv' hS hS'
    have hlt : ∀ (c : Curve) (a b : ℝ), a ≤ b → (c.part a b).Simple → a < b := by
      intro c a b hab hs
      refine hab.lt_of_ne fun he => ?_
      subst he
      rw [Lib.N7_4.part_self_eq_const] at hs
      have hk : ∀ t ∈ Icc (0 : ℝ) 1, (Curve.const (c.run a)).run t = c.run a :=
        fun t ht => Lib.N5_2Fin.run_const (F := fun _ => c.run a) (fun _ => rfl) t ht
      have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
      have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
      exact zero_ne_one (hs h0 h1 ((hk 0 h0).trans (hk 1 h1).symm))
    exact hh i (hmem i hi) j (hmem j hj) hi hj u v u' v' hu (hlt _ _ _ huv hS) hv hu' (hlt _ _ _ huv' hS') hv' hS hS'
  refine (ae_ball_iff hTc).2 fun i _ => (ae_ball_iff hTc).2 fun j _ => ?_
  by_cases hok : I.refOk p s (.inl i) ∧ I.refOk p s (.inl j)
  swap
  · exact Eventually.of_forall fun h hi hj => absurd ⟨hi, hj⟩ hok
  obtain ⟨c,z,δ,η,ε⟩ := i
  obtain ⟨c',z',δ',η',ε'⟩ := j
  obtain ⟨⟨-, -, h1, h2, h3, hzV, hU⟩, ⟨-, -, h1', h2', h3', hzV', hU'⟩⟩ := hok
  have hstrip : ∀ (c : ℂ) (r : ℝ), onSphere (win (Metric.ball c r)) ⊆ I.strip → ball c r ⊆ I.openStrip := by
    intro c r h x hx
    obtain ⟨y, hy, e⟩ := h ⟨x, by rwa [Lib.N79_1.points_disc], rfl⟩
    have : y = x := OnePoint.coe_injective e
    exact this ▸ hy
  have hs := hstrip _ _ hU
  have hs' := hstrip _ _ hU'
  rw [Lib.N79_1.points_disc] at hzV hzV'
  have r1 : (δ : ℝ) < η := by exact_mod_cast h1
  have r2 : (η : ℝ) < ε := by exact_mod_cast h2
  have r1' : (δ' : ℝ) < η' := by exact_mod_cast h1'
  have r2' : (η' : ℝ) < ε' := by exact_mod_cast h2'
  have hspec : ∀ (c z : ℂ) (d e ε : ℝ), z ∈ ball c d → d < e → e < ε →
      Reads p.q (win (ball c d)) (win (ball c e)) (win (ball c ε)) z
        (Classical.epsilon (RayVersion p (win (ball c d)) (win (ball c e)) (win (ball c ε)) z)) := by
    intro c z d e ε hz h1 h2
    obtain ⟨F, hFm, -, hFa⟩ := Lib.N79_1.ray_member_of_planeGraph p.q hp.1 hG c z hz h1 h2
    exact Classical.epsilon_spec (p := RayVersion p (win (ball c d)) (win (ball c e)) (win (ball c ε)) z) ⟨F, hFm, hFa⟩
  have hii : ∀ (c : ℂ) (r : ℝ), ball c r ⊆ I.openStrip → 2*r < π → InjOn (localCoord (I.logPoint ∘ value)) (ball c r) := by
    intro c r hsub hr x hx y hy he
    refine hI.inj x (hsub hx) y (hsub hy) he ?_
    have h4 := (Complex.abs_im_le_norm (x - y)).trans_lt
      (show ‖x - y‖ < 2*r by
        rw [← dist_eq_norm, two_mul]
        exact (dist_triangle_right x y c).trans_lt (add_lt_add (mem_ball.1 hx) (mem_ball.1 hy)))
    rw [Complex.sub_im] at h4
    unfold fullTurn
    linarith [Real.pi_pos]
  have hunion : (closedBall c (δ : ℝ) ∩ closedBall c' (δ' : ℝ)).Nonempty →
      InjOn (localCoord (I.logPoint ∘ value)) (ball c (ε : ℝ) ∪ ball c' (ε' : ℝ)) := by
    rintro ⟨w, hw, hw'⟩ x hx y hy he
    have hsub : ball c (ε : ℝ) ∪ ball c' (ε' : ℝ) ⊆ I.openStrip := union_subset hs hs'
    refine hI.inj x (hsub hx) y (hsub hy) he ?_
    have hcc : dist c c' ≤ δ + δ' := (dist_triangle_left c c' w).trans (add_le_add hw hw')
    have key : ∀ v ∈ ball c (ε : ℝ) ∪ ball c' (ε' : ℝ), ∀ v' ∈ ball c (ε : ℝ) ∪ ball c' (ε' : ℝ),
        dist v v' < fullTurn := by
      intro v hv v' hv'
      have e0 : (0 : ℝ) < ε := dist_nonneg.trans_lt ((mem_ball.1 hzV).trans (r1.trans r2))
      have e0' : (0 : ℝ) < ε' := dist_nonneg.trans_lt ((mem_ball.1 hzV').trans (r1'.trans r2'))
      unfold fullTurn
      have hcross : ∀ a ∈ ball c (ε : ℝ), ∀ b ∈ ball c' (ε' : ℝ), dist a b < 2*π := by
        intro a ha b hb
        have := dist_triangle4 a c c' b
        rw [dist_comm c' b] at this
        linarith [mem_ball.1 ha, mem_ball.1 hb, Real.pi_pos]
      rcases hv with hv | hv <;> rcases hv' with hv' | hv'
      · linarith [dist_triangle_right v v' c, mem_ball.1 hv, mem_ball.1 hv', Real.pi_pos]
      · exact hcross _ hv _ hv'
      · rw [dist_comm]; exact hcross _ hv' _ hv
      · linarith [dist_triangle_right v v' c', mem_ball.1 hv, mem_ball.1 hv', Real.pi_pos]
    have h4 := (Complex.abs_im_le_norm (x - y)).trans_lt (show ‖x - y‖ < fullTurn by
      rw [← dist_eq_norm]; exact key x hx y hy)
    rwa [Complex.sub_im] at h4
  have main := ae_noBranch_annulus (q := p.q) (a := c) (z := z) (d := δ) (e := η) (ε := ε) (a' := c') (z' := z')
    (d' := δ') (e' := η') (ε' := ε') hp.1 (pathAngle p s*chi p.q) (N := I.window) (m := I.physicalMean p)
    (φ := localCoord (I.logPoint ∘ value)) (β := fun w => -γ p*(I.diskLift w).im - chi p.q*I.diskTurn w)
    hI.admissible hI.mean hzV r1 r2 hzV' r1' r2' (hI.diff.mono hs) (hI.diff.mono hs')
    (hii _ _ hs h3) (hii _ _ hs' h3') hunion (hI.maps.mono_left hs) (hI.maps.mono_left hs')
    (fun x hx => hI.angle x (hs hx)) (fun x hx => hI.angle x (hs' hx))
    (hspec c z δ η ε hzV r1 r2) (hspec c' z' δ' η' ε' hzV' r1' r2')
  filter_upwards [main] with h hh _ _ u v u' v' hu huv hv hu' huv' hv' hS hS'
  exact hh u v u' v' hu huv hv hu' huv' hv' hS hS'

#print axioms rays_ae

end AnnularCut
end IGBlueprint
end Nc_RaysRoot
end

section
set_option autoImplicit false
noncomputable section Nc_EdgeRoot
open MeasureTheory Set Filter Topology Metric Complex IGBlueprint.Lib.N79_1Nest IGBlueprint.Lib.N79_1Edge
  IGBlueprint.Lib.N79_1Angle
open scoped Real

namespace IGBlueprint
namespace AnnularCut

/-- The facts on a cut used for the lines from the left edge. -/
structure EdgeFacts (p : PairParameters) (I : AnnularCut) : Prop where
  ray : I.RayFacts p
  modulus : 0 < I.modulus
  read : ∀ w ∈ I.openStrip, I.physicalMean p (localCoord (I.logPoint ∘ value) w) - γ p*(I.diskLift w).im
    - chi p.q*I.diskTurn w = I.regularMean p w - γ p*w.im
  bounded : ∃ C, ∀ w ∈ I.openStrip, |I.regularMean p w| ≤ C
  bank : ∀ y : ℝ, (∀ j : ℤ, y ≠ I.driver+fullTurn*j ∧ y ≠ I.force+fullTurn*j) →
    Tendsto (I.regularMean p) (𝓝[I.openStrip] ((y : ℂ)*Complex.I)) (𝓝 (leftHeight p I y+γ p*y))
  far : ∀ y : ℝ, ∀ K ⊆ points I.window, IsCompact K →
    ∀ᶠ w in 𝓝[I.openStrip] ((y : ℂ)*Complex.I), localCoord (I.logPoint ∘ value) w ∉ K

theorem finite_jumps (d m ρ : ℝ) : {t : ℝ | |t+m| < ρ ∧ ∃ j : ℤ, -t = d+fullTurn*j}.Finite := by
  have h2 : (0 : ℝ) < fullTurn := by show (0 : ℝ) < 2*π; positivity
  refine ((Finset.Icc ⌊(m-ρ-d)/fullTurn⌋ ⌈(m+ρ-d)/fullTurn⌉).finite_toSet.image
    fun j : ℤ => -(d+fullTurn*j)).subset ?_
  rintro t ⟨ht, j, hj⟩
  have h := abs_lt.1 ht
  refine ⟨j, Finset.mem_coe.2 (Finset.mem_Icc.2 ⟨?_, ?_⟩), by show -(d+fullTurn*j) = t; linarith⟩
  · have h1 : (m-ρ-d)/fullTurn ≤ j := by
      rw [div_le_iff₀ h2]; linarith [h.2, mul_comm fullTurn (j : ℝ)]
    exact_mod_cast (Int.floor_le _).trans h1
  · have h1 : (j : ℝ) ≤ (m+ρ-d)/fullTurn := by
      rw [le_div_iff₀ h2]; linarith [h.1, mul_comm fullTurn (j : ℝ)]
    exact_mod_cast h1.trans (Int.le_ceil _)

/-- The left heights between two heights are steps. -/
theorem exists_steps (p : PairParameters) (I : AnnularCut) {lo hi : ℝ} (h : lo ≤ hi) :
    ∃ b : Steps, b.valid ∧ ∀ x ∉ b.changes, b.value x = leftHeight p I (max lo (min hi (-x)))+π*chi p.q/2 := by
  classical
  have h2 : (0 : ℝ) < fullTurn := by show (0 : ℝ) < 2*π; positivity
  set m : ℝ := (lo+hi)/2 with hm
  set ρ : ℝ := (hi-lo)/2+1 with hρ
  set J : Set ℝ := {-lo, -hi} ∪ {t : ℝ | |t+m| < ρ ∧ ∃ j : ℤ, -t = I.driver+fullTurn*j} ∪
    {t : ℝ | |t+m| < ρ ∧ ∃ j : ℤ, -t = I.force+fullTurn*j} with hJ
  have hJf : J.Finite := (((Set.finite_singleton _).insert _).union (finite_jumps _ _ _)).union
    (finite_jumps _ _ _)
  refine ⟨⟨fun x => leftHeight p I (max lo (min hi (-x)))+π*chi p.q/2, hJf.toFinset⟩, ?_, fun _ _ => rfl⟩
  intro y hy
  rw [Set.Finite.mem_toFinset] at hy
  simp only [hJ, mem_union, mem_insert_iff, mem_singleton_iff, mem_setOf_eq, not_or] at hy
  obtain ⟨⟨⟨hylo, hyhi⟩, hd⟩, hf⟩ := hy
  have hn : Tendsto (fun z : ℝ => -z) (𝓝 y) (𝓝 (-y)) := continuous_neg.tendsto y
  rcases lt_trichotomy (-y) lo with h1 | h1 | h1
  · filter_upwards [hn.eventually (Iio_mem_nhds h1)] with z hz
    show _ + _ = _ + _
    rw [max_eq_left ((min_le_right _ _).trans hz.le), max_eq_left ((min_le_right _ _).trans h1.le)]
  · exact absurd (show y = -lo by linarith) hylo
  rcases lt_trichotomy (-y) hi with h3 | h3 | h3
  swap
  · exact absurd (show y = -hi by linarith) hyhi
  swap
  · filter_upwards [hn.eventually (Ioi_mem_nhds h3)] with z hz
    show _ + _ = _ + _
    rw [min_eq_left hz.le, min_eq_left h3.le]
  have hin : |y+m| < ρ := by
    rw [abs_lt, hm, hρ]; constructor <;> linarith
  set n : ℤ := ⌊(-y-I.driver)/fullTurn⌋ with hnn
  have hnd : (n : ℝ) ≠ (-y-I.driver)/fullTurn := fun e => by
    rw [eq_div_iff h2.ne'] at e
    exact hd ⟨hin, n, by linarith [mul_comm fullTurn (n : ℝ)]⟩
  have hfl : ∀ᶠ z in 𝓝 y, ⌊(-z-I.driver)/fullTurn⌋ = n := by
    have h4 : (n : ℝ) < (-y-I.driver)/fullTurn := lt_of_le_of_ne (Int.floor_le _) hnd
    have h5 : (-y-I.driver)/fullTurn < n+1 := Int.lt_floor_add_one _
    have hc : Tendsto (fun z : ℝ => (-z-I.driver)/fullTurn) (𝓝 y) (𝓝 ((-y-I.driver)/fullTurn)) :=
      (hn.sub_const _).div_const _
    filter_upwards [hc.eventually (Ioo_mem_nhds h4 h5)] with z hz
    exact Int.floor_eq_iff.2 ⟨hz.1.le, hz.2⟩
  have hfo : -y-fullTurn*n ≠ I.force := fun e => hf ⟨hin, n, by linarith⟩
  have hif : ∀ᶠ z in 𝓝 y, (-z-fullTurn*n < I.force) = (-y-fullTurn*n < I.force) := by
    have hc : Tendsto (fun z : ℝ => -z-fullTurn*n) (𝓝 y) (𝓝 (-y-fullTurn*n)) := hn.sub_const _
    rcases lt_or_gt_of_ne hfo with h4 | h4
    · filter_upwards [hc.eventually (Iio_mem_nhds h4)] with z hz
      exact propext (iff_of_true hz h4)
    · filter_upwards [hc.eventually (Ioi_mem_nhds h4)] with z hz
      exact propext (iff_of_false (not_lt.2 hz.le) (not_lt.2 h4.le))
  filter_upwards [hn.eventually (Ioo_mem_nhds h1 h3), hfl, hif] with z hz hz1 hz2
  show _ + _ = _ + _
  rw [max_eq_right (le_min h hz.1.le), min_eq_right hz.2.le, max_eq_right (le_min h h1.le),
    min_eq_right h3.le]
  simp only [leftHeight, hz1, ← hnn, hz2]

theorem halfDisc_eq (c ε : ℝ) : halfDisc c ε = halfBall (-c) ε := by
  refine TopologicalSpace.Opens.ext ?_
  show interior {ζ : ℂ | 0 < ζ.im ∧ ‖ζ+c‖ < ε} = ball ((-c : ℝ) : ℂ) ε ∩ {z : ℂ | 0 < z.im}
  have e : {ζ : ℂ | 0 < ζ.im ∧ ‖ζ+c‖ < ε} = ball ((-c : ℝ) : ℂ) ε ∩ {z : ℂ | 0 < z.im} := by
    ext z
    rw [mem_inter_iff, mem_ball, dist_eq_norm, ofReal_neg, sub_neg_eq_add]
    exact and_comm
  rw [e]
  exact (isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im)).interior_eq

/-- The chart of the left edge on a half disc of the strip. -/
theorem edge_chart (p : PairParameters) (I : AnnularCut) (hI : I.EdgeFacts p) {m ρ : ℝ} (hρ : ρ ≤ min π I.modulus) :
    let f := fun ζ => localCoord (I.logPoint ∘ value) (-Complex.I*ζ)
    MapsTo (fun ζ => -Complex.I*ζ) (points (halfBall (-m) ρ)) I.openStrip ∧
      DifferentiableOn ℂ f (points (halfBall (-m) ρ)) ∧ InjOn f (points (halfBall (-m) ρ)) ∧
      MapsTo f (points (halfBall (-m) ρ)) (points I.window) ∧
      InnerProductSpace.HarmonicOnNhd (fun ζ => -(-γ p*(I.diskLift (-Complex.I*ζ)).im
        -chi p.q*I.diskTurn (-Complex.I*ζ)+π*chi p.q/2)) (points (halfBall (-m) ρ)) := by
  intro f
  have hre : ∀ ζ : ℂ, (-Complex.I*ζ).re = ζ.im := fun ζ => by simp
  have him : ∀ ζ : ℂ, (-Complex.I*ζ).im = -ζ.re := fun ζ => by simp
  have hn : ∀ ζ ∈ points (halfBall (-m) ρ), ‖ζ+m‖ < ρ := fun ζ hζ => by
    have h := hζ.1
    rwa [mem_ball, dist_eq_norm, ofReal_neg, sub_neg_eq_add] at h
  have hrm : ∀ ζ ∈ points (halfBall (-m) ρ), |ζ.re+m| < ρ := fun ζ hζ =>
    (show |ζ.re+m| ≤ ‖ζ+m‖ by simpa using Complex.abs_re_le_norm (ζ+m)).trans_lt (hn ζ hζ)
  have hS : MapsTo (fun ζ => -Complex.I*ζ) (points (halfBall (-m) ρ)) I.openStrip := by
    intro ζ hζ
    have h1 : ζ.im ≤ ‖ζ+m‖ := by
      have := Complex.im_le_norm (ζ+m)
      rwa [add_im, ofReal_im, add_zero] at this
    show (-Complex.I*ζ).re ∈ Ioo 0 I.modulus
    rw [hre]
    exact ⟨hζ.2, (h1.trans_lt (hn ζ hζ)).trans_le (hρ.trans (min_le_right _ _))⟩
  have hdS : Differentiable ℂ fun ζ : ℂ => -Complex.I*ζ := differentiable_id.const_mul _
  refine ⟨hS, hI.ray.diff.comp hdS.differentiableOn hS, fun x hx y hy e => ?_,
    fun ζ hζ => hI.ray.maps (hS hζ), fun ζ hζ => ?_⟩
  · have h1 : |(-Complex.I*x).im - (-Complex.I*y).im| < fullTurn := by
      rw [him, him]
      show _ < 2*π
      have h2 := abs_lt.1 (hrm x hx)
      have h3 := abs_lt.1 (hrm y hy)
      have h4 := hρ.trans (min_le_left _ _)
      rw [abs_lt]; constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]
    exact mul_left_cancel₀ (neg_ne_zero.2 Complex.I_ne_zero) (hI.ray.inj _ (hS hx) _ (hS hy) e h1)
  · have h1 := IGBlueprint.Lib.N4_1.harmonicAt_comp (hI.ray.angle _ (hS hζ)) (hdS.analyticAt ζ)
    have h2 := h1.neg.sub (InnerProductSpace.harmonicAt_const (x := ζ) (π*chi p.q/2))
    refine (InnerProductSpace.harmonicAt_congr_nhds (Eventually.of_forall fun z => ?_)).1 h2
    show -(-γ p*(I.diskLift (-Complex.I*z)).im - chi p.q*I.diskTurn (-Complex.I*z)) - π*chi p.q/2 = _
    ring

/-- **The law of the edge field** next to the half-plane field with the same steps near by. -/
theorem edge_ac (p : PairParameters) (I : AnnularCut) (hI : I.EdgeFacts p) {m R ρ : ℝ} (hR : 0 < R) (hRρ : R < ρ)
    (hρ : ρ ≤ min π I.modulus) (b : Steps) (hb : b.valid) {G : Set ℝ} (hG : G.Finite)
    (hagree : ∀ t : ℝ, |t+m| < ρ → t ∉ G → b.value t = leftHeight p I (-t)+π*chi p.q/2) :
    Equivalent ((I.gaussian p).map fun h => I.edgeField p h m R) (b.law.map (restrictField (halfDisc m R))) := by
  suffices ∀ D : Window, D = halfBall (-m) R → Equivalent ((I.gaussian p).map fun h =>
      pullAdd D (fun ζ => localCoord (I.logPoint ∘ value) (-Complex.I*ζ))
        (fun ζ => -γ p*(I.diskLift (-Complex.I*ζ)).im-chi p.q*I.diskTurn (-Complex.I*ζ)+π*chi p.q/2) h)
      (b.law.map (restrictField D)) from this _ (halfDisc_eq m R)
  rintro D rfl
  have hbm := IGBlueprint.Lib.N25_6Fin.mean_spec hb
  obtain ⟨hS, hfd, hfi, hfU, ha⟩ := edge_chart p I hI (m := m) hρ
  set f := fun ζ => localCoord (I.logPoint ∘ value) (-Complex.I*ζ) with hf
  set β := fun ζ => -γ p*(I.diskLift (-Complex.I*ζ)).im-chi p.q*I.diskTurn (-Complex.I*ζ)+π*chi p.q/2 with hβ
  have hco : (fun h : Fld I.window => pullAdd (halfBall (-m) R) f β h) =
      coordField (halfBall (-m) R) f (fun ζ => -β ζ) 1 := by
    funext h
    show _ = pullAdd (halfBall (-m) R) f (fun z => -1 * -β z) h
    exact congrArg (fun g => pullAdd (halfBall (-m) R) f g h) (funext fun z => by ring)
  rw [hco]
  have hne : (points I.window).Nonempty := by
    have h0 := hI.modulus
    exact ⟨_, hI.ray.maps (show ((I.modulus/2 : ℝ) : ℂ) ∈ I.openStrip by
      show ((I.modulus/2 : ℝ) : ℂ).re ∈ Ioo 0 I.modulus
      rw [ofReal_re]; exact ⟨by linarith, by linarith⟩)⟩
  set F : Set ℝ := G ∪ {t : ℝ | |t+m| < ρ ∧ ∃ j : ℤ, -t = I.driver+fullTurn*j} ∪
    {t : ℝ | |t+m| < ρ ∧ ∃ j : ℤ, -t = I.force+fullTurn*j} ∪ (b.changes : Set ℝ) with hFdef
  have hF : F.Finite := ((hG.union (finite_jumps _ _ _)).union (finite_jumps _ _ _)).union
    b.changes.finite_toSet
  have hread : ∀ ζ ∈ points (halfBall (-m) ρ), I.physicalMean p (f ζ) - 1 * -β ζ =
      I.regularMean p (-Complex.I*ζ) - γ p*(-ζ.re) + π*chi p.q/2 := by
    intro ζ hζ
    have h1 := hI.read _ (hS hζ)
    have h2 : (-Complex.I*ζ).im = -ζ.re := by simp
    rw [h2] at h1
    show I.physicalMean p (localCoord (I.logPoint ∘ value) (-Complex.I*ζ)) - 1 * -β ζ = _
    simp only [hβ]
    linear_combination h1
  have hnear : ∀ t : ℝ, |t+m| < ρ → ∀ᶠ z in 𝓝[QuantumZipper.H] (t : ℂ), z ∈ points (halfBall (-m) ρ) := by
    intro t ht
    have h1 : (t : ℂ) ∈ ball ((-m : ℝ) : ℂ) ρ := by
      rw [mem_ball, dist_eq_norm, ← ofReal_sub, sub_neg_eq_add, Complex.norm_real, Real.norm_eq_abs]
      exact ht
    filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds h1), self_mem_nhdsWithin]
      with z hz hzH using ⟨hz, hzH⟩
  have hto : ∀ t : ℝ, |t+m| < ρ → Tendsto (fun ζ => -Complex.I*ζ) (𝓝[QuantumZipper.H] (t : ℂ))
      (𝓝[I.openStrip] (((-t : ℝ) : ℂ)*Complex.I)) := by
    intro t ht
    refine tendsto_nhdsWithin_iff.2 ⟨?_, (hnear t ht).mono fun z hz => hS hz⟩
    have h1 : -Complex.I*(t : ℂ) = ((-t : ℝ) : ℂ)*Complex.I := by push_cast; ring
    rw [← h1]
    exact ((continuous_const.mul continuous_id).tendsto _).mono_left nhdsWithin_le_nhds
  refine equivalent_halfBall (x := -m) (ρ := ρ) (ε := R) (σ := 1) (U := I.window) (m := I.physicalMean p)
    (M := b.mean) (a := fun ζ => -β ζ) (f := f) hR hRρ hF ⟨hne, hI.ray.admissible⟩ hI.ray.mean hfd hfi hfU ha
    hbm.1 ?_ ?_ ?_
  · intro t ht K hK hKc
    rw [sub_neg_eq_add] at ht
    exact (hto t ht).eventually (hI.far (-t) K hK hKc)
  · obtain ⟨C, hC⟩ := hI.bounded
    obtain ⟨Cb, hCb⟩ := hbm.2.1
    refine ⟨C + |γ p| * (ρ + |m|) + |π*chi p.q/2| + Cb, fun ζ hζ => ?_⟩
    rw [hread ζ hζ]
    have h1 := hC _ (hS hζ)
    have h2 := hCb ζ hζ.2
    have h3 : |ζ.re| ≤ ρ + |m| := by
      have h4 : |ζ.re + m| ≤ ‖ζ + m‖ := by simpa using Complex.abs_re_le_norm (ζ+m)
      have h5 : ‖ζ+m‖ < ρ := by
        have h := hζ.1
        rwa [mem_ball, dist_eq_norm, ofReal_neg, sub_neg_eq_add] at h
      have h6 := abs_sub (ζ.re+m) m
      rw [add_sub_cancel_right] at h6
      linarith
    have h4 : |γ p * -ζ.re| ≤ |γ p| * (ρ + |m|) := by
      rw [abs_mul, abs_neg]; exact mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
    refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ le_rfl)) h2)
    exact (abs_sub _ _).trans (add_le_add h1 h4)
  · intro t ht htF
    rw [sub_neg_eq_add] at ht
    simp only [hFdef, mem_union, mem_setOf_eq, not_or, Finset.mem_coe] at htF
    obtain ⟨⟨⟨htG, htd⟩, htf⟩, htb⟩ := htF
    have hy : ∀ j : ℤ, -t ≠ I.driver+fullTurn*j ∧ -t ≠ I.force+fullTurn*j := fun j =>
      ⟨fun e => htd ⟨ht, j, e⟩, fun e => htf ⟨ht, j, e⟩⟩
    have h1 := (hI.bank (-t) hy).comp (hto t ht)
    have h2 : Tendsto (fun z : ℂ => γ p*(-z.re)) (𝓝[QuantumZipper.H] (t : ℂ)) (𝓝 (γ p*(-t))) := by
      have h3 : Continuous fun z : ℂ => γ p*(-z.re) := continuous_const.mul Complex.continuous_re.neg
      have h4 := (h3.tendsto (t : ℂ)).mono_left (nhdsWithin_le_nhds (s := QuantumZipper.H))
      rwa [ofReal_re] at h4
    have h5 := ((h1.sub h2).add_const (π*chi p.q/2)).sub (hbm.2.2 t htb)
    rw [show leftHeight p I (-t) + γ p*(-t) - γ p*(-t) + π*chi p.q/2 - b.value t = 0 by
      rw [hagree t ht htG]; ring] at h5
    refine h5.congr' ?_
    filter_upwards [hnear t ht] with z hz
    rw [hread z hz]
    rfl

/-- **Transfer.** What holds for the half-plane field in the half disc holds for the edge field. -/
theorem edge_ae (p : PairParameters) (I : AnnularCut) (hI : I.EdgeFacts p) {m R ρ : ℝ} (hR : 0 < R) (hRρ : R < ρ)
    (hρ : ρ ≤ min π I.modulus) (b : Steps) (hb : b.valid) {G : Set ℝ} (hG : G.Finite)
    (hagree : ∀ t : ℝ, |t+m| < ρ → t ∉ G → b.value t = leftHeight p I (-t)+π*chi p.q/2)
    {Q : Fld (halfDisc m R) → Prop} (h : ∀ᵐ h' ∂b.law, Q (restrictField (halfDisc m R) h')) :
    ∀ᵐ h ∂I.gaussian p, Q (I.edgeField p h m R) := by
  have hac := edge_ac p I hI hR hRρ hρ b hb hG hagree
  have hbm := IGBlueprint.Lib.N25_6Fin.mean_spec hb
  have hb1 : IsProbabilityMeasure b.law := IGBlueprint.Lib.N25_2.isProbabilityMeasure_gffLaw
    (LQGMetric.zbAdmissible_of_subset_H (U := hWin) subset_rfl)
    (ContinuousOn.locallyIntegrableOn (fun z hz => (hbm.1 z hz).1.continuousAt.continuousWithinAt)
      QuantumZipper.isOpen_H.measurableSet)
  have hle : halfDisc m R ≤ hWin := fun z hz => by
    rw [halfDisc_eq] at hz
    exact hz.2
  have hrm : Measurable (restrictField (U := hWin) (halfDisc m R)) :=
    IGBlueprint.Lib.N25_2.measurable_restrictField hle
  have : StandardBorelSpace (Fld hWin) := LQGMetric.standardBorelSpace_distOn hWin
  have : StandardBorelSpace (Fld (halfDisc m R)) := LQGMetric.standardBorelSpace_distOn _
  have : Nonempty (Fld hWin) := ⟨0⟩
  have hq := IGBlueprint.Lib.N79_1Angle.ae_map_of_ae hrm h
  have haem : AEMeasurable (fun h => I.edgeField p h m R) (I.gaussian p) := by
    obtain ⟨-, hfd, hfi, hfU, ha⟩ := edge_chart p I hI (m := m) (ρ := R) (hRρ.le.trans hρ)
    rw [← halfDisc_eq] at hfd hfi hfU ha
    refine (IGBlueprint.Lib.N25_6.measurable_pullAdd_window hfd hfi hfU ?_).aemeasurable
    refine (ContinuousOn.neg fun z hz => (ha z hz).1.continuousAt.continuousWithinAt).congr fun z _ => ?_
    exact (neg_neg _).symm
  exact ae_of_ae_map haem (hac.1.ae_le hq)

/-- The words on one half-plane field which give the lines from the left edge. -/
structure EdgeWords (p : PairParameters) (I : AnnularCut) (s : Bool) : Prop where
  /-- every line has its measurable version in the half disc -/
  member : ∀ c ε y, I.refOk p s (.inr (c,ε,y)) → ∃ F, I.EdgeVersion p s c ε y F
  /-- E1 -/
  simple : ∀ c ε : ℚ, ∀ y : ℝ, I.refOk p s (.inr (c,ε,y)) → ∀ᵐ h ∂(I.edgeSteps p c ε).law,
    (((I.edgeSteps p c ε).line p.q (-y) (pathAngle p s) h).through (halfD c ε)ᶜ).Simple
  /-- T: the version in the half disc depends only on the steps near by -/
  trans : ∀ b b' : Steps, b.valid → b'.valid → ∀ c ε x θ : ℝ, 0 < ε → 2*ε < π →
    (b.word p.q x θ).ready → |x+c| < ε →
    (∀ t ∈ Icc (-c-2*ε) (-c+2*ε), t ∉ b.changes → t ∉ b'.changes → b.value t = b'.value t) →
    ∀ F : Fld (halfDisc c ε) → Curve, Measurable F →
    (∀ᵐ h ∂b.law, F (restrictField (halfDisc c ε) h) = (b.line p.q x θ h).through (halfD c ε)ᶜ) →
    ∀ᵐ h ∂b'.law, F (restrictField (halfDisc c ε) h) = (b'.line p.q x θ h).through (halfD c ε)ᶜ
  /-- E3 -/
  noBranch : ∀ b : Steps, b.valid → ∀ x x' θ : ℝ, ∀ᵐ h ∂b.law, ∀ S S' : Set Sph,
    ((b.line p.q x θ h).through S).Simple → ((b.line p.q x' θ h).through S').Simple →
    NoBranch ((b.line p.q x θ h).through S) ((b.line p.q x' θ h).through S')
  /-- E4 -/
  start : ∀ b : Steps, b.valid → ∀ x θ : ℝ, ∀ᵐ h ∂b.law, ∀ a ε a' ε' : ℝ, |x+a| < ε → |x+a'| < ε' →
    ((b.line p.q x θ h).through (halfD a ε)ᶜ).run 0 = pt (x : ℂ) ∧
      ∃ u ∈ Ioc (0 : ℝ) 1, ∃ v ∈ Ioc (0 : ℝ) 1,
        ((b.line p.q x θ h).through (halfD a ε)ᶜ).run '' Icc 0 u =
          ((b.line p.q x θ h).through (halfD a' ε')ᶜ).run '' Icc 0 v

/-- The line of an index, before the rotation. -/
def rawLine (p : PairParameters) (I : AnnularCut) (s : Bool) (c ε y : ℝ) (h : Fld I.window) : Curve :=
  Classical.epsilon (I.EdgeVersion p s c ε y) (I.edgeField p h c ε)

theorem edgeSteps_spec (p : PairParameters) (I : AnnularCut) (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (I.edgeSteps p c ε).valid ∧ ∀ x ∉ (I.edgeSteps p c ε).changes, (I.edgeSteps p c ε).value x =
      leftHeight p I (max (c-2*ε) (min (c+2*ε) (-x)))+π*chi p.q/2 :=
  Classical.epsilon_spec (p := fun b : Steps => b.valid ∧ ∀ x : ℝ, x ∉ b.changes →
    b.value x = leftHeight p I (max (c-2*ε) (min (c+2*ε) (-x)))+π*chi p.q/2)
    (exists_steps p I (by linarith))

theorem rot_start_pt (y : ℝ) : rot (pt ((-y : ℝ) : ℂ)) = pt ((y : ℂ)*Complex.I) := by
  rw [rot_pt]
  congr 1
  push_cast
  ring

/-- **One line.** Its version is simple, starts at its root and stays in the closed half disc. -/
theorem line_ae (p : PairParameters) (I : AnnularCut) (hI : I.EdgeFacts p) (s : Bool) (w : I.EdgeWords p s)
    (c ε : ℚ) (y : ℝ) (hok : I.refOk p s (.inr (c,ε,y))) :
    ∀ᵐ h ∂I.gaussian p, (I.rawLine p s c ε y h).Simple ∧ (I.rawLine p s c ε y h).run 0 = pt ((-y : ℝ) : ℂ) ∧
      ∀ t ∈ unitInterval, (I.rawLine p s c ε y h).run t ∈ pt '' closedBall (-((c : ℝ) : ℂ)) ε := by
  obtain ⟨hε, h2, hy, -, -⟩ := id hok
  have hε' : (0 : ℝ) < ε := by exact_mod_cast hε
  have hF := Classical.epsilon_spec (w.member c ε y hok)
  set F := Classical.epsilon (I.EdgeVersion p s c ε y) with hFd
  have hb := edgeSteps_spec p I c hε'
  have hx : |(-y) + (c : ℝ)| < ε := by rwa [show (-y) + (c : ℝ) = -(y - c) by ring, abs_neg]
  refine edge_ae p I hI (m := c) (R := ε) (ρ := 2*(ε : ℝ)) hε' (by linarith) h2.le _ hb.1
    (G := ((I.edgeSteps p c ε).changes : Set ℝ)) (Finset.finite_toSet _) (fun t ht htG => ?_)
    (Q := fun x => (F x).Simple ∧ (F x).run 0 = pt ((-y : ℝ) : ℂ) ∧
      ∀ t ∈ unitInterval, (F x).run t ∈ pt '' closedBall (-((c : ℝ) : ℂ)) ε) ?_
  · have h3 := abs_lt.1 ht
    rw [hb.2 t htG, min_eq_right (by linarith [h3.1]), max_eq_right (by linarith [h3.2])]
  · filter_upwards [hF.2, w.simple c ε y hok, w.start _ hb.1 (-y) (pathAngle p s)] with h h1 h3 h4
    have h0 := (h4 c ε c ε hx hx).1
    rw [h1]
    exact ⟨h3, h0, through_mem hx h0⟩

/-- **Two lines** whose half discs overlap: no branching, and from one height they begin together. -/
theorem pair_ae (p : PairParameters) (I : AnnularCut) (hI : I.EdgeFacts p) (s : Bool) (w : I.EdgeWords p s)
    (c ε : ℚ) (y : ℝ) (c' ε' : ℚ) (y' : ℝ) (hok : I.refOk p s (.inr (c,ε,y))) (hok' : I.refOk p s (.inr (c',ε',y')))
    (hov : |(c : ℝ) - c'| < ε + ε') :
    ∀ᵐ h ∂I.gaussian p, (I.rawLine p s c ε y h).Simple → (I.rawLine p s c' ε' y' h).Simple →
      NoBranch (I.rawLine p s c ε y h) (I.rawLine p s c' ε' y' h) ∧
      (y' = y → ∃ u ∈ Ioc (0 : ℝ) 1, ∃ v ∈ Ioc (0 : ℝ) 1,
        (I.rawLine p s c ε y h).run '' Icc 0 u = (I.rawLine p s c' ε' y' h).run '' Icc 0 v) := by
  obtain ⟨hε, h2, hy, -, hrd⟩ := id hok
  obtain ⟨hε', h2', hy', -, hrd'⟩ := id hok'
  have hxc : |(-y) + (c : ℝ)| < ε := by rwa [show (-y) + (c : ℝ) = -(y - c) by ring, abs_neg]
  have hxc' : |(-y') + (c' : ℝ)| < ε' := by rwa [show (-y') + (c' : ℝ) = -(y' - c') by ring, abs_neg]
  have e0 : (0 : ℝ) < ε := by exact_mod_cast hε
  have e0' : (0 : ℝ) < ε' := by exact_mod_cast hε'
  have hF := Classical.epsilon_spec (w.member c ε y hok)
  have hF' := Classical.epsilon_spec (w.member c' ε' y' hok')
  set F := Classical.epsilon (I.EdgeVersion p s c ε y) with hFd
  set F' := Classical.epsilon (I.EdgeVersion p s c' ε' y') with hFd'
  set lo := min ((c : ℝ) - ε) (c' - ε') with hlo
  set hi := max ((c : ℝ) + ε) (c' + ε') with hhi
  set m := (lo + hi)/2 with hm
  set R := (hi - lo)/2 with hR
  have l1 : lo ≤ (c : ℝ) - ε := min_le_left _ _
  have l2 : lo ≤ (c' : ℝ) - ε' := min_le_right _ _
  have u1 : (c : ℝ) + ε ≤ hi := le_max_left _ _
  have u2 : (c' : ℝ) + ε' ≤ hi := le_max_right _ _
  have hR0 : 0 < R := by rw [hR]; linarith
  have hπ := min_le_left π I.modulus
  have hsum : (ε : ℝ) + ε' < min π I.modulus := by linarith
  have hRs : R < ε + ε' := by
    have h3 := abs_lt.1 hov
    rw [hR, hlo, hhi]
    rcases max_cases ((c : ℝ) + ε) (c' + ε') with ⟨a, _⟩ | ⟨a, _⟩ <;>
      rcases min_cases ((c : ℝ) - ε) (c' - ε') with ⟨b, _⟩ | ⟨b, _⟩ <;> rw [a, b] <;> linarith [h3.1, h3.2]
  have hRm : R < min π I.modulus := hRs.trans hsum
  -- one half disc contains both
  have hcm : |(c : ℝ) - m| + ε ≤ R := by
    have : |(c : ℝ) - m| ≤ R - ε := abs_le.2 ⟨by rw [hm, hR]; linarith, by rw [hm, hR]; linarith⟩
    linarith
  have hcm' : |(c' : ℝ) - m| + ε' ≤ R := by
    have : |(c' : ℝ) - m| ≤ R - ε' := abs_le.2 ⟨by rw [hm, hR]; linarith, by rw [hm, hR]; linarith⟩
    linarith
  have hsub : ∀ {d δ : ℝ}, |d - m| + δ ≤ R → halfDisc d δ ≤ halfDisc m R := by
    intro d δ h z hz
    rw [halfDisc_eq] at hz ⊢
    refine ⟨?_, hz.2⟩
    have h1 := hz.1
    rw [mem_ball, dist_eq_norm, ofReal_neg, sub_neg_eq_add] at h1 ⊢
    have h3 : ‖z + (m : ℂ)‖ ≤ ‖z + (d : ℂ)‖ + |d - m| := by
      have h4 := norm_sub_le (z + (d : ℂ)) ((d : ℂ) - m)
      rwa [show z + (d : ℂ) - ((d : ℂ) - m) = z + m by ring, ← ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs] at h4
    linarith
  -- one set of steps agrees with both
  have hπ0 := Real.pi_pos
  obtain ⟨b, hb, hbv⟩ := exists_steps p I (lo := m - 2*π) (hi := m + 2*π) (by linarith)
  have hag : ∀ t : ℝ, |t + m| < 2*π → t ∉ b.changes → b.value t = leftHeight p I (-t)+π*chi p.q/2 := by
    intro t ht htb
    have h3 := abs_lt.1 ht
    rw [hbv t htb, min_eq_right (by linarith [h3.1]), max_eq_right (by linarith [h3.2])]
  have htr : ∀ d δ : ℚ, 0 < (δ : ℝ) → 2*(δ : ℝ) < π → |(d : ℝ) - m| + δ ≤ R → ∀ t ∈ Icc (-(d : ℝ) - 2*δ) (-(d : ℝ) + 2*δ),
      t ∉ (I.edgeSteps p d δ).changes → t ∉ b.changes → (I.edgeSteps p d δ).value t = b.value t := by
    intro d δ hδ hδ2 hdm t ht ht1 ht2
    have h3 := abs_le.1 (show |(d : ℝ) - m| ≤ R - δ by linarith)
    rw [(edgeSteps_spec p I d hδ).2 t ht1, hag t (abs_lt.2 ⟨by linarith [ht.1, h3.2], by linarith [ht.2, h3.1]⟩) ht2,
      min_eq_right (by linarith [ht.1]), max_eq_right (by linarith [ht.2])]
  have hv := w.trans _ b (edgeSteps_spec p I c e0).1 hb c ε (-y) (pathAngle p s) e0 (by linarith) hrd hxc
    (htr c ε e0 (by linarith) hcm) F hF.1 hF.2
  have hv' := w.trans _ b (edgeSteps_spec p I c' e0').1 hb c' ε' (-y') (pathAngle p s) e0' (by linarith) hrd' hxc'
    (htr c' ε' e0' (by linarith) hcm') F' hF'.1 hF'.2
  set Q : Fld (halfDisc m R) → Prop := fun X =>
    (F (restrictField (halfDisc c ε) X)).Simple → (F' (restrictField (halfDisc c' ε') X)).Simple →
      NoBranch (F (restrictField (halfDisc c ε) X)) (F' (restrictField (halfDisc c' ε') X)) ∧
      (y' = y → ∃ u ∈ Ioc (0 : ℝ) 1, ∃ v ∈ Ioc (0 : ℝ) 1,
        (F (restrictField (halfDisc c ε) X)).run '' Icc 0 u =
          (F' (restrictField (halfDisc c' ε') X)).run '' Icc 0 v) with hQ
  have hQb : ∀ᵐ h ∂b.law, Q (restrictField (halfDisc m R) h) := by
    filter_upwards [hv, hv', w.noBranch b hb (-y) (-y') (pathAngle p s),
      w.start b hb (-y) (pathAngle p s)] with h h1 h3 h4 h5
    have r : ∀ d δ : ℝ, halfDisc d δ ≤ halfDisc m R →
        restrictField (halfDisc d δ) (restrictField (halfDisc m R) h) = restrictField (halfDisc d δ) h := by
      intro d δ hle
      have hR' : halfDisc m R ≤ hWin := fun z hz => by
        rw [halfDisc_eq] at hz
        exact hz.2
      refine DFunLike.ext _ _ fun φ => ?_
      rw [IGBlueprint.Lib.N2_3R.restrictField_apply hle, IGBlueprint.Lib.N2_3R.restrictField_apply hR',
        IGBlueprint.Lib.N2_3R.restrictField_apply (hle.trans hR')]
      have e : (asTest (halfDisc m R) φ : ℂ → ℝ) = φ := funext (IGBlueprint.Lib.N4_7.asTest_apply hle φ)
      rw [e]
    simp only [hQ, r _ _ (hsub hcm), r _ _ (hsub hcm'), h1, h3]
    intro hs hs'
    refine ⟨h4 _ _ hs hs', fun e => ?_⟩
    subst e
    exact (h5 c ε c' ε' (by rwa [show (-y') + (c : ℝ) = -(y' - c) by ring, abs_neg])
      (by rwa [show (-y') + (c' : ℝ) = -(y' - c') by ring, abs_neg])).2
  have hQg := edge_ae p I hI (m := m) (R := R) (ρ := min π I.modulus) hR0 hRm le_rfl b hb
    (G := (b.changes : Set ℝ)) (Finset.finite_toSet _)
    (fun t ht htb => hag t (ht.trans_le (by linarith)) htb) (Q := Q) hQb
  have hres : ∀ d δ : ℝ, halfDisc d δ ≤ halfDisc m R → ∀ h : Fld I.window,
      restrictField (halfDisc d δ) (I.edgeField p h m R) = I.edgeField p h d δ := by
    intro d δ hle h
    obtain ⟨-, hfd, hfi, hfU, ha⟩ := edge_chart p I hI (m := m) (ρ := R) hRm.le
    rw [← halfDisc_eq] at hfd hfi hfU ha
    refine IGBlueprint.Lib.N21_2.restrictField_pullAdd hle hfd hfi hfU ?_ h
    refine (ContinuousOn.neg fun z hz => (ha z hz).1.continuousAt.continuousWithinAt).congr fun z _ => ?_
    exact (neg_neg _).symm
  filter_upwards [hQg] with h h1
  simp only [hQ, hres _ _ (hsub hcm), hres _ _ (hsub hcm')] at h1
  exact h1

/-- **I1 (lines), I3 and I4** for almost every field. -/
theorem lines_ae (p : PairParameters) (I : AnnularCut) (hI : I.EdgeFacts p) (s : Bool) (w : I.EdgeWords p s) :
    ∀ᵐ h ∂I.gaussian p,
      (∀ i, I.refOk p s (.inr i) → (I.refLine p h s (.inr i)).Simple) ∧
      (∀ i j, I.refOk p s (.inr i) → I.refOk p s (.inr j) →
        NoBranch (I.refLine p h s (.inr i)) (I.refLine p h s (.inr j))) ∧
      (∀ c ε c' ε' : ℚ, I.refOk p s (.inr (c,ε,I.startHeight s)) → I.refOk p s (.inr (c',ε',I.startHeight s)) →
        (I.edgeLine p s c ε (I.startHeight s) h).run 0 = I.start s ∧
          ∃ u ∈ Ioc (0 : ℝ) 1, ∃ v ∈ Ioc (0 : ℝ) 1,
            (I.edgeLine p s c ε (I.startHeight s) h).run '' Icc 0 u =
              (I.edgeLine p s c' ε' (I.startHeight s) h).run '' Icc 0 v) := by
  set T : Set (ℚ × ℚ × ℝ) := univ ×ˢ (univ ×ˢ insert (I.startHeight s) (range ((↑) : ℚ → ℝ))) with hT
  have hTc : T.Countable := countable_univ.prod (countable_univ.prod ((countable_range _).insert _))
  have hmem : ∀ c ε : ℚ, ∀ y : ℝ, I.refOk p s (.inr (c,ε,y)) → ((c,ε,y) : ℚ × ℚ × ℝ) ∈ T := by
    intro c ε y hok
    refine ⟨mem_univ _, mem_univ _, ?_⟩
    rcases hok.2.2.2.1 with h | ⟨x, hx⟩
    · exact Or.inl h
    · exact Or.inr ⟨x, hx.symm⟩
  have h1 : ∀ᵐ h ∂I.gaussian p, ∀ i ∈ T, I.refOk p s (.inr i) →
      (I.rawLine p s i.1 i.2.1 i.2.2 h).Simple ∧ (I.rawLine p s i.1 i.2.1 i.2.2 h).run 0 = pt ((-i.2.2 : ℝ) : ℂ) ∧
      ∀ t ∈ unitInterval, (I.rawLine p s i.1 i.2.1 i.2.2 h).run t ∈
        pt '' closedBall (-((i.1 : ℝ) : ℂ)) i.2.1 := by
    refine (ae_ball_iff hTc).2 fun i _ => ?_
    by_cases hok : I.refOk p s (.inr i)
    · filter_upwards [line_ae p I hI s w i.1 i.2.1 i.2.2 hok] with h hh _ using hh
    · exact Eventually.of_forall fun _ h => absurd h hok
  have h2 : ∀ᵐ h ∂I.gaussian p, ∀ i ∈ T, ∀ j ∈ T, I.refOk p s (.inr i) → I.refOk p s (.inr j) →
      |(i.1 : ℝ) - j.1| < i.2.1 + j.2.1 →
      (I.rawLine p s i.1 i.2.1 i.2.2 h).Simple → (I.rawLine p s j.1 j.2.1 j.2.2 h).Simple →
      NoBranch (I.rawLine p s i.1 i.2.1 i.2.2 h) (I.rawLine p s j.1 j.2.1 j.2.2 h) ∧
      (j.2.2 = i.2.2 → ∃ u ∈ Ioc (0 : ℝ) 1, ∃ v ∈ Ioc (0 : ℝ) 1,
        (I.rawLine p s i.1 i.2.1 i.2.2 h).run '' Icc 0 u = (I.rawLine p s j.1 j.2.1 j.2.2 h).run '' Icc 0 v) := by
    refine (ae_ball_iff hTc).2 fun i _ => (ae_ball_iff hTc).2 fun j _ => ?_
    by_cases hok : I.refOk p s (.inr i) ∧ I.refOk p s (.inr j) ∧ |(i.1 : ℝ) - j.1| < i.2.1 + j.2.1
    · filter_upwards [pair_ae p I hI s w i.1 i.2.1 i.2.2 j.1 j.2.1 j.2.2 hok.1 hok.2.1 hok.2.2]
        with h hh _ _ _ using hh
    · exact Eventually.of_forall fun _ a b c => absurd ⟨a, b, c⟩ hok
  filter_upwards [h1, h2] with h g1 g2
  -- the reference line is the rotated version
  have hmap : ∀ c ε : ℚ, ∀ y : ℝ, I.refOk p s (.inr (c,ε,y)) →
      I.refLine p h s (.inr (c,ε,y)) = (I.rawLine p s c ε y h).map rot := by
    intro c ε y hok
    have h3 := g1 _ (hmem c ε y hok) hok
    exact map_eq_rot fun t ht => ne_infty_of_mem (h3.2.2 t ht)
  refine ⟨fun ⟨c, ε, y⟩ hok => ?_, fun ⟨c, ε, y⟩ ⟨c', ε', y'⟩ hok hok' => ?_,
    fun c ε c' ε' hok hok' => ?_⟩
  · rw [hmap c ε y hok]
    exact rot_simple (g1 _ (hmem c ε y hok) hok).1
  · rw [hmap c ε y hok, hmap c' ε' y' hok']
    have a := g1 _ (hmem c ε y hok) hok
    have a' := g1 _ (hmem c' ε' y' hok') hok'
    refine noBranch_rot a.1 a'.1 ?_
    by_cases hov : |(c : ℝ) - c'| < ε + ε'
    · exact (g2 _ (hmem c ε y hok) _ (hmem c' ε' y' hok') hok hok' hov a.1 a'.1).1
    · exact noBranch_of_subsingleton a.1 a.2.2 a'.2.2 (subsingleton_discs (not_lt.1 hov))
  · have a := g1 _ (hmem c ε _ hok) hok
    have a' := g1 _ (hmem c' ε' _ hok') hok'
    have hov : |(c : ℝ) - c'| < ε + ε' := by
      have k := abs_lt.1 hok.2.2.1
      have k' := abs_lt.1 hok'.2.2.1
      rw [abs_lt]; constructor <;> linarith [k.1, k.2, k'.1, k'.2]
    have b := (g2 _ (hmem c ε _ hok) _ (hmem c' ε' _ hok') hok hok' hov a.1 a'.1).2 rfl
    have e : I.edgeLine p s c ε (I.startHeight s) h = (I.rawLine p s c ε (I.startHeight s) h).map rot :=
      hmap c ε _ hok
    have e' : I.edgeLine p s c' ε' (I.startHeight s) h = (I.rawLine p s c' ε' (I.startHeight s) h).map rot :=
      hmap c' ε' _ hok'
    rw [e, e']
    refine ⟨?_, begin_rot a.1 a'.1 b⟩
    rw [rot_start a.1, a.2.1, rot_start_pt]
    cases s <;> rfl

end AnnularCut
end IGBlueprint
end Nc_EdgeRoot
end

section
set_option autoImplicit false
noncomputable section Nc_CutRoot
open MeasureTheory Set Filter Topology Metric Complex IGBlueprint.Lib.N79_1Cut
open scoped Real

namespace IGBlueprint

/-- A uniformization of `pt '' A` onto a region without the point at infinity, read in the plane. -/
theorem uniformization_coord {f : SphereMap} {A : Set ℂ} {V : Region} (h : IsUniformization f (pt '' A) V)
    (hp : pole ∉ V) :
    DifferentiableOn ℂ (localCoord f) A ∧ InjOn (localCoord f) A ∧ (∀ u ∈ A, f (pt u) = pt (localCoord f u)) ∧
      localCoord f '' A = pt ⁻¹' V := by
  obtain ⟨-, -, hb, -, hd⟩ := h
  have hpt : ∀ u ∈ A, f (pt u) = pt (localCoord f u) := fun u hu => by
    have h1 : f (pt u) ≠ OnePoint.infty := fun e => by
      have h2 := hb.mapsTo (mem_image_of_mem pt hu)
      rw [e] at h2
      exact hp h2
    obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 h1
    show f (pt u) = pt (value (f (pt u)))
    rw [← hz]
    rfl
  have inj : Function.Injective pt := OnePoint.coe_injective
  refine ⟨fun u hu => ?_, fun x hx y hy e => ?_, hpt, Subset.antisymm ?_ ?_⟩
  · have h1 : f (pt u) ≠ pole := by
      rw [hpt u hu]
      exact OnePoint.coe_ne_infty _
    exact (hd u (mem_image_of_mem pt hu) h1).differentiableWithinAt
  · exact inj (hb.injOn (mem_image_of_mem pt hx) (mem_image_of_mem pt hy) (by rw [hpt x hx, hpt y hy, e]))
  · rintro _ ⟨u, hu, rfl⟩
    show pt (localCoord f u) ∈ V
    rw [← hpt u hu]
    exact hb.mapsTo (mem_image_of_mem pt hu)
  · intro z hz
    obtain ⟨_, ⟨u, hu, rfl⟩, e⟩ := hb.surjOn hz
    exact ⟨u, hu, inj ((hpt u hu).symm.trans e)⟩

namespace AnnularCut

/-- The facts on a marked cut which need nothing about its field. -/
structure ChartFacts (I : AnnularCut) : Prop where
  admissible : LQGMetric.ZBAdmissible I.window
  diff : DifferentiableOn ℂ (localCoord (I.logPoint ∘ value)) I.openStrip
  inj : ∀ x ∈ I.openStrip, ∀ y ∈ I.openStrip, localCoord (I.logPoint ∘ value) x = localCoord (I.logPoint ∘ value) y →
    |x.im - y.im| < fullTurn → x = y
  maps : MapsTo (localCoord (I.logPoint ∘ value)) I.openStrip (points I.window)
  modulus : 0 < I.modulus
  far : ∀ y : ℝ, ∀ K ⊆ points I.window, IsCompact K →
    ∀ᶠ w in 𝓝[I.openStrip] ((y : ℂ)*Complex.I), localCoord (I.logPoint ∘ value) w ∉ K

theorem chartFacts (I : AnnularCut) (hI : I.marked) : I.ChartFacts := by
  obtain ⟨hgood, hfill, hfc, hm, hext, -, -, -, -⟩ := hI
  obtain ⟨hp1, -, -, hψ, -⟩ := hgood
  set s := Real.exp (-I.modulus) with hs
  have hs0 : 0 < s := Real.exp_pos _
  have hs1 : s < 1 := Real.exp_lt_one_iff.2 (by linarith)
  -- the point at infinity is on the paths
  have hpo : pole ∉ I.outer.region := fun h => by
    have h1 : pole ∈ (I.outer.paths.1.trace ∪ I.outer.paths.2.trace)ᶜ := connectedComponentIn_subset _ _ h
    exact h1 (Or.inl ⟨1, ⟨zero_le_one, le_rfl⟩, hp1⟩)
  have hpr : pole ∉ I.region := fun h => hpo h.1
  have hext' : IsUniformization I.map (pt '' shell s) I.region := hext.1
  obtain ⟨hgd, hgi, hgpt, hgim⟩ := uniformization_coord hext' hpr
  obtain ⟨hkd, hki, hkpt, hkim⟩ := uniformization_coord (A := ball (0 : ℂ) 1) (V := I.outer.region) hψ.1 hpo
  have hop : IsOpen (pt ⁻¹' I.region) := hext'.2.1.1.preimage OnePoint.continuous_coe
  have hpw : points I.window = pt ⁻¹' I.region := hop.interior_eq
  -- the stub lies in the removed set
  have hsf : I.stub.trace ⊆ I.fill := fun x hx h => connectedComponentIn_subset _ _ h hx
  have htop : OnePoint.infty ∉ I.stub.trace := fun h => hpo (hfill (hsf h))
  have hne : ¬I.stub.trace.Subsingleton := by
    intro hsub
    have h0 : I.stub.run 0 ∈ I.stub.trace := ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    obtain ⟨x, hx⟩ := OnePoint.ne_infty_iff_exists.1
      (show I.stub.run 0 ≠ OnePoint.infty from fun e => htop (e ▸ h0))
    have htr : I.stub.trace = {pt x} := hsub.eq_singleton_of_mem (by rw [show pt x = I.stub.run 0 from hx]; exact h0)
    have hcon : IsPreconnected ({pt x}ᶜ : Set Sph) := by
      have h1 : IsPreconnected (pt '' {x}ᶜ) :=
        (isConnected_compl_singleton_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num) x).isPreconnected.image
          _ OnePoint.continuous_coe.continuousOn
      refine h1.subset_closure ?_ ?_
      · rintro _ ⟨z, hz, rfl⟩ e
        exact hz (OnePoint.coe_injective e)
      · have h2 : Dense (pt '' ({x}ᶜ : Set ℂ)) :=
          OnePoint.denseRange_coe.dense_image OnePoint.continuous_coe (dense_compl_singleton x)
        rw [h2.closure_eq]
        exact subset_univ _
    have hF : I.fill = {pt x} := by
      show (connectedComponentIn I.stub.traceᶜ pole)ᶜ = {pt x}
      have hpx : pole ∈ ({pt x}ᶜ : Set Sph) := (OnePoint.infty_ne_coe x)
      rw [htr, Subset.antisymm (connectedComponentIn_subset _ _)
        (hcon.subset_connectedComponentIn hpx Subset.rfl), compl_compl]
    have hxo : pt x ∈ I.outer.region := hfill (by rw [hF]; rfl)
    obtain ⟨b, hb, hbx⟩ : x ∈ localCoord I.outer.diskChart '' ball (0 : ℂ) 1 := by rw [hkim]; exact hxo
    refine not_puncture hs0 hs1 hgd hgi hkd hki hb ?_
    rw [hgim, hki.image_sdiff_subset (singleton_subset_iff.2 hb), hkim, image_singleton, hbx]
    ext z
    show pt z ∈ I.outer.region \ I.fill ↔ pt z ∈ I.outer.region ∧ z ∉ ({x} : Set ℂ)
    rw [hF]
    exact and_congr Iff.rfl (not_congr OnePoint.coe_eq_coe)
  have hS : ∀ w ∈ I.openStrip, Complex.exp (w - (I.modulus : ℂ)) ∈ shell s := by
    intro w hw
    have h1 : w.re ∈ Ioo 0 I.modulus := hw
    show s < ‖Complex.exp (w - (I.modulus : ℂ))‖ ∧ ‖Complex.exp (w - (I.modulus : ℂ))‖ < 1
    rw [Complex.norm_exp, sub_re, ofReal_re, hs, Real.exp_lt_exp, Real.exp_lt_one_iff]
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have hde : Differentiable ℂ fun w : ℂ => Complex.exp (w - (I.modulus : ℂ)) :=
    (differentiable_id.sub_const _).cexp
  refine ⟨?_, ?_, fun x hx y hy e h => ?_, fun w hw => ?_, hm, fun y K hK hKc => ?_⟩
  · refine zbAdmissible_of_curve htop hne fun z hz ht => ?_
    rw [hpw] at hz
    exact hz.2 (hsf ht)
  · exact hgd.comp hde.differentiableOn hS
  · have h1 := hgi (hS x hx) (hS y hy) e
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
    have h2 : x.im - y.im = n * (2*π) := by
      have h3 := congrArg Complex.im hn
      simp [sub_im, add_im, mul_im] at h3
      linarith
    have h4 : n = 0 := by
      have h5 : |(n : ℝ)| * (2*π) < 1 * (2*π) := by
        rw [one_mul, ← abs_of_pos (show (0 : ℝ) < 2*π by positivity), ← abs_mul,
          abs_of_pos (show (0 : ℝ) < 2*π by positivity), ← h2]
        exact h
      have h6 : |(n : ℝ)| < 1 := lt_of_mul_lt_mul_right h5 (by positivity)
      have h7 : |n| < 1 := by exact_mod_cast h6
      exact Int.abs_lt_one_iff.1 h7
    rw [h4, Int.cast_zero, zero_mul, add_zero] at hn
    exact sub_left_injective hn
  · rw [hpw, ← hgim]
    exact ⟨_, hS w hw, rfl⟩
  · rw [hpw, ← hgim] at hK
    refine eventually_notMem (isOpen_shell s) hgd hgi hKc hK
      (x := Complex.exp ((y : ℂ)*Complex.I - (I.modulus : ℂ)))
      ((hde.continuous.tendsto _).mono_left nhdsWithin_le_nhds) (fun hx => ?_)
      (eventually_nhdsWithin_of_forall hS)
    have h1 := hx.1
    rw [Complex.norm_exp, sub_re, ofReal_re] at h1
    simp [hs] at h1

theorem rayFacts_of_marked (p : PairParameters) (I : AnnularCut) (hI : I.marked)
    (hmean : InnerProductSpace.HarmonicOnNhd (I.physicalMean p) (points I.window))
    (hangle : InnerProductSpace.HarmonicOnNhd (fun w => -γ p*(I.diskLift w).im - chi p.q*I.diskTurn w)
      I.openStrip) : I.RayFacts p :=
  have h := I.chartFacts hI
  ⟨h.admissible, hmean, h.diff, h.inj, h.maps, hangle⟩

theorem edgeFacts_of_marked (p : PairParameters) (I : AnnularCut) (hI : I.marked) (hray : I.RayFacts p)
    (hread : ∀ w ∈ I.openStrip, I.physicalMean p (localCoord (I.logPoint ∘ value) w) - γ p*(I.diskLift w).im
      - chi p.q*I.diskTurn w = I.regularMean p w - γ p*w.im)
    (hbounded : ∃ C, ∀ w ∈ I.openStrip, |I.regularMean p w| ≤ C)
    (hbank : ∀ y : ℝ, (∀ j : ℤ, y ≠ I.driver+fullTurn*j ∧ y ≠ I.force+fullTurn*j) →
      Tendsto (I.regularMean p) (𝓝[I.openStrip] ((y : ℂ)*Complex.I)) (𝓝 (leftHeight p I y+γ p*y))) :
    I.EdgeFacts p :=
  have h := I.chartFacts hI
  ⟨hray, h.modulus, hread, hbounded, hbank, h.far⟩

end AnnularCut
end IGBlueprint
end Nc_CutRoot
end

section
set_option autoImplicit false
noncomputable section Nc_EdgeWordsDone
open MeasureTheory Set Filter Topology Metric Complex IGBlueprint.Lib.N79_1Nest IGBlueprint.Lib.N79_1Edge
open scoped Real

namespace IGBlueprint
namespace AnnularCut

theorem edgeWords (p : PairParameters) (I : AnnularCut) (hp : p.good) (s : Bool) : I.EdgeWords p s := by
  have hk : flowing p.q := ⟨hp.1.1, hp.1.2⟩
  have hr : 0 < p.r := hp.2.1.trans hp.2.2
  have hx : ∀ c ε y : ℝ, |y - c| < ε → |(-y) + c| < ε := fun c ε y h => by
    rwa [show (-y) + c = -(y - c) by ring, abs_neg]
  refine ⟨fun c ε y hok => ?_, fun c ε y hok => ?_, ?_, ?_, ?_⟩
  · obtain ⟨hε, -, hy, -, hready⟩ := hok
    have e0 : (0 : ℝ) < ε := by exact_mod_cast hε
    have hb := edgeSteps_spec p I c e0
    obtain ⟨F, hF, hae⟩ := IGBlueprint.Lib.HalfDiscLine.exists_stopped_line_reader hk hb.1 (-y) (pathAngle p s)
      c ε hready (hx _ _ _ hy)
    exact ⟨F, hF, hae⟩
  · obtain ⟨hε, -, hy, -, hready⟩ := hok
    have e0 : (0 : ℝ) < ε := by exact_mod_cast hε
    have hb := edgeSteps_spec p I c e0
    have hT : (0 : ℝ) < fullTurn := by show (0 : ℝ) < 2*π; positivity
    obtain ⟨s', hopp⟩ := IGBlueprint.Lib.N79Hopp.exists_side hk.1 hb.1 (drv := I.driver) (frc := I.force)
      (lo := c-2*ε) (hi := c+2*ε) hr hT (fun t ht => by
        rw [hb.2 t ht]
        simp only [AnnularCut.leftHeight, IGBlueprint.Lib.N79Hopp.bankH]
        ring) hready
    filter_upwards [IGBlueprint.Lib.N79Edges.simple_line ⟨hk.1, hk.2.le⟩ hb.1 (-(y : ℝ)) (pathAngle p s) hready
      hopp] with h hh
    exact hh c ε (hx _ _ _ hy)
  · intro b b' hb hb' c ε x θ _ _ hready hxc hag F hF hae
    refine IGBlueprint.Lib.N79Transfer.stopped_line_transfer hk hb hb' (fun t ht => ?_) hready hxc hF hae
    have h := abs_lt.1 ht
    exact hag t ⟨by linarith [h.1], by linarith [h.2]⟩
  · intro b hb x x' θ
    exact IGBlueprint.Lib.N79Edges.noBranch_lines hk hb x x' θ
  · intro b hb x θ
    exact IGBlueprint.Lib.N79Edges.start_lines hk.1 hb x θ

/-- I1 (lines), I3 and I4 from the facts on the cut alone. -/
theorem lines_ae_of_facts (p : PairParameters) (I : AnnularCut) (hp : p.good) (hI : I.EdgeFacts p) (s : Bool) :
    ∀ᵐ h ∂I.gaussian p,
      (∀ i, I.refOk p s (.inr i) → (I.refLine p h s (.inr i)).Simple) ∧
      (∀ i j, I.refOk p s (.inr i) → I.refOk p s (.inr j) →
        NoBranch (I.refLine p h s (.inr i)) (I.refLine p h s (.inr j))) ∧
      (∀ c ε c' ε' : ℚ, I.refOk p s (.inr (c,ε,I.startHeight s)) → I.refOk p s (.inr (c',ε',I.startHeight s)) →
        (I.edgeLine p s c ε (I.startHeight s) h).run 0 = I.start s ∧
          ∃ u ∈ Ioc (0 : ℝ) 1, ∃ v ∈ Ioc (0 : ℝ) 1,
            (I.edgeLine p s c ε (I.startHeight s) h).run '' Icc 0 u =
              (I.edgeLine p s c' ε' (I.startHeight s) h).run '' Icc 0 v) :=
  lines_ae p I hI s (edgeWords p I hp s)

end AnnularCut
end IGBlueprint
end Nc_EdgeWordsDone
end

section File_s1ReadAngle
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.AnnularCut
open IGBlueprint

/-- **angle**. -/
theorem angle_of_harmonic (p : PairParameters) (I : AnnularCut)
    (him : InnerProductSpace.HarmonicOnNhd (fun w => (I.diskLift w).im) I.openStrip)
    (hturn : InnerProductSpace.HarmonicOnNhd I.diskTurn I.openStrip) :
    InnerProductSpace.HarmonicOnNhd (fun w => -γ p*(I.diskLift w).im - chi p.q*I.diskTurn w)
      I.openStrip := by
  have h := (him.const_smul (c := -γ p)).sub (hturn.const_smul (c := chi p.q))
  exact h

lemma deck_mem_openStrip (I : AnnularCut) (n : ℤ) {w : ℂ} (hw : w ∈ I.openStrip) :
    deck n w ∈ I.openStrip := by
  have e : (deck n w).re = w.re := by simp [deck]
  show (deck n w).re ∈ Ioo 0 I.modulus
  rw [e]
  exact hw

lemma deck_deck (a b : ℤ) (w : ℂ) : deck a (deck b w) = deck (a+b) w := by
  unfold deck
  push_cast
  ring

lemma deck_zero' (w : ℂ) : deck 0 w = w := by simp [deck]

/-- A function on the strip with the period of one turn has it for every number of turns. -/
lemma periodic_deck {α : Type*} (I : AnnularCut) {f : ℂ → α}
    (h : ∀ w ∈ I.openStrip, f (deck 1 w) = f w) (n : ℤ) {w : ℂ} (hw : w ∈ I.openStrip) :
    f (deck n w) = f w := by
  induction n using Int.induction_on generalizing w with
  | zero => rw [deck_zero']
  | succ k ih =>
    rw [add_comm, ← deck_deck, h _ (I.deck_mem_openStrip _ hw), ih hw]
  | pred k ih =>
    have h1 := h _ (I.deck_mem_openStrip (-(k:ℤ) - 1) hw)
    rw [deck_deck, show (1 : ℤ) + (-(k:ℤ) - 1) = -(k:ℤ) by ring, ih hw] at h1
    exact h1.symm

lemma logPoint_deck (I : AnnularCut) (n : ℤ) (w : ℂ) : I.logPoint (deck n w) = I.logPoint w := by
  unfold logPoint
  congr 2
  have e : deck n w - (I.modulus : ℂ) = (w - (I.modulus : ℂ)) + n * (2 * π * Complex.I) := by
    unfold deck fullTurn
    push_cast
    ring
  rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- The points of the open strip are read in the region, and two of them with the same point differ
by whole turns. -/
lemma logPoint_read (I : AnnularCut) (hI : I.marked) :
    (∀ w ∈ I.openStrip, pt (value (I.logPoint w)) = I.logPoint w) ∧
      ∀ x ∈ I.openStrip, ∀ y ∈ I.openStrip, I.logPoint x = I.logPoint y →
        ∃ n : ℤ, x = deck n y := by
  obtain ⟨hgood, -, -, -, hext, -⟩ := hI
  obtain ⟨hp1, -⟩ := hgood
  have hpole : pole ∉ I.region := fun h => by
    have h1 : pole ∈ (I.outer.paths.1.trace ∪ I.outer.paths.2.trace)ᶜ :=
      connectedComponentIn_subset _ _ h.1
    exact h1 (Or.inl ⟨1, ⟨zero_le_one, le_rfl⟩, hp1⟩)
  obtain ⟨⟨-, -, hb, -, -⟩, -⟩ := hext
  have hmem : ∀ w ∈ I.openStrip,
      pt (Complex.exp (w - (I.modulus : ℂ))) ∈ pt '' ring I.modulus := by
    intro w hw
    have h1 : w.re ∈ Ioo 0 I.modulus := hw
    refine ⟨_, ⟨?_, ?_⟩, rfl⟩
    · rw [Complex.norm_exp, Complex.sub_re, Complex.ofReal_re, Real.exp_lt_exp]
      linarith [h1.1]
    · rw [Complex.norm_exp, Complex.sub_re, Complex.ofReal_re, Real.exp_lt_one_iff]
      linarith [h1.2]
  refine ⟨fun w hw => ?_, fun x hx y hy e => ?_⟩
  · have h1 : I.logPoint w ∈ I.region := hb.mapsTo (hmem w hw)
    have h2 : I.logPoint w ≠ OnePoint.infty := by
      intro e
      have e' : I.logPoint w = pole := e
      rw [e'] at h1
      exact hpole h1
    obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 h2
    rw [← hz]
    rfl
  · have h1 := OnePoint.coe_injective (hb.injOn (hmem x hx) (hmem y hy) e)
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
    refine ⟨n, ?_⟩
    have e1 : x = y + n * (2 * π * Complex.I) := by linear_combination hn
    rw [e1]
    unfold deck fullTurn
    push_cast
    ring

/-- **read**. -/
theorem read_of_lift (p : PairParameters) (I : AnnularCut) (hI : I.marked)
    (hcyl : ∃ m, I.harmonicCylinder p m)
    (hshift : ∀ w ∈ I.openStrip, I.diskLift (deck 1 w) = deck 1 (I.diskLift w))
    (hturn : ∀ w ∈ I.openStrip, I.diskTurn (deck 1 w) = I.diskTurn w) :
    ∀ w ∈ I.openStrip, I.physicalMean p (localCoord (I.logPoint ∘ value) w)
      - γ p*(I.diskLift w).im - chi p.q*I.diskTurn w = I.regularMean p w - γ p*w.im := by
  intro w hw
  have hreg : ∀ z ∈ I.openStrip, I.regularMean p (deck 1 z) = I.regularMean p z := by
    have h : I.harmonicCylinder p (I.regularMean p) := Classical.epsilon_spec hcyl
    exact h.2.1
  have him : ∀ z ∈ I.openStrip, (I.diskLift (deck 1 z)).im - (deck 1 z).im
      = (I.diskLift z).im - z.im := by
    intro z hz
    have e : ∀ u : ℂ, (deck 1 u).im = u.im + 2*π := fun u => by
      simp [deck, fullTurn]
    rw [hshift z hz, e, e]
    ring
  obtain ⟨hval, hinj⟩ := I.logPoint_read hI
  have hpt : pt (localCoord (I.logPoint ∘ value) w) = I.logPoint w := hval w hw
  set z := localCoord (I.logPoint ∘ value) w with hz
  set P : ℂ → Prop := fun v => v.re ∈ Ioo 0 I.modulus ∧ v.im ∈ Ico 0 fullTurn ∧
    I.logPoint v = pt z with hP
  have hex : ∃ v, P v := by
    have h2 : (0:ℝ) < 2*π := by positivity
    refine ⟨deck (-⌊w.im/(2*π)⌋) w, I.deck_mem_openStrip _ hw, ?_, ?_⟩
    · have e : (deck (-⌊w.im/(2*π)⌋) w).im = 2*π * Int.fract (w.im/(2*π)) := by
        have h3 : (deck (-⌊w.im/(2*π)⌋) w).im = w.im - ⌊w.im/(2*π)⌋ * (2*π) := by
          simp [deck, fullTurn]
          ring
        rw [h3, Int.fract]
        field_simp
      rw [e]
      exact ⟨mul_nonneg h2.le (Int.fract_nonneg _),
        mul_lt_of_lt_one_right h2 (Int.fract_lt_one _)⟩
    · rw [logPoint_deck, hpt]
  have hspec : P (Classical.epsilon P) := Classical.epsilon_spec hex
  obtain ⟨n, hn⟩ := hinj _ hspec.1 w hw (hspec.2.2.trans hpt)
  have e1 : I.physicalMean p z = I.regularMean p (Classical.epsilon P)
      + γ p*((I.diskLift (Classical.epsilon P)).im - (Classical.epsilon P).im)
      + chi p.q*I.diskTurn (Classical.epsilon P) := rfl
  have a1 := I.periodic_deck hreg n hw
  have a2 := I.periodic_deck (f := fun v => (I.diskLift v).im - v.im) him n hw
  have a3 := I.periodic_deck hturn n hw
  rw [e1, hn, a1, a2, a3]
  ring

end IGBlueprint.AnnularCut

end
end File_s1ReadAngle


/-! ## Block Q: the lines in the strip (igx-s4). Paper: board2/s4/q-lines.md -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.QLines

/-- the level `x` of the strip -/
def level (x : ℝ) : Set Sph := pt '' {z : ℂ | z.re = x}

/-- a line of path `s`, stopped at its first visit of the level `x` -/
def StoppedLine (p : PairParameters) (I : AnnularCut) (h : Fld I.window) (s : Bool) (x : ℝ) (A : Curve) :=
  I.lineBefore p h s A ∧ A.finish ∈ level x ∧ A.firstTime (level x) = 1

/-- **The line is a piece of a generated plane ray which continues the stub** (general, 07:59Z). It speaks of the curve
alone. -/
def Driven (I : AnnularCut) (A : Curve) : Prop :=
  ∃ e : PlaneRay, e.generated ∧ I.stub = e.prefixTo I.time ∧
    ∃ t > I.time, I.stub.join (A.map (I.logPoint ∘ value)) = e.prefixTo t

/-- the part of the window left of the level `x'` -/
def collar (I : AnnularCut) (x' : ℝ) : Window := win (pt ⁻¹' (I.logPoint '' {z : ℂ | z.re ∈ Ioo 0 x'}))

/-- a point of the strip over the physical point `z` -/
def stripPoint (I : AnnularCut) (z : ℂ) : ℂ :=
  Classical.epsilon fun w : ℂ => w.re ∈ Ioo 0 I.modulus ∧ w.im ∈ Ico 0 fullTurn ∧ I.logPoint w = pt z

/-! The reference disk is the EXTERIOR chart of the stub (not the annular chart): there the radial driver of the
reference continues the driver of the stub's ray. -/

/-- the driver is the height at which the ray's own driver reads the tip (board2/lead/Q-TIP.md) -/
def ReadsTip (I : AnnularCut) (e : PlaneRay) : Prop :=
  Tendsto (fun w => value (e.j I.time (I.logPoint w))) (𝓝[I.openStrip] ((I.driver : ℂ) * Complex.I))
    (𝓝 (cis (e.w I.time)))

/-- the clause `marked` gets in Joint6; a named hypothesis until then -/
def TipRead (I : AnnularCut) : Prop :=
  ∃ e : PlaneRay, e.generated ∧ I.stub = e.prefixTo I.time ∧ ReadsTip I e

/-- a ray of which the stub is a prefix and which reads the tip at `driver` -/
def refRay (I : AnnularCut) : PlaneRay :=
  Classical.epsilon fun e : PlaneRay => e.generated ∧ I.stub = e.prefixTo I.time ∧ ReadsTip I e

/-- from the strip to the exterior disk of the stub -/
def stubMap (I : AnnularCut) (w : ℂ) : ℂ := value ((refRay I).j I.time (I.logPoint w))

/-- continuous argument of `stubMap`, equal to the driver's angle at the tip -/
def refArg (I : AnnularCut) : ℂ → ℝ :=
  Classical.epsilon fun a : ℂ → ℝ => ContinuousOn a I.openStrip ∧ (∀ w ∈ I.openStrip, ArgOf (a w) (stubMap I w)) ∧
    Tendsto a (𝓝[I.openStrip] ((I.driver : ℂ) * Complex.I)) (𝓝 ((refRay I).w I.time))

/-- continuous argument of its derivative, `π` more than `refArg` on the inner edge -/
def refTurn (I : AnnularCut) : ℂ → ℝ :=
  Classical.epsilon fun b : ℂ → ℝ => Lift I.openStrip (stubMap I) b ∧
    Tendsto (fun w => b w - refArg I w) (𝓝[I.openStrip] ((((I.driver + I.force) / 2 : ℝ) : ℂ) * Complex.I)) (𝓝 π)

/-- the angle of the force point in the exterior disk -/
def refForce (I : AnnularCut) : ℝ := limUnder (𝓝[I.openStrip] ((I.force : ℂ) * Complex.I)) (refArg I)

/-- the word of the radial reference: the tip and the force point of the cut, read in the exterior disk -/
def refWord (p : PairParameters) (I : AnnularCut) : CircleWord :=
  CircleWord.reciprocal ((refRay I).w I.time) (refForce I) p.ρ

/-- the physical point read in the exterior disk -/
def diskPoint (I : AnnularCut) (z : ℂ) : ℂ := stubMap I (stripPoint I z)

/-- what the change from the disk to the physical coordinate adds to the regular field: the insertion at `0` of the
disk field, the turning of the chart, and the two terms of `physicalMean` -/
def diskShift (p : PairParameters) (I : AnnularCut) (z : ℂ) : ℝ :=
  (refWord p I).strength p.q * refArg I (stripPoint I z) - chi p.q * refTurn I (stripPoint I z) +
    AnnularCut.γ p * (I.diskLift (stripPoint I z)).im + chi p.q * I.diskTurn (stripPoint I z)

/-- the regular disk field of the radial reference -/
def refLaw (p : PairParameters) (I : AnnularCut) : Measure DiskField :=
  gffLaw dWin ((refWord p I).harmonic p.q (π * chi p.q / 2 - p.ρ * lam p.q / 2))

/-- the disk field read on the collar of the window -/
def toCollar (p : PairParameters) (I : AnnularCut) (x' : ℝ) (h : DiskField) : Fld (collar I x') :=
  pullAdd (collar I x') (diskPoint I) (diskShift p I) h

/-! ### Pieces -/

/-! ### w2: the exterior chart of the stub and the disk lift of a cut -/

open IGBlueprint.Lib.N79_2 IGBlueprint.Lib.N21_3

theorem cut_fill {I : AnnularCut} {e : PlaneRay} (hg : e.generated)
    (hs : I.stub = e.prefixTo I.time) : I.fill = (e.domain I.time)ᶜ := by
  unfold AnnularCut.fill
  rw [hs, IGBlueprint.Lib.N27_1.PrefixState.trace_prefixTo hg]
  rfl

/-- What the lemmas of the strip ask of a marked cut. -/
theorem cut_data {I : AnnularCut} (hI : I.marked) {e : PlaneRay} (hg : e.generated)
    (hs : I.stub = e.prefixTo I.time) :
    reciprocalDisk (e.trace I.time) I.time (e.inv I.time) ∧
      Extended I.map (pt '' ringSet I.modulus) (I.outer.region ∩ e.domain I.time) ∧
      (e.domain I.time)ᶜ ⊆ I.outer.region ∧ ((e.domain I.time)ᶜ).Nonempty ∧
      I.region = I.outer.region ∩ e.domain I.time ∧ IsOpen I.outer.region ∧
      IsPreconnected I.outer.region ∧ pole ∉ I.outer.region ∧
      Extended I.outer.diskChart disc I.outer.region ∧
      I.outer.diskChart (pt 0) ∉ I.outer.region ∩ e.domain I.time ∧
      Tendsto (stripDisk I.modulus I.map I.outer.diskChart)
        (𝓝[strip I.modulus] (I.modulus : ℂ)) (𝓝 1) := by
  have hfill := cut_fill hg hs
  have hreg : I.region = I.outer.region ∩ e.domain I.time := by
    unfold AnnularCut.region
    rw [hfill, sdiff_eq, compl_compl]
  have ho := hI.1
  have hc : Extended I.outer.diskChart disc I.outer.region := ho.2.2.2.1
  have h0 : pt 0 ∈ (e.domain I.time)ᶜ := by
    have h := pt_zero_mem_fill hg I.time
    rw [← hs] at h
    exact hfill ▸ h
  refine ⟨((hg I.time).2.2.2 I.time le_rfl).2.1.1, hreg ▸ hI.2.2.2.2.1, hfill ▸ hI.2.1,
    ⟨_, h0⟩, hreg, hc.1.2.1.1, hc.1.2.1.2.isPreconnected,
    pole_not_mem_region ho.1 _, hc, ?_, hI.2.2.2.2.2.2.2.2.1⟩
  rw [ho.2.2.1]
  exact fun h => h0 h.2

/-- The exterior chart of the stub read on the strip. -/
theorem ref_strip {I : AnnularCut} (hI : I.marked) (ht : TipRead I) :
    DifferentiableOn ℂ (stubMap I) (strip I.modulus) ∧ (∀ w ∈ strip I.modulus, stubMap I w ≠ 0) ∧
      (∀ w ∈ strip I.modulus, ‖stubMap I w‖ < 1) ∧
      (∀ w ∈ strip I.modulus, stubMap I (w + (2 * π : ℝ) * Complex.I) = stubMap I w) ∧
      (∀ w ∈ strip I.modulus, ∀ w' ∈ strip I.modulus, stubMap I w = stubMap I w' →
        ∃ j : ℤ, w' = w + (j * (2 * π) : ℝ) * Complex.I) ∧
      (∃ r0 < 1, ∀ ζ : ℂ, r0 < ‖ζ‖ → ‖ζ‖ < 1 → ∃ w ∈ strip I.modulus, stubMap I w = ζ) ∧
      (∀ ε > 0, ∃ r < 1, ∀ w ∈ strip I.modulus, ε ≤ w.re → ‖stubMap I w‖ ≤ r) ∧
      (∀ y : ℝ, Tendsto (fun w => ‖stubMap I w‖)
        (𝓝[strip I.modulus] ((y : ℂ) * Complex.I)) (𝓝 1)) ∧
      Tendsto (stubMap I) (𝓝[strip I.modulus] ((I.driver : ℂ) * Complex.I))
        (𝓝 (cis ((refRay I).w I.time))) := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have he : (refRay I).generated ∧ I.stub = (refRay I).prefixTo I.time ∧ ReadsTip I (refRay I) :=
    Classical.epsilon_spec ht
  obtain ⟨hf, hF, hK, hKne, hreg, hO, hOc, hpole, hc, -, h1⟩ := cut_data hI he.1 he.2.1
  obtain ⟨hGd, hG0, hGlt, hGper, hGinj, hGmod, hGann, hGr⟩ := exterior_read hm hf hF hO hOc hpole hK
    hKne hc h1 (fun w => (refRay I).jCoord I.time (logMap I.modulus I.map w)) rfl
  have hV : pole ∉ I.outer.region ∩ (refRay I).domain I.time := fun h => hpole h.1
  obtain ⟨-, hLpt, -, -, -⟩ := logMap_props hF hV
  have heq : EqOn (stubMap I) (fun w => (refRay I).jCoord I.time (logMap I.modulus I.map w))
      (strip I.modulus) := fun w hw => by
    show value ((refRay I).j I.time (I.logPoint w)) =
      value ((refRay I).j I.time (pt (logMap I.modulus I.map w)))
    rw [hLpt w hw]
    rfl
  have hsh {w : ℂ} (hw : w ∈ strip I.modulus) : w + (2 * π : ℝ) * Complex.I ∈ strip I.modulus := by
    simpa [strip] using hw
  refine ⟨hGd.congr heq, fun w hw => by rw [heq hw]; exact hG0 w hw,
    fun w hw => by rw [heq hw]; exact hGlt w hw,
    fun w hw => by rw [heq (hsh hw), heq hw]; exact hGper w hw,
    fun w hw w' hw' h => hGinj w hw w' hw' (by
      have h' := h
      rw [heq hw, heq hw'] at h'
      exact h'), ?_, ?_,
    fun y => (hGmod y).congr' (eventually_nhdsWithin_of_forall fun w hw => by beta_reduce; rw [heq hw]),
    he.2.2⟩
  · obtain ⟨r0, hr0, h⟩ := hGann
    refine ⟨r0, hr0, fun ζ h1 h2 => ?_⟩
    obtain ⟨w, hw, hwz⟩ := h ζ h1 h2
    exact ⟨w, hw, (heq hw).trans hwz⟩
  · intro ε hε
    obtain ⟨r, hr, h⟩ := hGr ε hε
    exact ⟨r, hr, fun w hw hwe => by rw [heq hw]; exact h w hw hwe⟩

/-- The angles of the exterior chart of the stub along the strip. -/
theorem ref_data {I : AnnularCut} (hI : I.marked) (ht : TipRead I) :
    ∃ α : ℝ → ℝ, Continuous α ∧ StrictAnti α ∧ (∀ y, α (y + 2 * π) = α y - 2 * π) ∧
      α I.driver = (refRay I).w I.time ∧ refForce I = α I.force ∧
      (∀ y : ℝ, Tendsto (stubMap I) (𝓝[strip I.modulus] ((y : ℂ) * Complex.I)) (𝓝 (cis (α y)))) ∧
      (ContinuousOn (refArg I) (strip I.modulus) ∧
        (∀ w ∈ strip I.modulus, ArgOf (refArg I w) (stubMap I w)) ∧
        InnerProductSpace.HarmonicOnNhd (refArg I) (strip I.modulus) ∧
        (∀ w ∈ strip I.modulus, refArg I (w + (2 * π : ℝ) * Complex.I) = refArg I w - 2 * π) ∧
        ∀ y : ℝ, Tendsto (refArg I) (𝓝[strip I.modulus] ((y : ℂ) * Complex.I)) (𝓝 (α y))) ∧
      (Lift (strip I.modulus) (stubMap I) (refTurn I) ∧
        InnerProductSpace.HarmonicOnNhd (refTurn I) (strip I.modulus) ∧
        (∀ w ∈ strip I.modulus, refTurn I (w + (2 * π : ℝ) * Complex.I) = refTurn I w - 2 * π) ∧
        ∀ y : ℝ, Tendsto (fun w => refTurn I w - refArg I w)
          (𝓝[strip I.modulus] ((y : ℂ) * Complex.I)) (𝓝 π)) := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  obtain ⟨hFd, h0, hlt, hper, hinj, -, -, hmod, htip⟩ := ref_strip hI ht
  obtain ⟨α, hαc, hαa, hαp, hαd, hαF, haex, ha⟩ := arg_data hm (F := stubMap I) hFd h0 hlt hper
    hinj hmod (driver := I.driver) (wt := (refRay I).w I.time) htip
  have hasp : ContinuousOn (refArg I) (strip I.modulus) ∧
      (∀ w ∈ strip I.modulus, ArgOf (refArg I w) (stubMap I w)) ∧
      Tendsto (refArg I) (𝓝[strip I.modulus] ((I.driver : ℂ) * Complex.I))
        (𝓝 ((refRay I).w I.time)) := Classical.epsilon_spec haex
  obtain ⟨hah, hap, hal, hb⟩ := ha (refArg I) hasp.1 hasp.2.1 hasp.2.2
  obtain ⟨hbex, hbu⟩ := hb ((I.driver + I.force) / 2)
  have hbsp : Lift (strip I.modulus) (stubMap I) (refTurn I) ∧
      Tendsto (fun w => refTurn I w - refArg I w)
        (𝓝[strip I.modulus] ((((I.driver + I.force) / 2 : ℝ) : ℂ) * Complex.I)) (𝓝 π) :=
    Classical.epsilon_spec hbex
  obtain ⟨hbh, hbp, hbl⟩ := hbu (refTurn I) hbsp.1 hbsp.2
  have := neBot_left hm I.force
  exact ⟨α, hαc, hαa, hαp, hαd, (hal I.force).limUnder_eq, hαF, ⟨hasp.1, hasp.2.1, hah, hap, hal⟩,
    hbsp.1, hbh, hbp, hbl⟩

/-- The inner edge read in the exterior chart, in the words of s4. -/
theorem ref_edge (I : AnnularCut) (hI : I.marked) (ht : TipRead I) :
    ∃ α : ℝ → ℝ, Continuous α ∧ StrictAnti α ∧ (∀ y, α (y + 2 * π) = α y - 2 * π) ∧
      α I.driver = (refRay I).w I.time ∧
      (∀ y : ℝ, Tendsto (stubMap I) (𝓝[I.openStrip] ((y : ℂ) * Complex.I)) (𝓝 (cis (α y)))) ∧
      ∀ y : ℝ, Tendsto (refArg I) (𝓝[I.openStrip] ((y : ℂ) * Complex.I)) (𝓝 (α y)) := by
  obtain ⟨α, hc, ha, hp, hd, -, hF, ⟨-, -, -, -, hal⟩, -⟩ := ref_data hI ht
  exact ⟨α, hc, ha, hp, hd, hF, hal⟩

/-- The words of s4. -/
theorem ref_read (I : AnnularCut) (hI : I.marked) (ht : TipRead I) :
    DifferentiableOn ℂ (stubMap I) I.openStrip ∧ (∀ w ∈ I.openStrip, ‖stubMap I w‖ < 1) ∧
      (∀ w ∈ I.openStrip, stubMap I (w + (2 * π : ℝ) * Complex.I) = stubMap I w) ∧
      (∀ w ∈ I.openStrip, ∀ w' ∈ I.openStrip, stubMap I w = stubMap I w' →
        ∃ j : ℤ, w' = w + (j * (2 * π) : ℝ) * Complex.I) ∧
      (∃ r0 < 1, ∀ ζ : ℂ, r0 < ‖ζ‖ → ‖ζ‖ < 1 → ∃ w ∈ I.openStrip, stubMap I w = ζ) ∧
      (∀ ε > 0, ∃ r < 1, ∀ w ∈ I.openStrip, ε ≤ w.re → ‖stubMap I w‖ ≤ r) ∧
      (∀ y : ℝ, Tendsto (fun w => ‖stubMap I w‖) (𝓝[I.openStrip] ((y : ℂ) * Complex.I)) (𝓝 1)) ∧
      ContinuousOn (refArg I) I.openStrip ∧ ∀ w ∈ I.openStrip, ArgOf (refArg I w) (stubMap I w) := by
  obtain ⟨h1, -, h2, h3, h4, h5, h6, h7, -⟩ := ref_strip hI ht
  obtain ⟨-, -, -, -, -, -, -, ⟨h8, h9, -⟩, -⟩ := ref_data hI ht
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-- The order of the force point behind the tip. -/
theorem ref_force_mem {I : AnnularCut} (hI : I.marked) (ht : TipRead I) :
    refForce I - (refRay I).w I.time ∈ Icc (-(2 * π)) 0 ∧
      (I.separated → refForce I - (refRay I).w I.time ∈ Ioo (-(2 * π)) 0) := by
  obtain ⟨α, -, hαa, hαp, hαd, hF, -⟩ := ref_data hI ht
  have h : I.force - I.driver ∈ Icc 0 (2 * π) := hI.2.2.2.2.2.2.1
  rw [hF, ← hαd]
  constructor
  · have h1 := hαa.antitone (show I.driver ≤ I.force by linarith [h.1])
    have h2 := hαa.antitone (show I.force ≤ I.driver + 2 * π by linarith [h.2])
    rw [hαp] at h2
    exact ⟨by linarith, by linarith⟩
  · intro hs
    have hs' : I.force - I.driver ∈ Ioo 0 (2 * π) := hs
    have h1 := hαa (show I.driver < I.force by linarith [hs'.1])
    have h2 := hαa (show I.force < I.driver + 2 * π by linarith [hs'.2])
    rw [hαp] at h2
    exact ⟨by linarith, by linarith⟩

/-- The logarithm of the disk coordinate of a marked cut and its turning. -/
theorem cut_lift {I : AnnularCut} (hI : I.marked) :
    (DifferentiableOn ℂ I.diskLift (strip I.modulus) ∧
      (∀ w ∈ strip I.modulus, Complex.exp (I.diskLift w) = I.diskLog w) ∧
      Tendsto I.diskLift (𝓝[strip I.modulus] (I.modulus : ℂ)) (𝓝 0)) ∧
      (∀ w ∈ strip I.modulus,
        I.diskLift (w + (2 * π : ℝ) * Complex.I) = I.diskLift w + (2 * π : ℝ) * Complex.I) ∧
      InnerProductSpace.HarmonicOnNhd (fun w => (I.diskLift w).im) (strip I.modulus) ∧
      Lift (strip I.modulus) I.diskLift I.diskTurn ∧
      Tendsto I.diskTurn (𝓝[strip I.modulus] (I.modulus : ℂ)) (𝓝 0) ∧
      InnerProductSpace.HarmonicOnNhd I.diskTurn (strip I.modulus) ∧
      (∀ w ∈ strip I.modulus, I.diskTurn (w + (2 * π : ℝ) * Complex.I) = I.diskTurn w) := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  obtain ⟨e, hg, hs⟩ := hI.2.2.2.2.2.2.2.1
  obtain ⟨hf, hF, hK, hKne, hreg, hO, hOc, hpole, hc, h0, h1⟩ := cut_data hI hg hs.1
  have hdom : IsOpen (e.domain I.time) := hf.1.1.2.1.1
  have hsp := (stripDisk_edge hm hF hc inter_subset_left h0 hpole h1
    hI.2.2.2.2.2.2.2.2.2.2 _ rfl).1
  have hζ : DifferentiableOn ℂ I.diskLift (strip I.modulus) ∧
      (∀ w ∈ strip I.modulus, Complex.exp (I.diskLift w) =
        stripDisk I.modulus I.map I.outer.diskChart w) ∧
      Tendsto I.diskLift (𝓝[strip I.modulus] (I.modulus : ℂ)) (𝓝 0) := hsp
  obtain ⟨hζp, hζh, τ, hτl, hτ0, hτh, hτp, hτu⟩ := disk_turn hm hF hO hOc hpole hdom hK hKne hc
    h0 hζ.1 hζ.2.1 hζ.2.2
  have hasp : Lift (strip I.modulus) I.diskLift I.diskTurn ∧
      Tendsto I.diskTurn (𝓝[strip I.modulus] (I.modulus : ℂ)) (𝓝 0) :=
    Classical.epsilon_spec (p := fun a => Lift (strip I.modulus) I.diskLift a ∧
      Tendsto a (𝓝[strip I.modulus] (I.modulus : ℂ)) (𝓝 0)) ⟨τ, hτl, hτ0⟩
  have heq : EqOn I.diskTurn τ (strip I.modulus) := hτu _ hasp.1 hasp.2
  have hsh {w : ℂ} (hw : w ∈ strip I.modulus) : w + (2 * π : ℝ) * Complex.I ∈ strip I.modulus := by
    simpa [strip] using hw
  refine ⟨⟨hζ.1, hζ.2.1, hζ.2.2⟩, hζp, hζh, hasp.1, hasp.2, fun w hw => ?_, fun w hw => ?_⟩
  · refine (InnerProductSpace.harmonicAt_congr_nhds ?_).2 (hτh w hw)
    exact heq.eventuallyEq_of_mem ((isOpen_strip _).mem_nhds hw)
  · rw [heq (hsh hw), heq hw]
    exact hτp w hw

/-- A harmonic function read through a holomorphic map is harmonic. -/
theorem harmonicAt_comp_of_analyticAt {u : ℂ → ℝ} {g : ℂ → ℂ} {z : ℂ} {S : Set ℂ} (hS : IsOpen S)
    (hu : InnerProductSpace.HarmonicOnNhd u S) (hg : AnalyticAt ℂ g z) (hz : g z ∈ S) :
    InnerProductSpace.HarmonicAt (fun w => u (g w)) z := by
  obtain ⟨t, ht, hsub⟩ := Metric.isOpen_iff.1 hS _ hz
  have hvt : InnerProductSpace.HarmonicOnNhd u (Metric.ball (g z) t) := fun w hw => hu w (hsub hw)
  obtain ⟨F, hFa, hFe⟩ := hvt.exists_analyticOnNhd_ball_re_eq
  have ha : AnalyticAt ℂ (fun w => F (g w)) z :=
    AnalyticAt.comp (hFa _ (Metric.mem_ball_self ht)) hg
  refine (InnerProductSpace.harmonicAt_congr_nhds ?_).1 ha.harmonicAt_re
  filter_upwards [hg.continuousAt.eventually_mem (Metric.ball_mem_nhds _ ht)] with w hw using hFe hw

/-- The mean of the physical field of a marked cut is harmonic on its window. -/
theorem physicalMean_harmonic (p : PairParameters) {I : AnnularCut} (hI : I.marked) :
    Harmonic (points I.window) (I.physicalMean p) := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  obtain ⟨e, hg, hs⟩ := hI.2.2.2.2.2.2.2.1
  obtain ⟨-, hF, -, -, hreg, hO, -, hpole, -⟩ := cut_data hI hg hs.1
  have hV : pole ∉ I.outer.region ∩ e.domain I.time := fun h => hpole h.1
  obtain ⟨hLd, hLpt, -, hLinj, hLimg⟩ := logMap_props hF hV
  have hsopen : IsOpen (strip I.modulus) :=
    (isOpen_Ioo (a := (0 : ℝ)) (b := I.modulus)).preimage Complex.continuous_re
  have hmemj (j : ℤ) (w : ℂ) (hw : w ∈ strip I.modulus) :
      w + (j * (2 * π) : ℝ) * Complex.I ∈ strip I.modulus := by
    simpa [strip] using hw
  have hlog (w : ℂ) (hw : w ∈ strip I.modulus) : I.logPoint w = pt (logMap I.modulus I.map w) := by
    rw [hLpt w hw]; rfl
  have hlper (j : ℤ) (w : ℂ) : I.logPoint (w + (j * (2 * π) : ℝ) * Complex.I) = I.logPoint w := by
    unfold AnnularCut.logPoint
    have e1 : w + (j * (2 * π) : ℝ) * Complex.I - (I.modulus : ℂ) =
        (w - I.modulus) + j * (2 * π * Complex.I) := by push_cast; ring
    rw [e1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  obtain ⟨-, hζper, hζh, -, -, hτh, hτper⟩ := cut_lift hI
  have hu := (AnnularCut.harmonicCylinder_iff p I _).1 (AnnularCut.regularMean_spec p hI)
  set v : ℂ → ℝ := fun w =>
    I.regularMean p w + AnnularCut.γ p * ((I.diskLift w).im - w.im) + chi p.q * I.diskTurn w with hv
  have hvh : InnerProductSpace.HarmonicOnNhd v (strip I.modulus) := by
    intro w hw
    have h1 : InnerProductSpace.HarmonicAt (I.regularMean p) w := hu.1 w hw
    have h2 : InnerProductSpace.HarmonicAt (fun w => (I.diskLift w).im) w := hζh w hw
    have h3 : InnerProductSpace.HarmonicAt (fun w : ℂ => w.im) w :=
      (analyticAt_id (𝕜 := ℂ) (z := w)).harmonicAt_im
    have h4 : InnerProductSpace.HarmonicAt I.diskTurn w := hτh w hw
    have h := (h1.add ((h2.sub h3).const_smul (c := AnnularCut.γ p))).add
      (h4.const_smul (c := chi p.q))
    refine (InnerProductSpace.harmonicAt_congr_nhds ?_).1 h
    refine Filter.Eventually.of_forall fun z => ?_
    simp only [hv, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have hvper (w : ℂ) (hw : w ∈ strip I.modulus) :
      v (w + (2 * π : ℝ) * Complex.I) = v w := by
    have h1 := hu.2.1 w hw
    have h2 := hζper w hw
    have h3 := hτper w hw
    simp only [hv]
    rw [h1, h2, h3]
    simp
  have hvj (j : ℤ) (w : ℂ) (hw : w ∈ strip I.modulus) :
      v (w + (j * (2 * π) : ℝ) * Complex.I) = v w := by
    have hstep (k : ℤ) : v (w + ((k + 1 : ℤ) * (2 * π) : ℝ) * Complex.I) =
        v (w + (k * (2 * π) : ℝ) * Complex.I) := by
      have e1 : w + ((k + 1 : ℤ) * (2 * π) : ℝ) * Complex.I =
          (w + (k * (2 * π) : ℝ) * Complex.I) + (2 * π : ℝ) * Complex.I := by push_cast; ring
      rw [e1, hvper _ (hmemj k w hw)]
    induction j using Int.induction_on with
    | zero => simp
    | succ k ih => rw [hstep k, ih]
    | pred k ih =>
      have h := hstep (-(k : ℤ) - 1)
      rw [sub_add_cancel] at h
      rw [← h, ih]
  intro z hz
  have hzV : pt z ∈ I.outer.region ∩ e.domain I.time := by
    have h : pt z ∈ I.region := interior_subset (s := pt ⁻¹' I.region) hz
    rwa [hreg] at h
  obtain ⟨w0, hw0, hw0z⟩ : z ∈ logMap I.modulus I.map '' strip I.modulus := by
    rw [hLimg]; exact hzV
  set B : Set ℂ := strip I.modulus ∩ Metric.ball w0 π with hB
  have hBo : IsOpen B := hsopen.inter Metric.isOpen_ball
  have hw0B : w0 ∈ B := ⟨hw0, Metric.mem_ball_self Real.pi_pos⟩
  set f := logMap I.modulus I.map with hf
  have hfd : DifferentiableOn ℂ f B := hLd.mono Set.inter_subset_left
  have hfi : Set.InjOn f B := by
    intro a ha b hb hab
    obtain ⟨j, hj⟩ := hLinj a ha.1 b hb.1 hab
    have hd : dist b a < 2 * π := by
      have h1 := Metric.mem_ball.1 ha.2
      have h2 := Metric.mem_ball'.1 hb.2
      have h3 := dist_triangle b w0 a
      rw [dist_comm w0 b] at h2
      rw [dist_comm a w0] at h1
      linarith
    have hd' : |(j : ℝ)| * (2 * π) < 2 * π := by
      have e1 : dist b a = |(j : ℝ)| * (2 * π) := by
        rw [hj, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos Real.two_pi_pos]
      rwa [e1] at hd
    have hj1 : |(j : ℝ)| < 1 := by
      have := Real.two_pi_pos
      nlinarith
    have hj0 : j = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hj1)
    rw [hj, hj0]; simp
  set g := Function.invFunOn f B with hgdef
  have hgf : ∀ w ∈ B, g (f w) = w := fun w hw => hfi.leftInvOn_invFunOn hw
  have hfg : ∀ y ∈ f '' B, g y ∈ B ∧ f (g y) = y := fun y hy =>
    ⟨Function.invFunOn_mem hy, Function.invFunOn_eq hy⟩
  have himo : IsOpen (f '' B) :=
    (IGBlueprint.Lib.N4_1.imgWin ⟨B, hBo⟩ f hfd hfi).isOpen
  have hgd : DifferentiableOn ℂ g (f '' B) := fun y hy =>
    (SmallGammaGeodesics.CC.hasDerivAt_leftInv hBo hfd hfi hgf hy).differentiableAt
      |>.differentiableWithinAt
  have hzim : z ∈ f '' B := ⟨w0, hw0B, hw0z⟩
  have hga : AnalyticAt ℂ g z := hgd.analyticAt (himo.mem_nhds hzim)
  have hgz : g z ∈ strip I.modulus := (hfg z hzim).1.1
  have h := harmonicAt_comp_of_analyticAt hsopen hvh hga hgz
  refine (InnerProductSpace.harmonicAt_congr_nhds ?_).1 h
  filter_upwards [himo.mem_nhds hzim] with y hy
  obtain ⟨hyB, hfy⟩ := hfg y hy
  have hex : ∃ w : ℂ, w.re ∈ Set.Ioo 0 I.modulus ∧ w.im ∈ Set.Ico 0 fullTurn ∧
      I.logPoint w = pt y := by
    set j : ℤ := -⌊(g y).im / (2 * π)⌋ with hj
    refine ⟨g y + (j * (2 * π) : ℝ) * Complex.I, hmemj j _ hyB.1, ?_, ?_⟩
    · have h1 := Int.floor_le ((g y).im / (2 * π))
      have h2 := Int.lt_floor_add_one ((g y).im / (2 * π))
      rw [le_div_iff₀ Real.two_pi_pos] at h1
      rw [div_lt_iff₀ Real.two_pi_pos] at h2
      have e1 : (g y + (j * (2 * π) : ℝ) * Complex.I).im =
          (g y).im - ⌊(g y).im / (2 * π)⌋ * (2 * π) := by
        simp [hj]; ring
      rw [e1]
      refine ⟨by linarith, ?_⟩
      show _ < 2 * π
      linarith
    · rw [hlper, hlog _ hyB.1]
      exact congrArg pt hfy
  obtain ⟨h1, -, h3⟩ := Classical.epsilon_spec hex
  set w1 := Classical.epsilon fun w : ℂ => w.re ∈ Set.Ioo 0 I.modulus ∧
    w.im ∈ Set.Ico 0 fullTurn ∧ I.logPoint w = pt y with hw1
  have hf1 : f (g y) = f w1 := by
    have h4 : pt (f w1) = pt y := by rw [← hlog w1 h1]; exact h3
    rw [hfy]
    exact (OnePoint.coe_injective h4).symm
  obtain ⟨j, hj⟩ := hLinj (g y) hyB.1 w1 h1 hf1
  show v (g y) = v w1
  rw [hj, hvj j _ hyB.1]

/-! ### w2: E4 -/

theorem collar_periodic {m : ℝ} {u : ℂ → ℝ}
    (h1 : ∀ w ∈ strip m, u (w + (2 * π : ℝ) * Complex.I) = u w) :
    ∀ (j : ℤ) (w : ℂ), w ∈ strip m → u (w + (j * (2 * π) : ℝ) * Complex.I) = u w := by
  intro j w hw
  have hmemj (k : ℤ) : w + (k * (2 * π) : ℝ) * Complex.I ∈ strip m := by
    simpa [strip] using hw
  have hstep (k : ℤ) : u (w + ((k + 1 : ℤ) * (2 * π) : ℝ) * Complex.I) =
      u (w + (k * (2 * π) : ℝ) * Complex.I) := by
    have e1 : w + ((k + 1 : ℤ) * (2 * π) : ℝ) * Complex.I =
        (w + (k * (2 * π) : ℝ) * Complex.I) + (2 * π : ℝ) * Complex.I := by push_cast; ring
    rw [e1, h1 _ (hmemj k)]
  induction j using Int.induction_on with
  | zero => simp
  | succ k ih => rw [hstep k, ih]
  | pred k ih =>
    have h := hstep (-(k : ℤ) - 1)
    rw [sub_add_cancel] at h
    rw [← h, ih]

theorem collar_ref_harmonic (p : PairParameters) (I : AnnularCut) :
    InnerProductSpace.HarmonicOnNhd
      ((refWord p I).harmonic p.q (π * chi p.q / 2 - p.ρ * lam p.q / 2)) (Metric.ball (0 : ℂ) 1) := by
  intro z hz
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  have harg (a : ℝ) : InnerProductSpace.HarmonicAt (fun z : ℂ => (1 - z * cis (-a)).arg) z := by
    have hn : ‖cis (-a)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    have hs : 1 - z * cis (-a) ∈ Complex.slitPlane := by
      refine Or.inl ?_
      have h := (Complex.re_le_norm (z * cis (-a))).trans_lt
        (by rwa [norm_mul, hn, mul_one] : ‖z * cis (-a)‖ < 1)
      rw [Complex.sub_re, Complex.one_re]
      linarith
    have han : AnalyticAt ℂ (fun z : ℂ => Complex.log (1 - z * cis (-a))) z :=
      (analyticAt_const.sub (analyticAt_id.mul analyticAt_const)).clog hs
    refine (InnerProductSpace.harmonicAt_congr_nhds ?_).1 han.harmonicAt_im
    exact Filter.Eventually.of_forall fun y => Complex.log_im _
  have hc (c : ℝ) : InnerProductSpace.HarmonicAt (fun _ : ℂ => c) z :=
    (analyticAt_const (v := (c : ℂ))).harmonicAt_re
  set C : ℝ := π * chi p.q / 2 - p.ρ * lam p.q / 2 with hC
  set w := refWord p I with hw
  have h := ((hc (C - (w.w + (∑ i, w.ρ i * w.v i) / 2) / Real.sqrt p.q)).sub
    ((harg w.w).const_smul (c := 2 / Real.sqrt p.q))).sub
    ((harg (refForce I)).const_smul (c := p.ρ / Real.sqrt p.q))
  refine (InnerProductSpace.harmonicAt_congr_nhds ?_).1 h
  refine Filter.Eventually.of_forall fun y => ?_
  have e1 : ∑ i : w.Idx, w.ρ i / Real.sqrt p.q * (1 - y * cis (-w.v i)).arg =
      p.ρ / Real.sqrt p.q * (1 - y * cis (-refForce I)).arg := by
    exact Fin.sum_univ_one (fun i => w.ρ i / Real.sqrt p.q * (1 - y * cis (-w.v i)).arg)
  simp only [CircleWord.harmonic, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, e1]

theorem collar_ref_eq (p : PairParameters) (I : AnnularCut) (C : ℝ) (z : ℂ) :
    (refWord p I).harmonic p.q C z =
      C - ((refRay I).w I.time + p.ρ * refForce I / 2) / Real.sqrt p.q -
        2 / Real.sqrt p.q * (1 - z * cis (-(refRay I).w I.time)).arg -
        p.ρ / Real.sqrt p.q * (1 - z * cis (-refForce I)).arg := by
  have h1 : ∑ i : (refWord p I).Idx, (refWord p I).ρ i * (refWord p I).v i = p.ρ * refForce I :=
    Fin.sum_univ_one _
  have h2 : ∑ i : (refWord p I).Idx, (refWord p I).ρ i / Real.sqrt p.q *
      (1 - z * cis (-(refWord p I).v i)).arg =
      p.ρ / Real.sqrt p.q * (1 - z * cis (-refForce I)).arg := Fin.sum_univ_one _
  unfold CircleWord.harmonic
  rw [h1, h2]
  rfl

theorem collar_arg_one_sub_cis {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 2 * π) :
    (1 - cis θ).arg = (θ - π) / 2 := by
  have hs : 0 < Real.sin (θ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have e : 1 - cis θ = (2 * Real.sin (θ / 2) : ℝ) *
      (Complex.cos (((θ - π) / 2 : ℝ) : ℂ) + Complex.sin (((θ - π) / 2 : ℝ) : ℂ) * Complex.I) := by
    have hc : Real.cos ((θ - π) / 2) = Real.sin (θ / 2) := by
      rw [show (θ - π) / 2 = θ / 2 - π / 2 by ring, Real.cos_sub_pi_div_two]
    have hsn : Real.sin ((θ - π) / 2) = -Real.cos (θ / 2) := by
      rw [show (θ - π) / 2 = θ / 2 - π / 2 by ring, Real.sin_sub_pi_div_two]
    have h2 : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have h := Real.cos_two_mul' (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring, Real.cos_sq'] at h
      linarith
    have h3 : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
      have h := Real.sin_two_mul (θ / 2)
      rwa [show 2 * (θ / 2) = θ by ring] at h
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, hc, hsn]
    unfold cis
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, h2, h3]
    push_cast
    ring
  rw [e, Complex.arg_mul_cos_add_sin_mul_I (by linarith)]
  exact ⟨by linarith, by linarith⟩

/-- The reference mean at the point of the circle which the strip point `y·i` goes to. -/
theorem collar_edge_value (p : PairParameters) (I : AnnularCut) (hp : p.good) {β : ℝ}
    (h1 : (refRay I).w I.time - 2 * π < β) (h2 : β < (refRay I).w I.time)
    (hf : refForce I - (refRay I).w I.time ∈ Ioo (-(2 * π)) 0) (hβ : β ≠ refForce I) :
    (refWord p I).harmonic p.q (π * chi p.q / 2 - p.ρ * lam p.q / 2) (cis β) =
      π * chi p.q / 2 - AnnularCut.γ p * β +
        (if refForce I < β then -lam p.q else lam p.q - p.r) := by
  set a := (refRay I).w I.time with ha
  set v := refForce I with hv
  have hq : 0 < Real.sqrt p.q := Real.sqrt_pos.2 hp.1.1
  have hcis (x c : ℝ) : cis x * cis (-c) = cis (x - c) := by
    unfold cis; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hturn (x : ℝ) : cis (x + 2 * π) = cis x := by
    unfold cis
    rw [show (((x + 2 * π : ℝ)) : ℂ) * Complex.I = (x : ℂ) * Complex.I + 2 * π * Complex.I by
      push_cast; ring, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hA : (1 - cis β * cis (-a)).arg = (β - a + π) / 2 := by
    rw [hcis, ← hturn (β - a), collar_arg_one_sub_cis (by linarith) (by linarith)]
    ring
  have hγ : AnnularCut.γ p = (p.ρ + 2) / (2 * Real.sqrt p.q) := by
    unfold AnnularCut.γ fullTurn PairParameters.ρ PairParameters.left PairParameters.right lam InteractingSLE.sleLambda
    field_simp
    ring
  have hr : p.r = lam p.q * (p.ρ + 2) := by
    have h : lam p.q ≠ 0 := by
      unfold lam InteractingSLE.sleLambda; exact (div_pos Real.pi_pos hq).ne'
    unfold PairParameters.ρ PairParameters.left PairParameters.right
    field_simp
    ring
  rw [collar_ref_eq, ← ha, ← hv, hA, hcis]
  split_ifs with h
  · have hB : (1 - cis (β - v)).arg = (β - v - π) / 2 := by
      rw [collar_arg_one_sub_cis (by linarith) (by linarith [hf.1])]
    rw [hB, hγ]
    unfold lam InteractingSLE.sleLambda
    field_simp
    ring
  · have h' : β < v := lt_of_le_of_ne (not_lt.1 h) hβ
    have hB : (1 - cis (β - v)).arg = (β - v + π) / 2 := by
      rw [← hturn (β - v), collar_arg_one_sub_cis (by linarith [hf.2]) (by linarith)]
      ring
    rw [hB, hγ, hr]
    unfold lam InteractingSLE.sleLambda
    field_simp
    ring

/-- A periodic function of the strip which tends to zero at the left edge does so uniformly. -/
theorem collar_uniform {m : ℝ} (hm : 0 < m) {u : ℂ → ℝ}
    (hper : ∀ (j : ℤ) (w : ℂ), w ∈ strip m → u (w + (j * (2 * π) : ℝ) * Complex.I) = u w)
    (hlim : ∀ y : ℝ, Tendsto u (𝓝[strip m] ((y : ℂ) * Complex.I)) (𝓝 0)) :
    ∀ ε > 0, ∃ δ > 0, ∀ w ∈ strip m, w.re < δ → |u w| < ε := by
  intro ε hε
  by_contra h
  push Not at h
  have h' : ∀ n : ℕ, ∃ w ∈ strip m, w.im ∈ Icc 0 (2 * π) ∧ w.re < 1 / (n + 1) ∧ ε ≤ |u w| := by
    intro n
    obtain ⟨w, hw, hwr, hwu⟩ := h (1 / (n + 1)) (by positivity)
    set j : ℤ := -⌊w.im / (2 * π)⌋ with hj
    have hre : (w + (j * (2 * π) : ℝ) * Complex.I).re = w.re := by simp
    have him : (w + (j * (2 * π) : ℝ) * Complex.I).im = w.im - ⌊w.im / (2 * π)⌋ * (2 * π) := by
      simp [hj]; ring
    refine ⟨w + (j * (2 * π) : ℝ) * Complex.I, ?_, ?_, hre ▸ hwr, (hper j w hw).symm ▸ hwu⟩
    · show (w + (j * (2 * π) : ℝ) * Complex.I).re ∈ Ioo 0 m
      rw [hre]; exact hw
    · have h1 := Int.floor_le (w.im / (2 * π))
      have h2 := Int.lt_floor_add_one (w.im / (2 * π))
      rw [le_div_iff₀ Real.two_pi_pos] at h1
      rw [div_lt_iff₀ Real.two_pi_pos] at h2
      rw [him]
      exact ⟨by linarith, by linarith⟩
  choose w hws hwi hwr hwu using h'
  have hK : IsCompact ((Icc 0 m) ×ℂ (Icc 0 (2 * π))) := isCompact_Icc.reProdIm isCompact_Icc
  have hmem : ∀ n, w n ∈ (Icc 0 m) ×ℂ (Icc 0 (2 * π)) := fun n =>
    ⟨Ioo_subset_Icc_self (hws n), hwi n⟩
  obtain ⟨a, -, φ, hφ, ha⟩ := hK.tendsto_subseq hmem
  have hare : a.re = 0 := by
    have h1 : Tendsto (fun n => (w (φ n)).re) atTop (𝓝 a.re) :=
      (Complex.continuous_re.tendsto a).comp ha
    have h2 : Tendsto (fun n => (w (φ n)).re) atTop (𝓝 0) := by
      refine squeeze_zero (fun n => (hws (φ n)).1.le) (fun n => (hwr (φ n)).le) ?_
      exact (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
    exact tendsto_nhds_unique h1 h2
  have haI : a = (a.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [hare]
  have h1 : Tendsto (fun n => w (φ n)) atTop (𝓝[strip m] ((a.im : ℂ) * Complex.I)) :=
    tendsto_nhdsWithin_iff.2 ⟨haI ▸ ha, Eventually.of_forall fun n => hws (φ n)⟩
  have h2 := ((hlim a.im).comp h1).abs
  rw [abs_zero] at h2
  have h3 := ge_of_tendsto' h2 fun n => hwu (φ n)
  linarith

/-- Zero horizontal limits at all but countably many heights give a two dimensional limit at every height. -/
theorem collar_zero {m : ℝ} (hm : 0 < m) {u : ℂ → ℝ}
    (hu : InnerProductSpace.HarmonicOnNhd u (strip m)) {y0 r M : ℝ} (hr : 0 < r) (hrm : r ≤ m)
    (hM : ∀ w ∈ strip m, ‖w - (y0 : ℂ) * Complex.I‖ < r → |u w| ≤ M) {E : Set ℝ} (hE : E.Countable)
    (hlim : ∀ y ∉ E, Tendsto (fun x : ℝ => u (x + y * Complex.I)) (𝓝[>] 0) (𝓝 0)) :
    Tendsto u (𝓝[strip m] ((y0 : ℂ) * Complex.I)) (𝓝 0) := by
  set a : ℂ := (y0 : ℂ) * Complex.I with ha
  set v : ℂ → ℝ := fun w => u (a + w) with hv
  have hmem (w : ℂ) (h0 : 0 < w.re) (hw : ‖w‖ < r) : a + w ∈ strip m := by
    have h1 : (a + w).re = w.re := by simp [ha]
    show (a + w).re ∈ Ioo 0 m
    rw [h1]
    exact ⟨h0, (Complex.re_le_norm w).trans_lt (hw.trans_le hrm)⟩
  have hvh : InnerProductSpace.HarmonicOnNhd v {w | 0 < w.re ∧ ‖w‖ < r} := fun w hw => by
    have hsopen : IsOpen (strip m) :=
      (isOpen_Ioo (a := (0 : ℝ)) (b := m)).preimage Complex.continuous_re
    exact harmonicAt_comp_of_analyticAt hsopen hu (analyticAt_const.add analyticAt_id)
      (hmem w hw.1 hw.2)
  have hvM : ∀ w : ℂ, 0 < w.re → ‖w‖ < r → |v w| ≤ M := fun w h0 hw =>
    hM _ (hmem w h0 hw) (by rwa [add_sub_cancel_left])
  have hE' : ((fun y => y + y0) ⁻¹' E).Countable := hE.preimage (add_left_injective y0)
  have h := tendsto_zero_of_horizontal hr hvh hvM hE' fun y hy _ => by
    refine (hlim (y + y0) hy).congr fun x => ?_
    show u _ = u (a + (x + y * Complex.I))
    congr 1
    rw [ha]; push_cast; ring
  have hsub : Tendsto (fun w => w - a) (𝓝[strip m] a) (𝓝[{w | 0 < w.re}] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h1 : Tendsto (fun w : ℂ => w - a) (𝓝 a) (𝓝 (a - a)) :=
        (continuous_id.sub continuous_const).tendsto a
      rw [sub_self] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with w hw
      have h1 : (w - a).re = w.re := by simp [ha]
      show 0 < (w - a).re
      rw [h1]; exact hw.1
  refine (h.comp hsub).congr fun w => ?_
  show u (a + (w - a)) = u w
  rw [add_sub_cancel]

/-- E4: on a collar of the inner edge the annular field is absolutely continuous with respect to the disk field of
the reference (Markov property and Cameron-Martin; the two means agree on the inner edge). -/
theorem collar_equivalent (p : PairParameters) (I : AnnularCut) (hp : p.good) (hI : I.marked)
    (hs : I.separated) (ht : TipRead I) (x' : ℝ) (hx : x' ∈ Ioo 0 I.modulus) :
    IsProbabilityMeasure (I.gaussian p) ∧ collar I x' ≤ I.window ∧
      (I.gaussian p).map (restrictField (collar I x')) ≪ (refLaw p I).map (toCollar p I x') := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have he : (refRay I).generated ∧ I.stub = (refRay I).prefixTo I.time ∧ ReadsTip I (refRay I) :=
    Classical.epsilon_spec ht
  obtain ⟨hf, hF, -, -, hreg, hO, -, hpole, -⟩ := cut_data hI he.1 he.2.1
  have hV : pole ∉ I.outer.region ∩ (refRay I).domain I.time := fun h => hpole h.1
  obtain ⟨hLd, hLpt, hLV, hLinj, hLim⟩ := logMap_props hF hV
  set L := logMap I.modulus I.map with hL
  have hsopen : IsOpen (strip I.modulus) :=
    (isOpen_Ioo (a := (0 : ℝ)) (b := I.modulus)).preimage Complex.continuous_re
  have hspre : IsPreconnected (strip I.modulus) :=
    ((convex_Ioo (0 : ℝ) I.modulus).linear_preimage Complex.reLm).isPreconnected
  have hmemj (j : ℤ) (w : ℂ) (hw : w ∈ strip I.modulus) :
      w + (j * (2 * π) : ℝ) * Complex.I ∈ strip I.modulus := by
    simpa [strip] using hw
  have hlog (w : ℂ) (hw : w ∈ strip I.modulus) : I.logPoint w = pt (L w) := by
    rw [hLpt w hw]; rfl
  -- open sets of the strip have open images
  have hopen : ∀ s ⊆ strip I.modulus, IsOpen s → IsOpen (L '' s) := by
    have han : AnalyticOnNhd ℂ L (strip I.modulus) := hLd.analyticOnNhd hsopen
    rcases han.is_constant_or_isOpen hspre with ⟨c, hc⟩ | h
    · exfalso
      have hw1 : ((I.modulus / 2 : ℝ) : ℂ) ∈ strip I.modulus := by
        show (((I.modulus / 2 : ℝ) : ℂ)).re ∈ Ioo 0 I.modulus
        rw [Complex.ofReal_re]; exact ⟨by linarith, by linarith⟩
      have hw2 : ((I.modulus / 4 : ℝ) : ℂ) ∈ strip I.modulus := by
        show (((I.modulus / 4 : ℝ) : ℂ)).re ∈ Ioo 0 I.modulus
        rw [Complex.ofReal_re]; exact ⟨by linarith, by linarith⟩
      obtain ⟨j, hj⟩ := hLinj _ hw1 _ hw2 ((hc _ hw1).trans (hc _ hw2).symm)
      have h := congrArg Complex.re hj
      simp at h
      linarith
    · exact h
  -- the window is the image of the strip
  have hpts : points I.window = L '' strip I.modulus := by
    show interior (pt ⁻¹' I.region) = _
    rw [hLim, hreg]
    exact ((hO.inter hf.1.1.2.1.1).preimage OnePoint.continuous_coe).interior_eq
  have hcol : points (collar I x') = L '' {w | w.re ∈ Ioo 0 x'} := by
    have hsub : {w : ℂ | w.re ∈ Ioo 0 x'} ⊆ strip I.modulus := fun w hw => ⟨hw.1, hw.2.trans hx.2⟩
    have e : pt ⁻¹' (I.logPoint '' {w : ℂ | w.re ∈ Ioo 0 x'}) = L '' {w | w.re ∈ Ioo 0 x'} := by
      ext z
      constructor
      · rintro ⟨w, hw, hwz⟩
        refine ⟨w, hw, OnePoint.coe_injective ?_⟩
        show pt (L w) = pt z
        rw [← hlog w (hsub hw), hwz]
      · rintro ⟨w, hw, rfl⟩
        exact ⟨w, hw, hlog w (hsub hw)⟩
    show interior (pt ⁻¹' (I.logPoint '' {w : ℂ | w.re ∈ Ioo 0 x'})) = _
    rw [e]
    exact (hopen _ hsub ((isOpen_Ioo (a := (0 : ℝ)) (b := x')).preimage
      Complex.continuous_re)).interior_eq
  have hVA : collar I x' ≤ I.window := by
    show points (collar I x') ⊆ points I.window
    rw [hcol, hpts]
    exact image_mono fun w hw => ⟨hw.1, hw.2.trans hx.2⟩
  -- the reference chart on the window
  obtain ⟨hr1, hr2, -, hr3, hr4, hr5, hr6, -, -⟩ := ref_read I hI ht
  have hstrip : I.openStrip = strip I.modulus := rfl
  rw [hstrip] at hr1 hr2 hr3 hr4 hr5 hr6
  obtain ⟨α, -, hαa, hαp, hαd, hFα, hFt, ⟨hac, -, hah, hap, haα⟩, hbl, hbh, hbp, hbπ⟩ := ref_data hI ht
  obtain ⟨⟨hζd, -, -⟩, hζp, hζh, hτl, -, hτh, hτp⟩ := cut_lift hI
  -- the stub map is periodic
  have hSj (j : ℤ) (w : ℂ) (hw : w ∈ strip I.modulus) :
      stubMap I (w + (j * (2 * π) : ℝ) * Complex.I) = stubMap I w := by
    have e : I.logPoint (w + (j * (2 * π) : ℝ) * Complex.I) = I.logPoint w := by
      unfold AnnularCut.logPoint
      have e1 : w + (j * (2 * π) : ℝ) * Complex.I - (I.modulus : ℂ) =
          (w - I.modulus) + j * (2 * π * Complex.I) := by push_cast; ring
      rw [e1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    show value ((refRay I).j I.time (I.logPoint _)) = value ((refRay I).j I.time (I.logPoint _))
    rw [e]
  -- the point of the strip over a point of the window
  have hsp : ∀ w ∈ strip I.modulus, ∃ j : ℤ,
      stripPoint I (L w) = w + (j * (2 * π) : ℝ) * Complex.I := by
    intro w hw
    have hex : ∃ w' : ℂ, w'.re ∈ Ioo 0 I.modulus ∧ w'.im ∈ Ico 0 fullTurn ∧
        I.logPoint w' = pt (L w) := by
      set j : ℤ := -⌊w.im / (2 * π)⌋ with hj
      refine ⟨w + (j * (2 * π) : ℝ) * Complex.I, hmemj j _ hw, ?_, ?_⟩
      · have h1 := Int.floor_le (w.im / (2 * π))
        have h2 := Int.lt_floor_add_one (w.im / (2 * π))
        rw [le_div_iff₀ Real.two_pi_pos] at h1
        rw [div_lt_iff₀ Real.two_pi_pos] at h2
        have e1 : (w + (j * (2 * π) : ℝ) * Complex.I).im =
            w.im - ⌊w.im / (2 * π)⌋ * (2 * π) := by
          simp [hj]; ring
        rw [e1]
        refine ⟨by linarith, ?_⟩
        show _ < 2 * π
        linarith
      · rw [← hlog w hw]
        unfold AnnularCut.logPoint
        have e1 : w + (j * (2 * π) : ℝ) * Complex.I - (I.modulus : ℂ) =
            (w - I.modulus) + j * (2 * π * Complex.I) := by push_cast; ring
        rw [e1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have h : (stripPoint I (L w)).re ∈ Ioo 0 I.modulus ∧ (stripPoint I (L w)).im ∈ Ico 0 fullTurn ∧
        I.logPoint (stripPoint I (L w)) = pt (L w) := Classical.epsilon_spec hex
    have h' : pt (L w) = pt (L (stripPoint I (L w))) := by
      rw [← hlog _ h.1]; exact h.2.2.symm
    exact hLinj w hw _ h.1 (OnePoint.coe_injective h')
  have hdp : ∀ w ∈ strip I.modulus, diskPoint I (L w) = stubMap I w := by
    intro w hw
    obtain ⟨j, hj⟩ := hsp w hw
    show stubMap I (stripPoint I (L w)) = stubMap I w
    rw [hj, hSj j w hw]
  have himg : diskPoint I '' points I.window = stubMap I '' strip I.modulus := by
    rw [hpts, image_image]
    exact image_congr hdp
  -- local inverses of the maps of the strip
  have hinv : ∀ (g : ℂ → ℂ), DifferentiableOn ℂ g (strip I.modulus) →
      (∀ w ∈ strip I.modulus, ∀ w' ∈ strip I.modulus, g w = g w' →
        ∃ j : ℤ, w' = w + (j * (2 * π) : ℝ) * Complex.I) →
      ∀ w0 ∈ strip I.modulus, ∃ σ : ℂ → ℂ, AnalyticAt ℂ σ (g w0) ∧ σ (g w0) = w0 ∧
        ∀ᶠ z in 𝓝 (g w0), σ z ∈ strip I.modulus ∧ g (σ z) = z := by
    intro g hg hginj w0 hw0
    set B : Set ℂ := strip I.modulus ∩ Metric.ball w0 π with hB
    have hBo : IsOpen B := hsopen.inter Metric.isOpen_ball
    have hw0B : w0 ∈ B := ⟨hw0, Metric.mem_ball_self Real.pi_pos⟩
    have hgd : DifferentiableOn ℂ g B := hg.mono inter_subset_left
    have hgi : InjOn g B := by
      intro a ha b hb hab
      obtain ⟨j, hj⟩ := hginj a ha.1 b hb.1 hab
      have hd : dist b a < 2 * π := by
        have h1 := Metric.mem_ball.1 ha.2
        have h2 := Metric.mem_ball'.1 hb.2
        have h3 := dist_triangle b w0 a
        rw [dist_comm w0 b] at h2
        rw [dist_comm a w0] at h1
        linarith
      have hd' : |(j : ℝ)| * (2 * π) < 2 * π := by
        have e1 : dist b a = |(j : ℝ)| * (2 * π) := by
          rw [hj, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
            Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos Real.two_pi_pos]
        rwa [e1] at hd
      have hj1 : |(j : ℝ)| < 1 := by
        have := Real.two_pi_pos
        nlinarith
      have hj0 : j = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hj1)
      rw [hj, hj0]; simp
    set σ := Function.invFunOn g B with hσ
    have hσg : ∀ w ∈ B, σ (g w) = w := fun w hw => hgi.leftInvOn_invFunOn hw
    have hgσ : ∀ y ∈ g '' B, σ y ∈ B ∧ g (σ y) = y := fun y hy =>
      ⟨Function.invFunOn_mem hy, Function.invFunOn_eq hy⟩
    have himo : IsOpen (g '' B) :=
      (IGBlueprint.Lib.N4_1.imgWin ⟨B, hBo⟩ g hgd hgi).isOpen
    have hσd : DifferentiableOn ℂ σ (g '' B) := fun y hy =>
      (SmallGammaGeodesics.CC.hasDerivAt_leftInv hBo hgd hgi hσg hy).differentiableAt
        |>.differentiableWithinAt
    have hz : g w0 ∈ g '' B := ⟨w0, hw0B, rfl⟩
    refine ⟨σ, hσd.analyticAt (himo.mem_nhds hz), hσg w0 hw0B, ?_⟩
    filter_upwards [himo.mem_nhds hz] with y hy
    exact ⟨(hgσ y hy).1.1, (hgσ y hy).2⟩
  -- the reference chart is conformal
  have hlper (j : ℤ) (w : ℂ) (hw : w ∈ strip I.modulus) :
      L (w + (j * (2 * π) : ℝ) * Complex.I) = L w := by
    have e : I.logPoint (w + (j * (2 * π) : ℝ) * Complex.I) = I.logPoint w := by
      unfold AnnularCut.logPoint
      have e1 : w + (j * (2 * π) : ℝ) * Complex.I - (I.modulus : ℂ) =
          (w - I.modulus) + j * (2 * π * Complex.I) := by push_cast; ring
      rw [e1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    refine OnePoint.coe_injective ?_
    show pt (L _) = pt (L w)
    rw [← hlog _ (hmemj j w hw), ← hlog w hw, e]
  have hfd : DifferentiableOn ℂ (diskPoint I) (points I.window) := by
    intro z hz
    rw [hpts] at hz
    obtain ⟨w0, hw0, rfl⟩ := hz
    obtain ⟨σ, hσa, hσ0, hσ⟩ := hinv L hLd hLinj w0 hw0
    have h : DifferentiableAt ℂ (fun z => stubMap I (σ z)) (L w0) := by
      have h0 : DifferentiableAt ℂ (stubMap I) (σ (L w0)) := by
        rw [hσ0]
        exact hr1.differentiableAt (hsopen.mem_nhds hw0)
      exact h0.comp (L w0) hσa.differentiableAt
    refine (h.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [hσ] with z hz
    rw [← hdp _ hz.1, hz.2]
  have hfi : InjOn (diskPoint I) (points I.window) := by
    intro a ha b hb h
    rw [hpts] at ha hb
    obtain ⟨w, hw, rfl⟩ := ha
    obtain ⟨w', hw', rfl⟩ := hb
    rw [hdp w hw, hdp w' hw'] at h
    obtain ⟨j, hj⟩ := hr3 w hw w' hw' h
    rw [hj, hlper j w hw]
  have hfD : MapsTo (diskPoint I) (points I.window) (Metric.ball 0 1) := by
    intro z hz
    rw [hpts] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    rw [hdp w hw, mem_ball_zero_iff]
    exact hr2 w hw
  have himgV : diskPoint I '' points (collar I x') = stubMap I '' {w | w.re ∈ Ioo 0 x'} := by
    rw [hcol, image_image]
    exact image_congr fun w hw => hdp w ⟨hw.1, hw.2.trans hx.2⟩
  have hne : (points (collar I x')).Nonempty := by
    rw [hcol]
    refine Set.Nonempty.image _ ⟨((x' / 2 : ℝ) : ℂ), ?_⟩
    show (((x' / 2 : ℝ) : ℂ)).re ∈ Ioo 0 x'
    rw [Complex.ofReal_re]; exact ⟨by linarith [hx.1], by linarith [hx.1]⟩
  have hclO : closure (diskPoint I '' points (collar I x')) ∩ Metric.ball 0 1 ⊆
      diskPoint I '' points I.window := by
    rintro ζ ⟨hζ, hζ1⟩
    rw [himg]
    rw [himgV, mem_closure_iff_seq_limit] at hζ
    obtain ⟨z, hz, hzl⟩ := hζ
    have h' : ∀ n, ∃ w : ℂ, w.re ∈ Ioo 0 x' ∧ w.im ∈ Icc 0 (2 * π) ∧ stubMap I w = z n := by
      intro n
      obtain ⟨w, hw, hwz⟩ := hz n
      set j : ℤ := -⌊w.im / (2 * π)⌋ with hj
      have hre : (w + (j * (2 * π) : ℝ) * Complex.I).re = w.re := by simp
      have him : (w + (j * (2 * π) : ℝ) * Complex.I).im = w.im - ⌊w.im / (2 * π)⌋ * (2 * π) := by
        simp [hj]; ring
      refine ⟨w + (j * (2 * π) : ℝ) * Complex.I, ?_, ?_,
        (hSj j w ⟨hw.1, hw.2.trans hx.2⟩).trans hwz⟩
      · rw [hre]; exact hw
      · have h1 := Int.floor_le (w.im / (2 * π))
        have h2 := Int.lt_floor_add_one (w.im / (2 * π))
        rw [le_div_iff₀ Real.two_pi_pos] at h1
        rw [div_lt_iff₀ Real.two_pi_pos] at h2
        rw [him]
        exact ⟨by linarith, by linarith⟩
    choose w hwr hwi hwz using h'
    have hK : IsCompact ((Icc 0 x') ×ℂ (Icc 0 (2 * π))) := isCompact_Icc.reProdIm isCompact_Icc
    have hmem : ∀ n, w n ∈ (Icc 0 x') ×ℂ (Icc 0 (2 * π)) := fun n =>
      ⟨Ioo_subset_Icc_self (hwr n), hwi n⟩
    obtain ⟨a, ha, φ, hφ, hlim⟩ := hK.tendsto_subseq hmem
    have hzφ : Tendsto (fun n => stubMap I (w (φ n))) atTop (𝓝 ζ) := by
      simp only [hwz]
      exact hzl.comp hφ.tendsto_atTop
    have hws : ∀ n, w (φ n) ∈ strip I.modulus := fun n => ⟨(hwr _).1, (hwr _).2.trans hx.2⟩
    rcases ha.1.1.eq_or_lt with h0 | h0
    · exfalso
      have haI : a = (a.im : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [← h0]
      have h1 : Tendsto (fun n => w (φ n)) atTop (𝓝[strip I.modulus] ((a.im : ℂ) * Complex.I)) :=
        tendsto_nhdsWithin_iff.2 ⟨haI ▸ hlim, Eventually.of_forall hws⟩
      have h2 : ‖ζ‖ = 1 := tendsto_nhds_unique hzφ.norm ((hr6 a.im).comp h1)
      have h3 : ‖ζ‖ < 1 := mem_ball_zero_iff.1 hζ1
      linarith
    · have has : a ∈ strip I.modulus := ⟨h0, ha.1.2.trans_lt hx.2⟩
      refine ⟨a, has, ?_⟩
      exact tendsto_nhds_unique
        ((hr1.continuousOn.continuousAt (hsopen.mem_nhds has)).tendsto.comp hlim) hzφ
  obtain ⟨r0, hr0, hann⟩ := hr4
  have hann' : ∀ z : ℂ, r0 < ‖z‖ → ‖z‖ < 1 → z ∈ diskPoint I '' points I.window := by
    intro z h1 h2
    rw [himg]
    exact hann z h1 h2
  -- the two means
  set M := (refWord p I).harmonic p.q (π * chi p.q / 2 - p.ρ * lam p.q / 2) with hMdef
  have hMh : InnerProductSpace.HarmonicOnNhd M (Metric.ball 0 1) := collar_ref_harmonic p I
  have hMc : ContinuousOn M (Metric.ball 0 1) := fun z hz =>
    (hMh z hz).1.continuousAt.continuousWithinAt
  have hMl : LocallyIntegrableOn M (points dWin) := by
    rw [IGBlueprint.Lib.N21_1Pair.points_diskWin]
    exact hMc.locallyIntegrableOn Metric.isOpen_ball.measurableSet
  have hu := (AnnularCut.harmonicCylinder_iff p I _).1 (AnnularCut.regularMean_spec p hI)
  have hs' : (refWord p I).strength p.q = chi p.q + AnnularCut.γ p := by
    have htot : (refWord p I).total = p.ρ := by
      change ∑ _i : Fin 1, p.ρ = p.ρ
      exact Fin.sum_univ_one _
    have hq : 0 < Real.sqrt p.q := Real.sqrt_pos.2 hp.1.1
    unfold CircleWord.strength AnnularCut.γ fullTurn
    rw [htot]
    congr 1
    unfold PairParameters.ρ PairParameters.left PairParameters.right lam InteractingSLE.sleLambda
    field_simp
    ring
  set u0 : ℂ → ℝ := fun w => I.regularMean p w - AnnularCut.γ p * w.im -
    (refWord p I).strength p.q * refArg I w + chi p.q * refTurn I w with hu0
  have hu0p : ∀ (j : ℤ) (w : ℂ), w ∈ strip I.modulus →
      u0 (w + (j * (2 * π) : ℝ) * Complex.I) = u0 w := by
    refine collar_periodic fun w hw => ?_
    have h1 : I.regularMean p (w + (2 * π : ℝ) * Complex.I) = I.regularMean p w := hu.2.1 w hw
    simp only [hu0]
    rw [h1, hap w hw, hbp w hw, hs']
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
      Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
    ring
  set u : ℂ → ℝ := fun w => u0 w - M (stubMap I w) with hudef
  have hup : ∀ (j : ℤ) (w : ℂ), w ∈ strip I.modulus →
      u (w + (j * (2 * π) : ℝ) * Complex.I) = u w := fun j w hw => by
    simp only [hudef]
    rw [hu0p j w hw, hSj j w hw]
  have huh : InnerProductSpace.HarmonicOnNhd u (strip I.modulus) := by
    intro w hw
    have h1 : InnerProductSpace.HarmonicAt (I.regularMean p) w := hu.1 w hw
    have h2 : InnerProductSpace.HarmonicAt (fun w : ℂ => w.im) w :=
      (analyticAt_id (𝕜 := ℂ) (z := w)).harmonicAt_im
    have h3 : InnerProductSpace.HarmonicAt (refArg I) w := hah w hw
    have h4 : InnerProductSpace.HarmonicAt (refTurn I) w := hbh w hw
    have h5 : InnerProductSpace.HarmonicAt (fun w => M (stubMap I w)) w :=
      harmonicAt_comp_of_analyticAt Metric.isOpen_ball hMh
        (hr1.analyticAt (hsopen.mem_nhds hw)) (mem_ball_zero_iff.2 (hr2 w hw))
    have h := (((h1.sub (h2.const_smul (c := AnnularCut.γ p))).sub
      (h3.const_smul (c := (refWord p I).strength p.q))).add
      (h4.const_smul (c := chi p.q))).sub h5
    refine (InnerProductSpace.harmonicAt_congr_nhds ?_).1 h
    refine Filter.Eventually.of_forall fun z => ?_
    simp only [hudef, hu0, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  set E : Set ℝ := range (fun j : ℤ => I.driver + fullTurn * j) ∪
    range (fun j : ℤ => I.force + fullTurn * j) with hE
  have hEc : E.Countable := (countable_range _).union (countable_range _)
  have hfm := (ref_force_mem hI ht).2 hs
  have hbank : ∀ y ∉ E, Tendsto u (𝓝[strip I.modulus] ((y : ℂ) * Complex.I)) (𝓝 0) := by
    intro y hy
    set n : ℤ := ⌊(y - I.driver) / (2 * π)⌋ with hn
    set t := y - n * (2 * π) with htd
    have hy' : ∀ j : ℤ, t ≠ I.driver + fullTurn * j ∧ t ≠ I.force + fullTurn * j := by
      intro j
      constructor
      · intro h
        refine hy (Or.inl ⟨j + n, ?_⟩)
        have e : fullTurn = 2 * π := rfl
        simp only [e] at h ⊢
        push_cast; linarith
      · intro h
        refine hy (Or.inr ⟨j + n, ?_⟩)
        have e : fullTurn = 2 * π := rfl
        simp only [e] at h ⊢
        push_cast; linarith
    have h1 := Int.floor_le ((y - I.driver) / (2 * π))
    have h2 := Int.lt_floor_add_one ((y - I.driver) / (2 * π))
    rw [← hn, le_div_iff₀ Real.two_pi_pos] at h1
    rw [← hn, div_lt_iff₀ Real.two_pi_pos] at h2
    have htl : I.driver < t := by
      refine lt_of_le_of_ne (by linarith) fun h => (hy' 0).1 ?_
      simp [← h]
    have htr : t < I.driver + 2 * π := by linarith
    have htf : t ≠ I.force := fun h => (hy' 0).2 (by simp [h])
    have hsep : I.force - I.driver ∈ Ioo 0 (2 * π) := hs
    have hfl : I.driver < I.force := by linarith [hsep.1]
    have hfr : I.force < I.driver + 2 * π := by linarith [hsep.2]
    have hβ1 : (refRay I).w I.time - 2 * π < α t := by
      rw [← hαd, ← hαp]; exact hαa htr
    have hβ2 : α t < (refRay I).w I.time := by
      rw [← hαd]; exact hαa htl
    have hβ3 : α t ≠ refForce I := by
      rw [hFα]; exact fun h => htf (hαa.injective h)
    have hval := collar_edge_value p I hp hβ1 hβ2 hfm hβ3
    rw [← hMdef] at hval
    have hMat : ContinuousAt M (cis (α t)) := by
      have hsl (c : ℝ) (h0 : α t - c ≠ 0) (hl : -(2 * π) < α t - c) (hr : α t - c < 2 * π) :
          ContinuousAt (fun z : ℂ => (1 - z * cis (-c)).arg) (cis (α t)) := by
        have e : cis (α t) * cis (-c) = cis (α t - c) := by
          unfold cis; rw [← Complex.exp_add]; congr 1; push_cast; ring
        have hmem : 1 - cis (α t) * cis (-c) ∈ Complex.slitPlane := by
          refine Or.inl ?_
          have hc : Real.cos (α t - c) ≠ 1 := fun h =>
            h0 ((Real.cos_eq_one_iff_of_lt_of_lt hl hr).1 h)
          have hre : (cis (α t - c)).re = Real.cos (α t - c) := Complex.exp_ofReal_mul_I_re _
          rw [e, Complex.sub_re, Complex.one_re, hre, sub_pos]
          exact lt_of_le_of_ne (Real.cos_le_one _) hc
        exact ContinuousAt.comp (g := Complex.arg) (Complex.continuousAt_arg hmem)
          (continuousAt_const.sub (continuousAt_id.mul continuousAt_const))
      have hA := hsl ((refRay I).w I.time) (sub_neg.2 hβ2).ne (by linarith)
        (by linarith [Real.two_pi_pos])
      have hB := hsl (refForce I) (sub_ne_zero.2 hβ3) (by linarith [hfm.2]) (by linarith [hfm.1])
      have e1 : M = fun z => (π * chi p.q / 2 - p.ρ * lam p.q / 2) -
          ((refRay I).w I.time + p.ρ * refForce I / 2) / Real.sqrt p.q -
          2 / Real.sqrt p.q * (1 - z * cis (-(refRay I).w I.time)).arg -
          p.ρ / Real.sqrt p.q * (1 - z * cis (-refForce I)).arg := by
        funext z
        rw [hMdef]
        exact collar_ref_eq p I _ z
      rw [e1]
      exact (continuousAt_const.sub (continuousAt_const.mul hA)).sub (continuousAt_const.mul hB)
    have hR := AnnularCut.regularMean_bank p hI t hy'
    have hR' : Tendsto (I.regularMean p) (𝓝[strip I.modulus] ((t : ℂ) * Complex.I))
        (𝓝 (AnnularCut.leftHeight p I t + AnnularCut.γ p * t)) := hR
    have him : Tendsto (fun w : ℂ => w.im) (𝓝[strip I.modulus] ((t : ℂ) * Complex.I)) (𝓝 t) := by
      have h := (Complex.continuous_im.tendsto ((t : ℂ) * Complex.I)).mono_left
        (nhdsWithin_le_nhds (s := strip I.modulus))
      simpa using h
    have hA := haα t
    have hB : Tendsto (refTurn I) (𝓝[strip I.modulus] ((t : ℂ) * Complex.I)) (𝓝 (π + α t)) :=
      ((hbπ t).add hA).congr fun w => sub_add_cancel _ _
    have hS := hMat.tendsto.comp (hFt t)
    have hsum := (((hR'.sub (him.const_mul (AnnularCut.γ p))).sub
      (hA.const_mul ((refWord p I).strength p.q))).add (hB.const_mul (chi p.q))).sub hS
    have hlh : AnnularCut.leftHeight p I t = -π * chi p.q / 2 +
        (if t < I.force then -lam p.q else lam p.q - p.r) := by
      have h0 : ⌊(t - I.driver) / fullTurn⌋ = 0 := by
        rw [Int.floor_eq_zero_iff]
        show (t - I.driver) / (2 * π) ∈ Ico (0 : ℝ) 1
        exact ⟨div_nonneg (by linarith) Real.two_pi_pos.le,
          (div_lt_one Real.two_pi_pos).2 (by linarith)⟩
      unfold AnnularCut.leftHeight
      simp only [h0, Int.cast_zero, mul_zero, sub_zero, zero_mul]
    have hiff : refForce I < α t ↔ t < I.force := by
      rw [hFα]; exact hαa.lt_iff_gt
    have hzero : AnnularCut.leftHeight p I t + AnnularCut.γ p * t - AnnularCut.γ p * t -
        (refWord p I).strength p.q * α t + chi p.q * (π + α t) - M (cis (α t)) = 0 := by
      rw [hval, hlh, hs']
      simp only [hiff]
      ring
    rw [hzero] at hsum
    have ht0 : Tendsto u (𝓝[strip I.modulus] ((t : ℂ) * Complex.I)) (𝓝 0) := hsum
    have hshift : Tendsto (fun w => w + ((-n : ℤ) * (2 * π) : ℝ) * Complex.I)
        (𝓝[strip I.modulus] ((y : ℂ) * Complex.I)) (𝓝[strip I.modulus] ((t : ℂ) * Complex.I)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h : Tendsto (fun w : ℂ => w + (((-n : ℤ) * (2 * π) : ℝ) : ℂ) * Complex.I)
            (𝓝[strip I.modulus] ((y : ℂ) * Complex.I))
            (𝓝 ((y : ℂ) * Complex.I + (((-n : ℤ) * (2 * π) : ℝ) : ℂ) * Complex.I)) :=
          ((continuous_id.add (continuous_const
            (y := (((-n : ℤ) * (2 * π) : ℝ) : ℂ) * Complex.I))).tendsto
            ((y : ℂ) * Complex.I)).mono_left nhdsWithin_le_nhds
        have e : (y : ℂ) * Complex.I + ((-n : ℤ) * (2 * π) : ℝ) * Complex.I =
            (t : ℂ) * Complex.I := by
          rw [htd]; push_cast; ring
        rw [e] at h
        exact h
      · filter_upwards [self_mem_nhdsWithin] with w hw using hmemj _ w hw
    refine (ht0.comp hshift).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact hup _ w hw
  have hall : ∀ y : ℝ, Tendsto u (𝓝[strip I.modulus] ((y : ℂ) * Complex.I)) (𝓝 0) := by
    intro y0
    obtain ⟨C, hC⟩ := AnnularCut.regularMean_bounded p hI
    obtain ⟨d1, hd1, h1⟩ := Metric.tendsto_nhdsWithin_nhds.1 (haα y0) 1 one_pos
    obtain ⟨d2, hd2, h2⟩ := Metric.tendsto_nhdsWithin_nhds.1 (hbπ y0) 1 one_pos
    have hMb : ∀ z, |M z| ≤ |π * chi p.q / 2 - p.ρ * lam p.q / 2| +
        |((refRay I).w I.time + p.ρ * refForce I / 2) / Real.sqrt p.q| +
        |2 / Real.sqrt p.q| * π + |p.ρ / Real.sqrt p.q| * π := by
      intro z
      rw [hMdef, collar_ref_eq]
      refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
        (add_le_add (abs_sub _ _) ?_)) ?_)
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (Complex.abs_arg_le_pi _) (abs_nonneg _)
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (Complex.abs_arg_le_pi _) (abs_nonneg _)
    set r := min (min d1 d2) (min 1 I.modulus) with hr
    have hr0' : 0 < r := lt_min (lt_min hd1 hd2) (lt_min one_pos hm)
    have hrm : r ≤ I.modulus := (min_le_right _ _).trans (min_le_right _ _)
    obtain ⟨B, hB⟩ : ∃ B, ∀ w ∈ strip I.modulus, ‖w - (y0 : ℂ) * Complex.I‖ < r → |u w| ≤ B := by
      refine ⟨C + |AnnularCut.γ p| * (|y0| + 1) +
        |(refWord p I).strength p.q| * (|α y0| + 1) + |chi p.q| * (|α y0| + 1 + (π + 1)) +
        (|π * chi p.q / 2 - p.ρ * lam p.q / 2| +
        |((refRay I).w I.time + p.ρ * refForce I / 2) / Real.sqrt p.q| +
        |2 / Real.sqrt p.q| * π + |p.ρ / Real.sqrt p.q| * π), fun w hw hwr => ?_⟩
      have hd : dist w ((y0 : ℂ) * Complex.I) < r := by rwa [dist_eq_norm]
      have e1 := h1 hw (hd.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
      have e2 := h2 hw (hd.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
      rw [Real.dist_eq] at e1 e2
      have hA : |refArg I w| ≤ |α y0| + 1 := by
        have h := abs_sub_abs_le_abs_sub (refArg I w) (α y0)
        linarith
      have hT : |refTurn I w| ≤ |α y0| + 1 + (π + 1) := by
        have h := abs_sub_abs_le_abs_sub (refTurn I w - refArg I w) π
        rw [abs_of_pos Real.pi_pos] at h
        have h' := abs_add_le (refTurn I w - refArg I w) (refArg I w)
        rw [sub_add_cancel] at h'
        linarith
      have hI' : |w.im| ≤ |y0| + 1 := by
        have h := (Complex.abs_im_le_norm (w - (y0 : ℂ) * Complex.I)).trans hwr.le
        have h' : (w - (y0 : ℂ) * Complex.I).im = w.im - y0 := by simp
        rw [h'] at h
        have h'' := abs_sub_abs_le_abs_sub w.im y0
        have : r ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
        linarith
      have hR : |I.regularMean p w| ≤ C := hC w hw
      simp only [hudef, hu0]
      refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
        ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add hR ?_)) ?_)) ?_))
        (hMb _))
      · rw [abs_mul]; exact mul_le_mul_of_nonneg_left hI' (abs_nonneg _)
      · rw [abs_mul]; exact mul_le_mul_of_nonneg_left hA (abs_nonneg _)
      · rw [abs_mul]; exact mul_le_mul_of_nonneg_left hT (abs_nonneg _)
    refine collar_zero hm huh hr0' hrm hB hEc fun y hy => ?_
    refine (hbank y hy).comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have h : Tendsto (fun x : ℝ => (x : ℂ) + y * Complex.I) (𝓝 0)
          (𝓝 (((0 : ℝ) : ℂ) + y * Complex.I)) :=
        (Complex.continuous_ofReal.add continuous_const).tendsto 0
      rw [show ((0 : ℝ) : ℂ) + (y : ℂ) * Complex.I = y * Complex.I by simp] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT hm] with x hx
      show ((x : ℂ) + y * Complex.I).re ∈ Ioo 0 I.modulus
      simpa using hx
  have huni := collar_uniform hm hup hall
  -- the mean in the disk
  set τ := Function.invFunOn (stubMap I) (strip I.modulus) with hτ
  set m : ℂ → ℝ := fun ζ => u0 (τ ζ) with hmdef
  have hmS : ∀ w ∈ strip I.modulus, m (stubMap I w) = u0 w := by
    intro w hw
    have hex : ∃ a ∈ strip I.modulus, stubMap I a = stubMap I w := ⟨w, hw, rfl⟩
    have h1 : τ (stubMap I w) ∈ strip I.modulus := Function.invFunOn_mem hex
    have h2 : stubMap I (τ (stubMap I w)) = stubMap I w := Function.invFunOn_eq hex
    obtain ⟨j, hj⟩ := hr3 w hw _ h1 h2.symm
    show u0 (τ (stubMap I w)) = u0 w
    rw [hj, hu0p j w hw]
  have hmM : ∀ w ∈ strip I.modulus, m (stubMap I w) - M (stubMap I w) = u w := fun w hw => by
    rw [hmS w hw]
  have hd : InnerProductSpace.HarmonicOnNhd (fun z => m z - M z) (diskPoint I '' points I.window) := by
    rw [himg]
    rintro ζ ⟨w0, hw0, rfl⟩
    obtain ⟨σ, hσa, hσ0, hσ⟩ := hinv (stubMap I) hr1 hr3 w0 hw0
    have h := harmonicAt_comp_of_analyticAt hsopen huh hσa (by rw [hσ0]; exact hw0)
    refine (InnerProductSpace.harmonicAt_congr_nhds ?_).1 h
    filter_upwards [hσ] with z hz
    show u (σ z) = m z - M z
    rw [← hmM _ hz.1, hz.2]
  have hd0 : ∀ ζ : ℂ, ‖ζ‖ = 1 → Tendsto (fun z => m z - M z) (𝓝[Metric.ball 0 1] ζ) (𝓝 0) := by
    intro ζ hζ
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := huni ε hε
    obtain ⟨r, hr1', hr'⟩ := hr5 δ hδ
    have hn : ∀ᶠ z in 𝓝[Metric.ball 0 1] ζ, max r r0 < ‖z‖ :=
      (continuous_norm.tendsto ζ).mono_left nhdsWithin_le_nhds
        |>.eventually (lt_mem_nhds (show max r r0 < ‖ζ‖ by rw [hζ]; exact max_lt hr1' hr0))
    filter_upwards [hn, self_mem_nhdsWithin] with z hz hz1
    obtain ⟨w, hw, rfl⟩ := hann z ((le_max_right _ _).trans_lt hz) (mem_ball_zero_iff.1 hz1)
    rw [hmM w hw, Real.dist_eq, sub_zero]
    refine h w hw (not_le.1 fun hle => ?_)
    have h1 := hr' w hw hle
    have h2 := (le_max_left r r0).trans_lt hz
    linarith
  have hmc : ContinuousOn m (diskPoint I '' points I.window) := by
    have h1 : ContinuousOn (fun z => m z - M z) (diskPoint I '' points I.window) := fun z hz =>
      (hd z hz).1.continuousAt.continuousWithinAt
    have h2 : ContinuousOn M (diskPoint I '' points I.window) := hMc.mono hfD.image_subset
    exact (h1.add h2).congr fun z _ => (sub_add_cancel _ _).symm
  -- the shift
  set F : ℂ → ℝ := fun w => (refWord p I).strength p.q * refArg I w - chi p.q * refTurn I w +
    AnnularCut.γ p * (I.diskLift w).im + chi p.q * I.diskTurn w with hFdef
  have hFp : ∀ (j : ℤ) (w : ℂ), w ∈ strip I.modulus →
      F (w + (j * (2 * π) : ℝ) * Complex.I) = F w := by
    refine collar_periodic fun w hw => ?_
    simp only [hFdef, hap w hw, hbp w hw, hζp w hw, hτp w hw, Complex.add_im,
      Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
      Complex.I_re, mul_zero, add_zero, hs']
    ring
  have hgF : ∀ w ∈ strip I.modulus, diskShift p I (L w) = F w := by
    intro w hw
    obtain ⟨j, hj⟩ := hsp w hw
    show F (stripPoint I (L w)) = F w
    rw [hj, hFp j w hw]
  have hgc : ContinuousOn (diskShift p I) (points I.window) := by
    have hFc : ContinuousOn F (strip I.modulus) :=
      (((continuousOn_const.mul hac).sub (continuousOn_const.mul hbl.1)).add
        (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn hζd.continuousOn))).add
        (continuousOn_const.mul hτl.1)
    intro z hz
    rw [hpts] at hz
    obtain ⟨w0, hw0, rfl⟩ := hz
    obtain ⟨σ, hσa, hσ0, hσ⟩ := hinv L hLd hLinj w0 hw0
    have h : ContinuousAt (fun z => F (σ z)) (L w0) := by
      refine ContinuousAt.comp (g := F) ?_ hσa.continuousAt
      rw [hσ0]
      exact hFc.continuousAt (hsopen.mem_nhds hw0)
    refine (h.congr ?_).continuousWithinAt
    filter_upwards [hσ] with z hz
    rw [← hgF _ hz.1, hz.2]
  have hmg : ∀ z ∈ points I.window, m (diskPoint I z) + diskShift p I z = I.physicalMean p z := by
    intro z hz
    rw [hpts] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    obtain ⟨j, hj⟩ := hsp w hw
    have hw1 := hmemj j w hw
    have e : I.physicalMean p (L w) = I.regularMean p (stripPoint I (L w)) +
        AnnularCut.γ p * ((I.diskLift (stripPoint I (L w))).im - (stripPoint I (L w)).im) +
        chi p.q * I.diskTurn (stripPoint I (L w)) := rfl
    rw [hdp w hw, hmS w hw, hgF w hw, e, hj, ← hu0p j w hw, ← hFp j w hw]
    simp only [hu0, hFdef]
    ring
  obtain ⟨hprob, hac'⟩ := IGBlueprint.Lib.N79_2.collar_ac (A := I.window) (V := collar I x')
    (f := diskPoint I) (g := diskShift p I) (m := m) (M := M) (mphys := I.physicalMean p)
    hVA hne hfd hfi hfD hclO hr0 hann' hMl (hMc.mono hfD.image_subset) hmc hgc hmg hd hd0
  exact ⟨hprob, hVA, hac'⟩

/-! ### w2: the Gaussian law of a marked cut is a probability -/

theorem cut_window_admissible {I : AnnularCut} (hI : I.marked) : LQGMetric.ZBAdmissible I.window := by
  obtain ⟨e, hg, hs⟩ := hI.2.2.2.2.2.2.2.1
  obtain ⟨-, -, -, -, hreg, -, -, hpole, hc, -, -⟩ := cut_data hI hg hs.1
  have hc' : Extended I.outer.diskChart (pt '' Metric.ball (0 : ℂ) 1) I.outer.region := hc
  obtain ⟨-, hpt, hφd, hφi⟩ := IGBlueprint.Lib.N79_2.plane_chart Metric.isOpen_ball hc' hpole
  set φ : ℂ → ℂ := localCoord I.outer.diskChart with hφ
  have ho := QuantumZipper.CA.isOpen_image_of_injOn' Metric.isOpen_ball hφd hφi
  have hsub : points I.window ⊆ φ '' Metric.ball (0 : ℂ) 1 := by
    intro z hz
    have h : pt z ∈ I.region := interior_subset (s := pt ⁻¹' I.region) hz
    rw [hreg] at h
    obtain ⟨x, ⟨b, hb, rfl⟩, hbz⟩ := hc'.1.2.2.1.surjOn h.1
    exact ⟨b, hb, OnePoint.coe_injective ((hpt b hb).trans hbz)⟩
  set g : ℂ → ℂ := Function.invFunOn φ (Metric.ball 0 1) with hgdef
  have hgd : DifferentiableOn ℂ g (points I.window) := by
    intro z hz
    obtain ⟨b, hb, rfl⟩ := hsub hz
    exact (QuantumZipper.CA.Koebe.hasDerivAt_invFunOn_of_injOn Metric.isOpen_ball hφd hφi
      hb).differentiableAt.differentiableWithinAt
  have hgi : InjOn g (points I.window) := by
    intro a ha b hb h
    obtain ⟨a', ha', rfl⟩ := hsub ha
    obtain ⟨b', hb', rfl⟩ := hsub hb
    have e1 : g (φ a') = a' := hφi.leftInvOn_invFunOn ha'
    have e2 : g (φ b') = b' := hφi.leftInvOn_invFunOn hb'
    rw [e1, e2] at h
    rw [h]
  have hgD : MapsTo g (points I.window) (Metric.ball 0 1) := fun z hz =>
    Function.invFunOn_mem (hsub hz)
  exact SupercriticalConformalCovariance.ZBConformal.zbAdmissible_of_conf
    (IGBlueprint.Lib.N4_1.bij_imgWin hgd hgi)
    (IGBlueprint.Lib.N79_2.zbAdmissible_of_subset_disk hgD.image_subset)

/-- `GaussianProb`: the Gaussian law of a marked cut is a probability. -/
theorem gaussian_prob (p : PairParameters) :
    ∀ I : AnnularCut, I.marked → IsProbabilityMeasure (I.gaussian p) := by
  intro I hI
  have h : ContinuousOn (I.physicalMean p) (points I.window) := fun z hz =>
    (physicalMean_harmonic p hI z hz).1.continuousAt.continuousWithinAt
  exact IGBlueprint.Lib.N25_2.isProbabilityMeasure_gffLaw (cut_window_admissible hI)
    (h.locallyIntegrableOn I.window.isOpen.measurableSet)

/-! ### The first path in the reference, cut into pieces

E1, E3: the radial coupling of 21.1 gives, on the field of the collar, a curve which is a stopped line of every field
with that restriction, and which is driven (w2's `N79_1DriverGlue`: the driver of the stub up to `I.time`, then the
radial driver). -/

/-- the driver of the stub's ray up to `I.time`, then the radial driver of the reference -/
def glued (I : AnnularCut) (r : Radial) : ℝ → ℝ := fun t =>
  if t ≤ I.time then (refRay I).U t
  else (refRay I).U I.time - (r.W (t - I.time).toNNReal - r.W 0)

/-- the level read by the collar of the reference -/
abbrev mid (I : AnnularCut) (x : ℝ) : ℝ := (x + I.modulus) / 2

/-- `A` is the radial tip read back in the strip, with the branches of the two arguments matching -/
def RefPath (I : AnnularCut) (x : ℝ) (r : Radial) (A : Curve) : Prop :=
  ∃ τ : ℝ≥0, 0 < τ ∧ ∃ Pt : ℝ≥0 → ℂ, ContinuousOn Pt (Icc 0 τ) ∧ InjOn Pt (Icc 0 τ) ∧
    (∀ u ≤ τ, (Pt u).re ∈ Icc 0 x ∧ (0 < (Pt u).re → Pt u ∈ I.openStrip ∧ stubMap I (Pt u) = radialTip r.W u ∧
      refArg I (Pt u) = (IGBlueprint.Lib.N23_1.radialCoverTip r.W u).re)) ∧
    (∀ u ≤ τ, ‖radialTip r.W u‖ < 1 → 0 < (Pt u).re) ∧
    Continuous (IGBlueprint.Lib.N23_1.radialCoverTip r.W) ∧ A = Curve.ofFun fun s => pt (Pt (s.toNNReal * τ))

/-- what the curve `A` has to do with the radial path `r`: geometry only, no field -/
def RefLine (I : AnnularCut) (x : ℝ) (r : Radial) (A : Curve) : Prop :=
  A.Simple ∧ A.start = I.start false ∧ A.finish ∈ I.strip ∧ A.trace ⊆ I.strip ∪ I.base ∧
    A.finish ∈ level x ∧ A.firstTime (level x) = 1 ∧
    (∃ e : PlaneRay, e.U = glued I r ∧ e.generated ∧ I.stub = e.prefixTo I.time ∧
      ∃ t > I.time, I.stub.join (A.map (I.logPoint ∘ value)) = e.prefixTo t) ∧ RefPath I x r A

def refC (p : PairParameters) : ℝ := π * chi p.q / 2 - p.ρ * lam p.q / 2


theorem ref_ordered (p : PairParameters) (I : AnnularCut) (hp : p.good) (hI : I.marked)
    (hs : I.separated) (ht : TipRead I) : (refWord p I).ordered := by
  obtain ⟨α, -, ha, hper, hd, -, hlim⟩ := ref_edge I hI ht
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hne : (𝓝[I.openStrip] ((I.force : ℂ) * Complex.I)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot]
    change _ ∈ closure (Complex.re ⁻¹' Ioo 0 I.modulus)
    rw [Complex.closure_preimage_re, closure_Ioo hm.ne]
    simpa using hm.le
  have hf : refForce I = α I.force := (hlim I.force).limUnder_eq
  have hsep : I.force - I.driver ∈ Ioo (0 : ℝ) (2 * π) := hs
  have h1 : α I.force < α I.driver := ha (by linarith [hsep.1])
  have h2 : α (I.driver + 2 * π) < α I.force := ha (by linarith [hsep.2])
  rw [hper] at h2
  have hgap : ∀ i : (refWord p I).Idx, (refWord p I).gap i = refForce I + 2 * π - (refRay I).w I.time := by
    intro i
    have hi : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) i 0
    subst hi
    change refForce I + 2 * π * (((1 : ℤ)) : ℝ) - (refRay I).w I.time = _
    push_cast; ring
  refine ⟨fun i k _ => le_of_eq (by rw [hgap i, hgap k]), fun i => ?_⟩
  rw [hgap i, hf, ← hd]
  exact ⟨by linarith, by linarith⟩

/-- the exterior chart read on the collar (the same facts as in E4) -/
theorem ref_chart (p : PairParameters) (I : AnnularCut) (hp : p.good) (hI : I.marked)
    (hs : I.separated) (ht : TipRead I) (x' : ℝ) (hx : x' ∈ Ioo 0 I.modulus) :
    DifferentiableOn ℂ (diskPoint I) (points (collar I x')) ∧ InjOn (diskPoint I) (points (collar I x')) ∧
      MapsTo (diskPoint I) (points (collar I x')) (points dWin) ∧
      ContinuousOn (diskShift p I) (points (collar I x')) := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have he : (refRay I).generated ∧ I.stub = (refRay I).prefixTo I.time ∧ ReadsTip I (refRay I) :=
    Classical.epsilon_spec ht
  obtain ⟨hf, hF, -, -, hreg, -, -, hpole, -, -, -⟩ := cut_data hI he.1 he.2.1
  have hV : pole ∉ I.outer.region ∩ (refRay I).domain I.time := fun h => hpole h.1
  obtain ⟨hLd, hLpt, hLV, hLinj, hLim⟩ := logMap_props hF hV
  set T : Set ℂ := pt ⁻¹' (I.outer.region ∩ (refRay I).domain I.time) with hT
  -- the collar lies in the image of the strip
  have hsubT : points (collar I x') ⊆ T := fun z hz => by
    obtain ⟨w, hw, hwz⟩ : pt z ∈ I.logPoint '' {z : ℂ | z.re ∈ Ioo 0 x'} := interior_subset (s := pt ⁻¹' (I.logPoint '' {z : ℂ | z.re ∈ Ioo 0 x'})) hz
    have hws : w ∈ strip I.modulus := ⟨hw.1, hw.2.trans hx.2⟩
    rw [hT, mem_preimage, ← hwz]
    show I.map (pt (Complex.exp (w - (I.modulus : ℂ)))) ∈ _
    rw [← hLpt w hws]
    exact hLV w hws
  -- a point of the strip over a point of `T`
  have hsp : ∀ z ∈ T, stripPoint I z ∈ strip I.modulus ∧
      logMap I.modulus I.map (stripPoint I z) = z := by
    intro z hz
    obtain ⟨w0, hw0, hw0z⟩ : z ∈ logMap I.modulus I.map '' strip I.modulus := by
      rw [hLim]; exact hz
    set n := ⌊w0.im / (2 * π)⌋ with hn
    set w := w0 - n * (2 * π * Complex.I) with hw
    have hwre : w.re = w0.re := by simp [hw]
    have hwim : w.im = w0.im - n * (2 * π) := by simp [hw]
    have hex : ∃ w : ℂ, w.re ∈ Ioo 0 I.modulus ∧ w.im ∈ Ico 0 fullTurn ∧ I.logPoint w = pt z := by
      refine ⟨w, hwre ▸ hw0, ?_, ?_⟩
      · rw [hwim]
        show _ ∈ Ico 0 (2 * π)
        have h2 := Real.two_pi_pos
        have h3 := Int.floor_le (w0.im / (2 * π))
        have h4 := Int.lt_floor_add_one (w0.im / (2 * π))
        rw [← hn, le_div_iff₀ h2] at h3
        rw [← hn, div_lt_iff₀ h2] at h4
        exact ⟨by linarith, by linarith⟩
      · have hexp : Complex.exp (w - (I.modulus : ℂ)) = Complex.exp (w0 - (I.modulus : ℂ)) := by
          rw [show w - (I.modulus : ℂ) = w0 - (I.modulus : ℂ) - n * (2 * π * Complex.I) by
            rw [hw]; ring, Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one]
        show I.map (pt (Complex.exp (w - (I.modulus : ℂ)))) = pt z
        rw [hexp, ← hLpt w0 hw0, hw0z]
    have h : (stripPoint I z).re ∈ Ioo 0 I.modulus ∧ (stripPoint I z).im ∈ Ico 0 fullTurn ∧
        I.logPoint (stripPoint I z) = pt z := Classical.epsilon_spec hex
    refine ⟨h.1, ?_⟩
    show value (I.logPoint (stripPoint I z)) = z
    rw [h.2.2]
    rfl
  have hext : T ⊆ (refRay I).exterior I.time := fun z hz => hz.2
  have hdp : EqOn (diskPoint I) ((refRay I).jCoord I.time) T := fun z hz => by
    have h : I.logPoint (stripPoint I z) = pt z := by
      have h1 := hLpt _ (hsp z hz).1
      rw [(hsp z hz).2] at h1
      exact h1.symm
    show value ((refRay I).j I.time (I.logPoint (stripPoint I z))) = _
    rw [h]
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (((differentiableOn_jCoord hf).mono hext).congr hdp).mono hsubT
  · refine InjOn.mono hsubT fun a ha b hb h => ?_
    rw [hdp ha, hdp hb] at h
    rw [← chart_jCoord hf (hext ha), ← chart_jCoord hf (hext hb), h]
  · intro z hz
    have h := (jCoord_mem hf (hext (hsubT hz))).1
    rw [← hdp (hsubT hz)] at h
    show diskPoint I z ∈ interior (Metric.ball (0 : ℂ) 1)
    rw [Metric.isOpen_ball.interior_eq]
    exact h
  · -- the shift is a periodic function of the strip read at `stripPoint`
    obtain ⟨α, -, -, -, -, -, -, ⟨hac, -, -, hap, -⟩, hbl, -, hbp, -⟩ := ref_data hI ht
    obtain ⟨⟨hζd, -, -⟩, hζp, -, hτl, -, -, hτp⟩ := cut_lift hI
    have hs' : (refWord p I).strength p.q = chi p.q + AnnularCut.γ p := by
      have htot : (refWord p I).total = p.ρ := by
        change ∑ _i : Fin 1, p.ρ = p.ρ
        exact Fin.sum_univ_one _
      have hq : 0 < Real.sqrt p.q := Real.sqrt_pos.2 hp.1.1
      unfold CircleWord.strength AnnularCut.γ fullTurn
      rw [htot]
      congr 1
      unfold PairParameters.ρ PairParameters.left PairParameters.right lam InteractingSLE.sleLambda
      field_simp
      ring
    set f : ℂ → ℝ := fun w => (refWord p I).strength p.q * refArg I w - chi p.q * refTurn I w +
      AnnularCut.γ p * (I.diskLift w).im + chi p.q * I.diskTurn w with hfdef
    have hfc : ContinuousOn f (strip I.modulus) :=
      (((continuousOn_const.mul hac).sub (continuousOn_const.mul hbl.1)).add
        (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn hζd.continuousOn))).add
        (continuousOn_const.mul hτl.1)
    have hfp : ∀ w ∈ strip I.modulus, f (w + (2 * π : ℝ) * Complex.I) = f w := fun w hw => by
      simp only [hfdef, hap w hw, hbp w hw, hζp w hw, hτp w hw, Complex.add_im,
        Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
        Complex.I_re, mul_zero, add_zero, hs']
      ring
    have hE : Cover I.modulus (logMap I.modulus I.map) (stripPoint I) := by
      refine ⟨hLd, fun w _ => logMap_periodic _ _ w, hLinj, fun z hz => ?_, fun z hz => ?_⟩
      · exact (hsp z (hLim ▸ hz)).1
      · exact (hsp z (hLim ▸ hz)).2
    have h := hE.continuousOn_comp hfc hfp
    rw [hLim] at h
    exact (h.mono hsubT : ContinuousOn (fun z => f (stripPoint I z)) (points (collar I x')))

/-- the ray of the glued driver -/
def gluedRay (I : AnnularCut) (r : Radial) : PlaneRay :=
  ⟨glued I r, fun _ => 0, IGBlueprint.Lib.N20_0.exteriorTipM (glued I r)⟩

/-- the reference radial path continues the stub's ray: w2's glue -/
theorem ref_glue (p : PairParameters) (I : AnnularCut) (hp : p.good) (hI : I.marked)
    (hs : I.separated) (ht : TipRead I) :
    ∀ᵐ r ∂radial p.q 0 (refWord p I), (gluedRay I r).generated ∧ I.stub = (gluedRay I r).prefixTo I.time := by
  have hr0 : 0 < p.r := hp.2.1.trans hp.2.2
  have hl : 0 < lam p.q := by unfold lam; exact div_pos Real.pi_pos (Real.sqrt_pos.2 hp.1.1)
  have hρ : -2 < p.ρ := by
    have := div_pos hr0 hl
    have e : p.ρ = p.r / lam p.q - 2 := by
      unfold PairParameters.ρ PairParameters.left PairParameters.right; ring
    rw [e]; linarith
  have hx : refForce I + 2 * π - (refRay I).w I.time ∈ Icc 0 (2 * π) := by
    have h := (ref_ordered p I hp hI hs ht).2 (0 : Fin 1)
    have e : (refWord p I).gap (0 : Fin 1) = refForce I + 2 * π - (refRay I).w I.time := by
      change refForce I + 2 * π * (((1 : ℤ)) : ℝ) - (refRay I).w I.time = _
      push_cast; ring
    rwa [e] at h
  obtain ⟨hg, hst, -⟩ : (refRay I).generated ∧ I.stub = (refRay I).prefixTo I.time ∧ ReadsTip I (refRay I) :=
    Classical.epsilon_spec ht
  have hUa := (IGBlueprint.Lib.N20_0.continuous_of_generated hg).1
  have h := IGBlueprint.Lib.N79_1RefTail.ae_allGen_reciprocal (μ := 0) (w := (refRay I).w I.time)
    (v := refForce I) hp.1.1 hρ hx
  refine h.mono fun r hr => ?_
  have hU : Continuous (glued I r) := by
    unfold glued
    refine Continuous.if_le hUa (continuous_const.sub ((hr.cont.comp (continuous_real_toNNReal.comp
      (continuous_id.sub continuous_const))).sub continuous_const)) continuous_id continuous_const ?_
    rintro t rfl
    simp
  have heq : EqOn (refRay I).U (glued I r) (Iic I.time) := fun t h => (if_pos (show t ≤ I.time from h)).symm
  have hform : ∀ t, I.time ≤ t →
      glued I r t = glued I r I.time - (r.W (t - I.time).toNNReal - r.W 0) := by
    intro t htt
    have h0 : glued I r I.time = (refRay I).U I.time := if_pos le_rfl
    rcases htt.eq_or_lt with rfl | htt
    · simp
    · rw [h0]; exact if_neg (not_le.2 htt)
  obtain ⟨h1, -, h3⟩ := IGBlueprint.Lib.N79_1Glue.generated_glue hU hg heq
    (IGBlueprint.Lib.N79_1RefTail.glue_tail hr hform) (X := fun _ => 0)
    (fun _ => ⟨le_rfl, by positivity⟩)
  exact ⟨h1, hst.trans h3.symm⟩


/-- the chart of the cut, on the closed strip -/
theorem logPoint_cont (I : AnnularCut) (hI : I.marked) :
    ContinuousOn I.logPoint {w : ℂ | w.re ∈ Icc 0 I.modulus} := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hcl := hI.2.2.2.2.1.2
  have hin : MapsTo (fun w : ℂ => pt (Complex.exp (w - (I.modulus : ℂ)))) {w : ℂ | w.re ∈ Ioo 0 I.modulus}
      (pt '' AnnularCut.ring I.modulus) := by
    intro w hw
    refine ⟨_, ?_, rfl⟩
    have e : ‖Complex.exp (w - (I.modulus : ℂ))‖ = Real.exp (w.re - I.modulus) := by
      rw [Complex.norm_exp]; simp
    refine ⟨?_, ?_⟩
    · rw [e]; exact Real.exp_lt_exp.2 (by linarith [hw.1])
    · rw [e, Real.exp_lt_one_iff]; linarith [hw.2]
  have hc : Continuous fun w : ℂ => pt (Complex.exp (w - (I.modulus : ℂ))) :=
    OnePoint.continuous_coe.comp (by fun_prop)
  have hclos : closure {w : ℂ | w.re ∈ Ioo 0 I.modulus} = {w : ℂ | w.re ∈ Icc 0 I.modulus} := by
    change closure (Complex.re ⁻¹' Ioo 0 I.modulus) = Complex.re ⁻¹' Icc 0 I.modulus
    rw [Complex.closure_preimage_re, closure_Ioo hm.ne]
  have h2 := hin.closure hc
  rw [hclos] at h2
  exact hcl.comp hc.continuousOn h2

/-- the open strip is carried into the exterior domain of the stub -/
theorem logPoint_domain (I : AnnularCut) (hI : I.marked) {e : PlaneRay} (hg : e.generated)
    (hst : I.stub = e.prefixTo I.time) : ∀ w ∈ I.openStrip, I.logPoint w ∈ e.domain I.time := by
  intro w hw
  have hbij := hI.2.2.2.2.1.1.2.2.1
  have hmem : I.logPoint w ∈ I.region := by
    refine hbij.mapsTo ⟨_, ?_, rfl⟩
    have e1 : ‖Complex.exp (w - (I.modulus : ℂ))‖ = Real.exp (w.re - I.modulus) := by
      rw [Complex.norm_exp]; simp
    have hw' : w.re ∈ Ioo 0 I.modulus := hw
    refine ⟨?_, ?_⟩
    · rw [e1]; exact Real.exp_lt_exp.2 (by linarith [hw'.1])
    · rw [e1, Real.exp_lt_one_iff]; linarith [hw'.2]
  have h2 : I.logPoint w ∈ connectedComponentIn I.stub.traceᶜ pole := not_not.1 hmem.2
  rw [hst, IGBlueprint.Lib.N23_1.prefix_trace_eq hg] at h2
  exact h2

/-- the data of `RefPath`, with the line joined after the stub read up to each of its times: it is the glued ray -/
def RefRuns (I : AnnularCut) (x : ℝ) (r : Radial) (A : Curve) : Prop :=
  ∃ τ : ℝ≥0, 0 < τ ∧ ∃ Pt : ℝ≥0 → ℂ, ContinuousOn Pt (Icc 0 τ) ∧ InjOn Pt (Icc 0 τ) ∧
    (∀ u ≤ τ, (Pt u).re ∈ Icc 0 x ∧ (0 < (Pt u).re → Pt u ∈ I.openStrip ∧ stubMap I (Pt u) = radialTip r.W u ∧
      refArg I (Pt u) = (IGBlueprint.Lib.N23_1.radialCoverTip r.W u).re)) ∧
    (∀ u ≤ τ, ‖radialTip r.W u‖ < 1 → 0 < (Pt u).re) ∧
    Continuous (IGBlueprint.Lib.N23_1.radialCoverTip r.W) ∧ (A = Curve.ofFun fun s => pt (Pt (s.toNNReal * τ))) ∧
    ∀ u ∈ Ioc 0 τ, I.stub.join ((Curve.ofFun fun s => pt (Pt (s.toNNReal * u))).map (I.logPoint ∘ value)) =
      (gluedRay I r).prefixTo (I.time + u)

/-- the glued ray, read back in the strip and stopped at the level `x`, read at every time -/
theorem ref_curve_runs (p : PairParameters) (I : AnnularCut) (hp : p.good) (hI : I.marked)
    (hs : I.separated) (ht : TipRead I) (x : ℝ) (hx : x ∈ Ioo 0 I.modulus) :
    ∃ G : Radial → Curve, Measurable G ∧ ∀ᵐ r ∂radial p.q 0 (refWord p I),
      (G r).Simple ∧ (G r).start = I.start false ∧ (G r).finish ∈ I.strip ∧ (G r).trace ⊆ I.strip ∪ I.base ∧
      (G r).finish ∈ level x ∧ (G r).firstTime (level x) = 1 ∧
      (∃ t > I.time, I.stub.join ((G r).map (I.logPoint ∘ value)) = (gluedRay I r).prefixTo t) ∧
      RefRuns I x r (G r) := by
  have hr0 : 0 < p.r := hp.2.1.trans hp.2.2
  have hl : 0 < lam p.q := by unfold lam; exact div_pos Real.pi_pos (Real.sqrt_pos.2 hp.1.1)
  have hρ : -2 < p.ρ := by
    have := div_pos hr0 hl
    have e : p.ρ = p.r / lam p.q - 2 := by
      unfold PairParameters.ρ PairParameters.left PairParameters.right; ring
    rw [e]; linarith
  have hxw : refForce I + 2 * π - (refRay I).w I.time ∈ Icc 0 (2 * π) := by
    have h := (ref_ordered p I hp hI hs ht).2 (0 : Fin 1)
    have e : (refWord p I).gap (0 : Fin 1) = refForce I + 2 * π - (refRay I).w I.time := by
      change refForce I + 2 * π * (((1 : ℤ)) : ℝ) - (refRay I).w I.time = _
      push_cast; ring
    rwa [e] at h
  obtain ⟨hg, hst, -⟩ : (refRay I).generated ∧ I.stub = (refRay I).prefixTo I.time ∧ ReadsTip I (refRay I) :=
    Classical.epsilon_spec ht
  obtain ⟨α, hα, hanti, hαper, hαd, -, hlim⟩ := ref_edge I hI ht
  obtain ⟨hd, h1, hper, hinj, himg, hcpt, hmod, harg, hargOf⟩ := ref_read I hI ht
  have hUa := (IGBlueprint.Lib.N20_0.continuous_of_generated hg).1
  have hW0 : ∀ᵐ r ∂radial p.q 0 (refWord p I), r.W 0 = (refRay I).w I.time :=
    (IGBlueprint.Lib.N21_2Fin.ae_recip (q := p.q) (μ := 0) hρ hxw).mono fun r h => h.2.2.2.2.1
  have hb : ∀ᵐ r ∂radial p.q 0 (refWord p I), (gluedRay I r).generated ∧
      (∀ t ≤ I.time, (gluedRay I r).η t = (refRay I).η t) ∧ ((gluedRay I r).inward I.time).W = r.W := by
    have h := IGBlueprint.Lib.N79_1RefTail.ae_allGen_reciprocal (μ := 0) (w := (refRay I).w I.time)
      (v := refForce I) hp.1.1 hρ hxw
    refine (h.and hW0).mono fun r hr => ?_
    obtain ⟨hr, h0⟩ := hr
    have hU : Continuous (glued I r) := by
      unfold glued
      refine Continuous.if_le hUa (continuous_const.sub ((hr.cont.comp (continuous_real_toNNReal.comp
        (continuous_id.sub continuous_const))).sub continuous_const)) continuous_id continuous_const ?_
      rintro t rfl
      simp
    have heq : EqOn (refRay I).U (glued I r) (Iic I.time) := fun t h => (if_pos (show t ≤ I.time from h)).symm
    have hat : glued I r I.time = (refRay I).U I.time := if_pos le_rfl
    have hform : ∀ t, I.time ≤ t →
        glued I r t = glued I r I.time - (r.W (t - I.time).toNNReal - r.W 0) := by
      intro t htt
      rcases htt.eq_or_lt with rfl | htt
      · simp
      · rw [hat]; exact if_neg (not_le.2 htt)
    obtain ⟨g1, g2, -⟩ := IGBlueprint.Lib.N79_1Glue.generated_glue hU hg heq
      (IGBlueprint.Lib.N79_1RefTail.glue_tail hr hform) (X := fun _ => 0)
      (fun _ => ⟨le_rfl, by positivity⟩)
    refine ⟨g1, g2, funext fun u => ?_⟩
    have hwT : (gluedRay I r).w I.time = (refRay I).w I.time := by
      change -fracTurn (glued I r I.time) = -fracTurn ((refRay I).U I.time)
      rw [hat]
    have hu : (0 : ℝ) ≤ (u : ℝ) := u.2
    change (gluedRay I r).w I.time - (glued I r (I.time + u) - glued I r I.time) = r.W u
    rw [hwT, hform (I.time + u) (by linarith), add_sub_cancel_left, Real.toNNReal_coe, h0]
    ring
  have htip : ∀ᵐ r ∂radial p.q 0 (refWord p I), IGBlueprint.Lib.N23_1Fin.AllGen r.W ∧
      Continuous (IGBlueprint.Lib.N23_1.radialCoverTip r.W) ∧
      Function.Injective (IGBlueprint.Lib.N23_1.radialCoverTip r.W) ∧
      (∀ t : ℝ≥0, Complex.exp (Complex.I * IGBlueprint.Lib.N23_1.radialCoverTip r.W t) = radialTip r.W t) ∧
      Tendsto (radialTip r.W) atTop (𝓝 0) ∧ r.W 0 = α I.driver := by
    have h := IGBlueprint.Lib.N79_1RefTail.ae_tip_reciprocal (μ := 0) (w := (refRay I).w I.time)
      (v := refForce I) hp.1 hρ hxw
    refine (h.and hW0).mono fun r hr => ?_
    obtain ⟨⟨a1, a2, a3, a4, a5⟩, a6⟩ := hr
    exact ⟨a1, a2, a3, a4, a5, a6.trans hαd.symm⟩
  obtain ⟨G, hG, hae⟩ := IGBlueprint.Lib.N79_1RefCurve.ref_curve_path hg hx
    (rfl : I.openStrip = {w : ℂ | w.re ∈ Ioo 0 I.modulus}) hd h1 hper hinj himg hcpt hα hanti hαper harg hargOf
    hlim hmod (logPoint_cont I hI) (logPoint_domain I hI hg hst) (fun w _ => rfl) htip
  refine ⟨G, hG, (hae.and (htip.and hb)).mono fun r hr => ?_⟩
  obtain ⟨⟨r1, r2, r3, r4, r5, r6, hcont, τ, hτ, Pt, hPc, hPi, hPu, hGe, hrun⟩, ⟨-, hcov, -, hexp, -⟩, g1, g2, g3⟩ := hr
  obtain ⟨t, htt, he⟩ := hcont (gluedRay I r) g1 g2 g3
  rw [← hst] at he
  refine ⟨r1, r2, r3, r4, r5, r6, ⟨t, htt, he⟩, τ, hτ, Pt, hPc, hPi, fun u hu => ⟨(hPu u hu).1, (hPu u hu).2.1⟩, ?_, hcov,
    hGe, fun u hu => by rw [hst]; exact hrun (gluedRay I r) g1 g2 g3 u hu.1 hu.2⟩
  intro u hu h1
  refine lt_of_le_of_ne (hPu u hu).1.1 fun h0 => ?_
  have h2 := ((hPu u hu).2.2 h0.symm).1
  rw [← hexp u, Complex.norm_exp] at h1
  simp [Complex.mul_re, h2] at h1

/-- the glued ray, read back in the strip and stopped at the level `x` -/
theorem ref_curve (p : PairParameters) (I : AnnularCut) (hp : p.good) (hI : I.marked)
    (hs : I.separated) (ht : TipRead I) (x : ℝ) (hx : x ∈ Ioo 0 I.modulus) :
    ∃ G : Radial → Curve, Measurable G ∧ ∀ᵐ r ∂radial p.q 0 (refWord p I),
      (G r).Simple ∧ (G r).start = I.start false ∧ (G r).finish ∈ I.strip ∧ (G r).trace ⊆ I.strip ∪ I.base ∧
      (G r).finish ∈ level x ∧ (G r).firstTime (level x) = 1 ∧
      (∃ t > I.time, I.stub.join ((G r).map (I.logPoint ∘ value)) = (gluedRay I r).prefixTo t) ∧
      RefPath I x r (G r) := by
  obtain ⟨G, hG, h⟩ := ref_curve_runs p I hp hI hs ht x hx
  refine ⟨G, hG, h.mono fun r hr => ?_⟩
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, τ, hτ, Pt, hPc, hPi, hPu, hP2, hcov, hGe, -⟩ := hr
  exact ⟨r1, r2, r3, r4, r5, r6, r7, τ, hτ, Pt, hPc, hPi, hPu, hP2, hcov, hGe⟩

/-- `ref_line` with the reading of the line at every time (for 80.1) -/
theorem ref_line_runs (p : PairParameters) (I : AnnularCut) (hp : p.good) (hI : I.marked)
    (hs : I.separated) (ht : TipRead I) (x : ℝ) (hx : x ∈ Ioo 0 I.modulus) :
    ∃ G : Radial → Curve, Measurable G ∧
      ∀ᵐ r ∂radial p.q 0 (refWord p I), RefLine I x r (G r) ∧ RefRuns I x r (G r) := by
  obtain ⟨G, hG, h⟩ := ref_curve_runs p I hp hI hs ht x hx
  refine ⟨G, hG, ?_⟩
  filter_upwards [ref_glue p I hp hI hs ht, h] with r hg hc
  obtain ⟨h1, h2, h3, h4, h5, h6, hj, hR⟩ := hc
  obtain ⟨τ, hτ, Pt, hPc, hPi, hPu, hP2, hcov, hGe, hrun⟩ := hR
  exact ⟨⟨h1, h2, h3, h4, h5, h6, ⟨gluedRay I r, rfl, hg.1, hg.2, hj⟩,
    τ, hτ, Pt, hPc, hPi, hPu, hP2, hcov, hGe⟩, τ, hτ, Pt, hPc, hPi, hPu, hP2, hcov, hGe, hrun⟩

/-- the radial path, read back in the strip and stopped at the level `x` -/
theorem ref_line (p : PairParameters) (I : AnnularCut) (hp : p.good) (hI : I.marked)
    (hs : I.separated) (ht : TipRead I) (x : ℝ) (hx : x ∈ Ioo 0 I.modulus) :
    ∃ G : Radial → Curve, Measurable G ∧
      ∀ᵐ r ∂radial p.q 0 (refWord p I), RefLine I x r (G r) := by
  obtain ⟨G, hG, h⟩ := ref_curve p I hp hI hs ht x hx
  refine ⟨G, hG, ?_⟩
  filter_upwards [ref_glue p I hp hI hs ht, h] with r hg hc
  obtain ⟨h1, h2, h3, h4, h5, h6, hj, hP⟩ := hc
  exact ⟨h1, h2, h3, h4, h5, h6, ⟨gluedRay I r, rfl, hg.1, hg.2, hj⟩, hP⟩

/-! ### Sub-arcs of simple curves, through representatives -/

theorem affine_mem {α β s : ℝ} (hα : α ∈ unitInterval) (hβ : β ∈ unitInterval) (hs : s ∈ unitInterval) :
    α + (β - α) * s ∈ unitInterval := by
  obtain ⟨a0, a1⟩ := hα; obtain ⟨b0, b1⟩ := hβ; obtain ⟨s0, s1⟩ := hs
  constructor <;> nlinarith

/-- a part of the curve of an injective path is the curve of an affine piece of the path -/
theorem part_rep {F : ℝ → Sph} (hF : ContinuousOn F unitInterval) (hi : InjOn F unitInterval)
    (φ : unitInterval ≃o unitInterval) (hφ : ∀ t : unitInterval, (Curve.ofFun F).run t = F (φ t))
    {r s : unitInterval} (hrs : r < s) :
    (Curve.ofFun F).part r s = Curve.ofFun fun t => F ((φ r : ℝ) + ((φ s : ℝ) - (φ r : ℝ)) * t) :=
  IGBlueprint.Lib.N27_5.part_ofFun_param hF hφ hrs

/-- a part of the curve of a path, between the clock times of two times of the path, is the curve of that piece -/
theorem part_clock {F : ℝ → Sph} (hF : ContinuousOn F unitInterval) {φ : ℝ → ℝ} (hm : MonotoneOn φ unitInterval)
    (hc : ContinuousOn φ unitInterval) (hI : MapsTo φ unitInterval unitInterval)
    (hrun : ∀ s ∈ unitInterval, (Curve.ofFun F).run (φ s) = F s) {s1 s2 : ℝ} (h1 : s1 ∈ unitInterval)
    (h2 : s2 ∈ unitInterval) (h : s1 ≤ s2) :
    (Curve.ofFun F).part (φ s1) (φ s2) = Curve.ofFun fun u => F (s1 + (s2 - s1) * u) := by
  set p : ℝ := φ s1 with hp
  set q : ℝ := φ s2 with hq
  have haff : ∀ u ∈ unitInterval, s1 + (s2 - s1) * u ∈ unitInterval := fun u hu => affine_mem h1 h2 hu
  have hmid : ∀ u ∈ unitInterval, p ≤ φ (s1 + (s2 - s1) * u) ∧ φ (s1 + (s2 - s1) * u) ≤ q := by
    intro u hu
    have a : s1 ≤ s1 + (s2 - s1) * u := le_add_of_nonneg_right (mul_nonneg (sub_nonneg.2 h) hu.1)
    have b : s1 + (s2 - s1) * u ≤ s2 := by
      have := mul_le_of_le_one_right (sub_nonneg.2 h) hu.2
      linarith only [this]
    exact ⟨hm h1 (haff u hu) a, hm (haff u hu) h2 b⟩
  have hpq : p ≤ q := hm h1 h2 h
  unfold Curve.part
  rcases hpq.lt_or_eq with hlt | heq
  swap
  · refine IGBlueprint.Lib.N46_1.ofFun_congr fun u hu => ?_
    have e : φ (s1 + (s2 - s1) * u) = p :=
      le_antisymm (heq ▸ (hmid u hu).2) (hmid u hu).1
    rw [← heq, sub_self, zero_mul, add_zero, ← e]
    exact hrun _ (haff u hu)
  set χ : ℝ → ℝ := fun u => (φ (s1 + (s2 - s1) * u) - p) / (q - p) with hχ
  have hd : 0 < q - p := sub_pos.2 hlt
  have hχI : ∀ u ∈ unitInterval, χ u ∈ unitInterval := fun u hu => by
    refine ⟨div_nonneg (sub_nonneg.2 (hmid u hu).1) hd.le, (div_le_one hd).2 ?_⟩
    linarith only [(hmid u hu).2]
  have hχc : ContinuousOn χ unitInterval :=
    ((hc.comp (continuous_const.add (continuous_const.mul continuous_id)).continuousOn haff).sub
      continuousOn_const).div_const _
  have hχm : MonotoneOn χ unitInterval := fun u hu v hv huv => by
    have a : s1 + (s2 - s1) * u ≤ s1 + (s2 - s1) * v := by
      have := mul_le_mul_of_nonneg_left huv (sub_nonneg.2 h)
      linarith only [this]
    exact div_le_div_of_nonneg_right (sub_le_sub_right (hm (haff u hu) (haff v hv) a) p) hd.le
  have hG : ContinuousOn (fun v => (Curve.ofFun F).run (p + (q - p) * v)) unitInterval :=
    ((IGBlueprint.Lib.N1_2.continuousOn_run _).comp
      (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
      fun v hv => affine_mem (hI h1) (hI h2) hv)
  have e0 : χ 0 = 0 := by simp only [hχ, mul_zero, add_zero, ← hp, sub_self, zero_div]
  have e1 : χ 1 = 1 := by
    have : s1 + (s2 - s1) * 1 = s2 := by ring
    simp only [hχ, this, ← hq]
    exact div_self hd.ne'
  rw [← IGBlueprint.Lib.N5_2.ofFun_comp hG hχI hχc hχm e0 e1]
  refine IGBlueprint.Lib.N46_1.ofFun_congr fun u hu => ?_
  have e : p + (q - p) * χ u = φ (s1 + (s2 - s1) * u) := by
    simp only [hχ]
    rw [mul_div_cancel₀ _ hd.ne']; ring
  show (Curve.ofFun F).run (p + (q - p) * χ u) = F (s1 + (s2 - s1) * u)
  rw [e]
  exact hrun _ (haff u hu)

/-- the curve of an injective path is not the curve of a constant path -/
theorem not_const {H : ℝ → Sph} (hH : ContinuousOn H unitInterval) (hHi : InjOn H unitInterval) (c : Sph)
    (h : Curve.ofFun H = Curve.ofFun fun _ => c) : False := by
  obtain ⟨χ, -, -, -, -, -, hχs, hχ⟩ :=
    IGBlueprint.Lib.N11_1FinFin.clock_exists (F := fun _ : ℝ => c) continuousOn_const
  obtain ⟨ψ, hψ⟩ := IGBlueprint.Lib.N27_5.run_param hH hHi
  have hrun : ∀ t : unitInterval, H (ψ t) = c := by
    intro t
    rw [← hψ t, h]
    obtain ⟨s, hs, hst⟩ := hχs t t.2
    rw [← hst]
    exact hχ s hs
  have h01 : (ψ 0 : ℝ) = ψ 1 := hHi (ψ 0).2 (ψ 1).2 ((hrun 0).trans (hrun 1).symm)
  exact zero_ne_one (α := unitInterval) (ψ.injective (Subtype.ext h01))

/-- a simple arc of the curve of a path which need not be injective is a monotone image of a piece of the path -/
theorem sub_piece {F H : ℝ → Sph} (hF : ContinuousOn F unitInterval) (hH : ContinuousOn H unitInterval)
    (hHi : InjOn H unitInterval) (h : (Curve.ofFun H).subarc (Curve.ofFun F)) :
    ∃ s1 ∈ unitInterval, ∃ s2 ∈ unitInterval, s1 ≤ s2 ∧
      Curve.ofFun H = Curve.ofFun fun u => F (s1 + (s2 - s1) * u) := by
  obtain ⟨p, hp, q, hq, e⟩ := h
  have hq1 : q ∈ unitInterval := ⟨hp.1.trans hq.1, hq.2⟩
  obtain ⟨φ, hm, hc, hI, -, -, hs, hrun⟩ := IGBlueprint.Lib.N11_1FinFin.clock_exists hF
  obtain ⟨s1, hs1, e1⟩ := hs p hp
  obtain ⟨s2, hs2, e2⟩ := hs q hq1
  rcases hq.1.lt_or_eq with hpq | hpq
  · have h12 : s1 ≤ s2 := by
      by_contra hc'
      have := hm hs2 hs1 (not_le.1 hc').le
      rw [e1, e2] at this
      exact absurd this (not_le.2 hpq)
    refine ⟨s1, hs1, s2, hs2, h12, e.symm.trans ?_⟩
    rw [← e1, ← e2]
    exact part_clock hF hm hc hI hrun hs1 hs2 h12
  · refine (not_const hH hHi ((Curve.ofFun F).run p) (e.symm.trans ?_)).elim
    subst hpq
    unfold Curve.part
    refine IGBlueprint.Lib.N46_1.ofFun_congr fun u _ => ?_
    rw [sub_self, zero_mul, add_zero]

/-- a simple arc of the image of a piece of a path under an injective map comes from a simple arc of the path -/
theorem sub_lift {G : ℂ → ℂ} {K : Set ℂ} (hK : IsCompact K) (hG : ContinuousOn G K) (hGi : InjOn G K)
    {R F : ℝ → ℂ} (hR : ContinuousOn R unitInterval) (hRm : MapsTo R unitInterval K)
    (hF : ContinuousOn F unitInterval) (hFi : InjOn F unitInterval) (hFm : MapsTo F unitInterval K)
    {σ : ℝ} (hσ : σ ∈ Ioc (0 : ℝ) 1)
    (h : (Curve.ofFun fun u => pt (G (F u))).subarc (Curve.ofFun fun u => pt (G (R (σ * u))))) :
    (Curve.ofFun fun u => pt (F u)).subarc (Curve.ofFun fun u => pt (R u)) := by
  have hpt : Continuous pt := OnePoint.continuous_coe
  have hσI : σ ∈ unitInterval := ⟨hσ.1.le, hσ.2⟩
  have hσm : ∀ u ∈ unitInterval, σ * u ∈ unitInterval := fun u hu =>
    ⟨mul_nonneg hσ.1.le hu.1, mul_le_one₀ hσ.2 hu.1 hu.2⟩
  have c1 : ContinuousOn (fun u => pt (G (R (σ * u)))) unitInterval :=
    hpt.comp_continuousOn (hG.comp (hR.comp (continuous_const.mul continuous_id).continuousOn hσm)
      fun u hu => hRm (hσm u hu))
  have c2 : ContinuousOn (fun u => pt (G (F u))) unitInterval := hpt.comp_continuousOn (hG.comp hF hFm)
  have i2 : InjOn (fun u => pt (G (F u))) unitInterval := fun v hv w hw ee =>
    hFi hv hw (hGi (hFm hv) (hFm hw) (OnePoint.coe_injective ee))
  obtain ⟨s1, hs1, s2, hs2, h12, e⟩ := sub_piece c1 c2 i2 h
  set α : ℝ := σ * s1 with hα
  set β : ℝ := σ * s2 with hβ
  have hαI : α ∈ unitInterval := hσm _ hs1
  have hβI : β ∈ unitInterval := hσm _ hs2
  have haff : ∀ u ∈ unitInterval, α + (β - α) * u ∈ unitInterval := fun u hu => affine_mem hαI hβI hu
  have hA : ContinuousOn (fun u => R (α + (β - α) * u)) unitInterval :=
    hR.comp (continuous_const.add (continuous_const.mul continuous_id)).continuousOn haff
  have e' : (Curve.ofFun fun u => pt (G (F u))) = Curve.ofFun fun u => pt (G (R (α + (β - α) * u))) := by
    refine e.trans (IGBlueprint.Lib.N46_1.ofFun_congr fun u _ => ?_)
    show pt (G (R (σ * (s1 + (s2 - s1) * u)))) = pt (G (R (α + (β - α) * u)))
    rw [show σ * (s1 + (s2 - s1) * u) = α + (β - α) * u by rw [hα, hβ]; ring]
  -- undo the map
  set Ψ : ℂ → ℂ := Function.invFunOn G K with hΨ
  have hleft : ∀ z ∈ K, Ψ (G z) = z := fun z hz => hGi.leftInvOn_invFunOn hz
  have hGK : IsCompact (G '' K) := hK.image_of_continuousOn hG
  have hΨc : ContinuousOn Ψ (G '' K) := by
    haveI := isCompact_iff_compactSpace.1 hK
    have hGr : Continuous (K.restrict G) := hG.domRestrict
    have hcl : ∀ t : Set ℂ, IsClosed t → IsClosed (Ψ ⁻¹' t ∩ G '' K) := by
      intro t ht
      have e : Ψ ⁻¹' t ∩ G '' K = G '' (K ∩ t) := by
        apply Subset.antisymm
        · rintro y ⟨hy, z, hz, rfl⟩
          rw [mem_preimage, hleft z hz] at hy
          exact ⟨z, ⟨hz, hy⟩, rfl⟩
        · rintro y ⟨z, ⟨hz, hzt⟩, rfl⟩
          exact ⟨by rw [mem_preimage, hleft z hz]; exact hzt, z, hz, rfl⟩
      rw [e]
      exact ((hK.inter_right ht).image_of_continuousOn (hG.mono inter_subset_left)).isClosed
    exact continuousOn_iff_isClosed.2 fun t ht => ⟨_, hcl t ht, by
      rw [inter_assoc, inter_self]⟩
  have hK' : ∀ v ∈ unitInterval, ∀ w : ℝ → ℂ, MapsTo w unitInterval K → (G ∘ w) v ∈ G '' K :=
    fun v hv w hw => ⟨w v, hw hv, rfl⟩
  have hAm : MapsTo (fun u => R (α + (β - α) * u)) unitInterval K := fun u hu => hRm (haff u hu)
  have h1 := IGBlueprint.Lib.N79_1.map_ofFun_pt (ζ := G ∘ F) (f := Ψ) (K := G '' K) (hG.comp hF hFm)
    (fun v hv => hK' v hv F hFm) hΨc
  have h2 := IGBlueprint.Lib.N79_1.map_ofFun_pt (ζ := G ∘ fun u => R (α + (β - α) * u)) (f := Ψ) (K := G '' K)
    (hG.comp hA hAm) (fun v hv => hK' v hv _ hAm) hΨc
  have e'' : (Curve.ofFun fun u => pt (F u)) = Curve.ofFun fun u => pt (R (α + (β - α) * u)) := by
    refine (IGBlueprint.Lib.N46_1.ofFun_congr fun u hu => ?_).trans (h1.symm.trans
      ((congrArg (fun c : Curve => c.map (atInfinity Ψ)) e').trans (h2.trans
        (IGBlueprint.Lib.N46_1.ofFun_congr fun u hu => ?_))))
    · exact congrArg pt (hleft _ (hFm hu)).symm
    · exact congrArg pt (hleft _ (hAm hu))
  have hRs : ContinuousOn (fun u => pt (R u)) unitInterval := hpt.comp_continuousOn hR
  obtain ⟨ψ, hm, hc, hI, -, -, -, hrun⟩ := IGBlueprint.Lib.N11_1FinFin.clock_exists hRs
  have hαβ : α ≤ β := mul_le_mul_of_nonneg_left h12 hσ.1.le
  refine ⟨ψ α, hI hαI, ψ β, ⟨hm hαI hβI hαβ, (hI hβI).2⟩, ?_⟩
  exact (part_clock hRs hm hc hI hrun hαI hβI hαβ).trans e''.symm

/-! ### The interior clause (MERGE): a statement about the disk coupling alone, and its move to the strip -/

/-- the disk field with the argument of the insertion, in the branch at the angle `β` -/
def diskAngular (s β : ℝ) (O : Window) (φ : DiskField) : Fld O :=
  pullAdd O id (fun ζ => s * (β + Complex.arg (ζ * Complex.exp (-(β : ℂ) * Complex.I)))) φ

/-- the ray of the disk field from `z` up to its first exit from `V`: the function of `RayVersion`, angle `0` -/
def diskRay (p : PairParameters) (s β : ℝ) (V O U : Window) (z : ℂ) (φ : DiskField) : Curve :=
  (Classical.epsilon (AnnularCut.RayVersion p V O U z)
    (moveField (around O z) z 0 (diskAngular s β O φ))).map (translate z)

/-- near each of its points in `Ω` the radial path runs, for an arbitrarily short time, along a ray of the disk
field from a point of the family `Z` -/
def DiskFollowed (p : PairParameters) (s : ℝ) (Ω : Set ℂ) (Z : ℕ → ℂ) (r : Radial) (φ : DiskField) : Prop :=
  ∀ t : ℝ≥0, 0 < t → radialTip r.W t ∈ Ω → ∀ N ∈ 𝓝 (radialTip r.W t), ∀ e : ℝ, 0 < e →
    ∃ (n : ℕ) (c : ℂ) (δ η ε β : ℚ) (a b : ℝ), ratPoint c ∧ δ < η ∧ η < ε ∧ Metric.ball c ε ⊆ N ∩ Ω ∧
      Z n ∈ Metric.ball c δ ∧ 0 < a ∧ a < t ∧ (t : ℝ) < b ∧ t - e < a ∧ b < t + e ∧
      |(β : ℝ) - (IGBlueprint.Lib.N23_1.radialCoverTip r.W a.toNNReal).re| < e ∧
      (∀ ζ ∈ Metric.ball c ε, 0 < (ζ * Complex.exp (-((β : ℝ) : ℂ) * Complex.I)).re) ∧
      (Curve.ofFun fun u => pt (radialTip r.W (a + (b - a) * u).toNNReal)).subarc
        (diskRay p s β (win (Metric.ball c δ)) (win (Metric.ball c η)) (win (Metric.ball c ε)) (Z n) φ)

/-- the form of `DiskFollowed` for the line stopped at `σ`: the arcs end before `σ` -/
theorem followed_before {p : PairParameters} {s : ℝ} {Ω : Set ℂ} {Z : ℕ → ℂ} {r : Radial} {φ : DiskField}
    (h : DiskFollowed p s Ω Z r φ) (σ : ℝ≥0) (t : ℝ≥0) (ht : 0 < t) (hσ : t < σ) (hΩ : radialTip r.W t ∈ Ω)
    (N : Set ℂ) (hN : N ∈ 𝓝 (radialTip r.W t)) (e : ℝ) (he : 0 < e) :
    ∃ (n : ℕ) (c : ℂ) (δ η ε β : ℚ) (a b : ℝ), ratPoint c ∧ δ < η ∧ η < ε ∧ Metric.ball c ε ⊆ N ∩ Ω ∧
      Z n ∈ Metric.ball c δ ∧ 0 < a ∧ a < t ∧ (t : ℝ) < b ∧ b < σ ∧ t - e < a ∧ b < t + e ∧
      |(β : ℝ) - (IGBlueprint.Lib.N23_1.radialCoverTip r.W a.toNNReal).re| < e ∧
      (∀ ζ ∈ Metric.ball c ε, 0 < (ζ * Complex.exp (-((β : ℝ) : ℂ) * Complex.I)).re) ∧
      (Curve.ofFun fun u => pt (radialTip r.W (a + (b - a) * u).toNNReal)).subarc
        (diskRay p s β (win (Metric.ball c δ)) (win (Metric.ball c η)) (win (Metric.ball c ε)) (Z n) φ) := by
  have hts : (0 : ℝ) < σ - t := sub_pos.2 (by exact_mod_cast hσ)
  obtain ⟨n, c, δ, η, ε, β, a, b, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ :=
    h t ht hΩ N hN (min e (σ - t)) (lt_min he hts)
  have hm := min_le_left e ((σ : ℝ) - t)
  have hm' := min_le_right e ((σ : ℝ) - t)
  exact ⟨n, c, δ, η, ε, β, a, b, h1, h2, h3, h4, h5, h6, h7, h8, by linarith, by linarith, by linarith,
    h11.trans_le hm, h12, h13⟩

/- moved up from the section of the ray members, words unchanged: `followed_at_hit` uses it -/
open LQGMetric InteractingSLE.GFF in
theorem plane_graph (q : ℝ) (hq : flowing q) : PlaneGraph (.flow q 0 0) := by
  sorry

/-- the clause of `DiskFollowed` at the time `t` -/
def FollowedAt (p : PairParameters) (s : ℝ) (Ω : Set ℂ) (Z : ℕ → ℂ) (r : Radial) (φ : DiskField) (t : ℝ≥0) : Prop :=
  ∀ N ∈ 𝓝 (radialTip r.W t), ∀ e : ℝ, 0 < e →
    ∃ (n : ℕ) (c : ℂ) (δ η ε β : ℚ) (a b : ℝ), ratPoint c ∧ δ < η ∧ η < ε ∧ Metric.ball c ε ⊆ N ∩ Ω ∧
      Z n ∈ Metric.ball c δ ∧ 0 < a ∧ a < t ∧ (t : ℝ) < b ∧ t - e < a ∧ b < t + e ∧
      |(β : ℝ) - (IGBlueprint.Lib.N23_1.radialCoverTip r.W a.toNNReal).re| < e ∧
      (∀ ζ ∈ Metric.ball c ε, 0 < (ζ * Complex.exp (-((β : ℝ) : ℂ) * Complex.I)).re) ∧
      (Curve.ofFun fun u => pt (radialTip r.W (a + (b - a) * u).toNNReal)).subarc
        (diskRay p s β (win (Metric.ball c δ)) (win (Metric.ball c η)) (win (Metric.ball c ε)) (Z n) φ)

/-- the line of the coupling of the word `a` follows the rays of every dense family -/
def FollowedFor (p : PairParameters) (L : CircleWord → Measure DiskPair) (a : CircleWord) : Prop :=
  ∀ Ω : Set ℂ, IsOpen Ω → Ω ⊆ D \ {0} → ∀ Z : ℕ → ℂ, Ω ⊆ closure (range Z ∩ Ω) →
    ∀ᵐ y ∂L a, DiskFollowed p (a.strength p.q) Ω Z y.1 y.2

/-- **Piece: a typical gap.** For Lebesgue almost every gap (plane coupling stopped at a capacity time, then the
disintegration over the stub; q-lines.md MERGE (a)-(c)). -/
theorem followed_gap (p : PairParameters) (hp : p.good) (L : CircleWord → Measure DiskPair)
    (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L) :
    ∀ᵐ x ∂volume.restrict (Ioo 0 (2 * π)), ∀ w : ℝ,
      FollowedFor p L (CircleWord.reciprocal w (w + x - 2 * π) p.ρ) := by
  sorry

/-- **Piece: restart at the first time of gap `x`.** `τ` is the first time the gap is `x` (a stopping time,
`recordStop_levelStop`), where the restart clause of 21.1 applies and the word cut there has gap `x`. If the coupling
started at the gap `x` follows the rays, then every coupling follows them after `τ`, at the points not on the line at
`τ` (the rays move with the chart; q-lines.md MERGE (e)). -/
theorem followed_at_hit (p : PairParameters) (hp : p.good) (L : CircleWord → Measure DiskPair)
    (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L) (x : ℝ) (hx : x ∈ Ioo 0 (2 * π))
    (hG : ∀ w : ℝ, FollowedFor p L (CircleWord.reciprocal w (w + x - 2 * π) p.ρ)) (w v : ℝ)
    (ho : (CircleWord.reciprocal w v p.ρ).ordered) (Ω : Set ℂ) (hΩ : IsOpen Ω) (hΩD : Ω ⊆ D \ {0})
    (Z : ℕ → ℂ) (hZ : Ω ⊆ closure (range Z ∩ Ω)) (T : ℝ≥0) :
    ∀ᵐ y ∂L (CircleWord.reciprocal w v p.ρ), ∀ t : ℝ≥0,
      y.1.oneGap (IGBlueprint.Lib.N20_1.levelStop (x - 2 * π) 0 T y.1) = x - 2 * π →
      IGBlueprint.Lib.N20_1.levelStop (x - 2 * π) 0 T y.1 < t → radialTip y.1.W t ∈ Ω →
      radialTip y.1.W t ∉ y.1.trace (IGBlueprint.Lib.N20_1.levelStop (x - 2 * π) 0 T y.1) →
      FollowedAt p ((CircleWord.reciprocal w v p.ρ).strength p.q) Ω Z y.1 y.2 t := by
  have hq : flowing p.q := hp.1
  have hρ : -2 < p.ρ := by
    have h1 := hp.2.1
    have h2 := hp.2.2
    have hl : 0 < lam p.q := by unfold lam; exact div_pos Real.pi_pos (Real.sqrt_pos.2 hq.1)
    have h3 : 0 < p.r / lam p.q := div_pos (h1.trans h2) hl
    have e : p.ρ = p.r / lam p.q - 2 := by
      unfold PairParameters.ρ PairParameters.left PairParameters.right
      rw [sub_div]; ring
    rw [e]; linarith
  exact IGBlueprint.Lib.N79_1FollowedRestart.ae_follows_after (C := refC p) hq (plane_graph p.q hq) hρ hL hx hΩ hΩD Z T
    (fun w' Ω' hΩ' hΩ'D Z' hZ' => hG w' Ω' hΩ' hΩ'D Z' hZ') hZ w v ho

/-- **Restart at the gap `x`**: after every time at which the gap is `x`, from the first such time. -/
theorem followed_after (p : PairParameters) (hp : p.good) (L : CircleWord → Measure DiskPair)
    (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L) (x : ℝ) (hx : x ∈ Ioo 0 (2 * π))
    (hG : ∀ w : ℝ, FollowedFor p L (CircleWord.reciprocal w (w + x - 2 * π) p.ρ)) (w v : ℝ)
    (ho : (CircleWord.reciprocal w v p.ρ).ordered) (Ω : Set ℂ) (hΩ : IsOpen Ω) (hΩD : Ω ⊆ D \ {0})
    (Z : ℕ → ℂ) (hZ : Ω ⊆ closure (range Z ∩ Ω)) :
    ∀ᵐ y ∂L (CircleWord.reciprocal w v p.ρ), ∀ t₀ t : ℝ≥0, y.1.V 0 t₀ + 2 * π - y.1.W t₀ = x → t₀ < t →
      radialTip y.1.W t ∈ Ω → radialTip y.1.W t ∉ y.1.trace t₀ →
      FollowedAt p ((CircleWord.reciprocal w v p.ρ).strength p.q) Ω Z y.1 y.2 t := by
  have hq : 0 < p.q := hp.1.1
  have hρ : -2 < p.ρ := by
    have h1 := hp.2.1
    have h2 := hp.2.2
    have hl : 0 < lam p.q := by unfold lam; exact div_pos Real.pi_pos (Real.sqrt_pos.2 hq)
    have h3 : 0 < p.r / lam p.q := div_pos (h1.trans h2) hl
    have e : p.ρ = p.r / lam p.q - 2 := by
      unfold PairParameters.ρ PairParameters.left PairParameters.right
      rw [sub_div]; ring
    rw [e]; linarith
  have hk : ¬(CircleWord.reciprocal w v p.ρ).killed := by
    set a : CircleWord := CircleWord.reciprocal w v p.ρ with had
    have hk : ¬ a.killed := by
      have hle : ∀ x : ℝ, -2 < a.atGap x := by
        intro x
        have hsub : Subsingleton a.Idx := by
          show Subsingleton (Fin 1)
          infer_instance
        have hu : (Finset.univ : Finset a.Idx) = {⟨0, Nat.one_pos⟩} :=
          Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_univ _, fun j _ => Subsingleton.elim _ _⟩
        unfold CircleWord.atGap
        rw [hu, Finset.sum_singleton]
        split
        · exact hρ
        · norm_num
      rintro (h | h)
      · exact absurd h (not_le.2 (hle _))
      · exact absurd h (not_le.2 (hle _))
    exact hk
  have hcont : ∀ᵐ y ∂L (CircleWord.reciprocal w v p.ρ), Continuous y.1.oneGap := by
    have h : ∀ᵐ r ∂radial p.q (0 / Real.sqrt p.q) (CircleWord.reciprocal w v p.ρ), Continuous r.oneGap := by
      filter_upwards [IGBlueprint.Lib.N21_1Pair.ae_radial_live_cuts (μ := 0 / Real.sqrt p.q) hq ho hk] with r hr
      exact (hr.1.2 0).sub hr.1.1
    have e := ((hL.2 _ ho).1).1
    rw [← e] at h
    exact ae_of_ae_map measurable_fst.aemeasurable h
  have hT := ae_all_iff.2 fun n : ℕ =>
    followed_at_hit p hp L hL x hx hG w v ho Ω hΩ hΩD Z hZ (n : ℝ≥0)
  filter_upwards [hT, hcont] with y hy hc t₀ t hgap ht htΩ hoff
  obtain ⟨n, hn⟩ := exists_nat_gt t₀
  set τ := IGBlueprint.Lib.N20_1.levelStop (x - 2 * π) 0 (n : ℝ≥0) y.1 with hτ
  have hb : y.1.oneGap t₀ = x - 2 * π := by
    unfold Radial.oneGap; linarith
  have hle : τ ≤ t₀ :=
    (IGBlueprint.Lib.N20_1.levelStop_le_iff hc hn).2 ⟨t₀, ⟨zero_le, le_rfl⟩, hb⟩
  have hval : y.1.oneGap τ = x - 2 * π := by
    have hcl : IsClosed (insert (n : ℝ≥0) (Icc 0 (n : ℝ≥0) ∩ y.1.oneGap ⁻¹' {x - 2 * π})) :=
      singleton_union ▸ isClosed_singleton.union (isClosed_Icc.inter (isClosed_singleton.preimage hc))
    have hm : τ ∈ insert (n : ℝ≥0) (Icc 0 (n : ℝ≥0) ∩ y.1.oneGap ⁻¹' {x - 2 * π}) :=
      hcl.csInf_mem (insert_nonempty _ _) (OrderBot.bddBelow _)
    rcases mem_insert_iff.1 hm with h | h
    · exact absurd (h ▸ hle) (not_le.2 hn)
    · exact h.2
  exact hy n t hval (hle.trans_lt ht) htΩ
    (fun h => hoff (image_mono (Icc_subset_Icc_right hle) h))

theorem disk_followed (p : PairParameters) (hp : p.good) (L : CircleWord → Measure DiskPair)
    (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L) (w v : ℝ)
    (ho : (CircleWord.reciprocal w v p.ρ).ordered) (Ω : Set ℂ) (hΩ : IsOpen Ω) (hΩD : Ω ⊆ D \ {0})
    (Z : ℕ → ℂ) (hZ : Ω ⊆ closure (range Z ∩ Ω)) :
    ∀ᵐ y ∂L (CircleWord.reciprocal w v p.ρ),
      DiskFollowed p ((CircleWord.reciprocal w v p.ρ).strength p.q) Ω Z y.1 y.2 := by
  have hq : 0 < p.q := hp.1.1
  have hρ : -2 < p.ρ := by
    have h1 := hp.2.1
    have h2 := hp.2.2
    have hl : 0 < lam p.q := by unfold lam; exact div_pos Real.pi_pos (Real.sqrt_pos.2 hq)
    have h3 : 0 < p.r / lam p.q := div_pos (h1.trans h2) hl
    have e : p.ρ = p.r / lam p.q - 2 := by
      unfold PairParameters.ρ PairParameters.left PairParameters.right
      rw [sub_div]; ring
    rw [e]; linarith
  -- the good gaps, and a countable dense set of them
  set G : Set ℝ := {x | x ∈ Ioo 0 (2 * π) ∧
    ∀ w : ℝ, FollowedFor p L (CircleWord.reciprocal w (w + x - 2 * π) p.ρ)} with hG
  have hdense : Ioo 0 (2 * π) ⊆ closure G := by
    intro x hx
    rw [mem_closure_iff]
    intro U hU hxU
    by_contra hne
    have h0 : volume (U ∩ Ioo 0 (2 * π)) ≠ 0 :=
      ((hU.inter isOpen_Ioo).measure_pos volume ⟨x, hxU, hx⟩).ne'
    have h1 := (ae_restrict_iff' measurableSet_Ioo).1 (followed_gap p hp L hL)
    refine h0 (measure_mono_null ?_ (ae_iff.1 h1))
    intro y hy h
    exact hne ⟨y, hy.1, hy.2, h hy.2⟩
  obtain ⟨S, hSG, hSc, hGS⟩ : ∃ S : Set ℝ, S ⊆ G ∧ S.Countable ∧ G ⊆ closure S :=
    (TopologicalSpace.IsSeparable.of_separableSpace G).exists_countable_dense_subset
  have hSd : Ioo 0 (2 * π) ⊆ closure S := hdense.trans (closure_minimal hGS isClosed_closure)
  have hafter : ∀ᵐ y ∂L (CircleWord.reciprocal w v p.ρ), ∀ x ∈ S, ∀ t₀ t : ℝ≥0,
      y.1.V 0 t₀ + 2 * π - y.1.W t₀ = x → t₀ < t → radialTip y.1.W t ∈ Ω → radialTip y.1.W t ∉ y.1.trace t₀ →
      FollowedAt p ((CircleWord.reciprocal w v p.ρ).strength p.q) Ω Z y.1 y.2 t :=
    (ae_ball_iff hSc).2 fun x hx =>
      followed_after p hp L hL x (hSG hx).1 (hSG hx).2 w v ho Ω hΩ hΩD Z hZ
  have hmove : ∀ᵐ y ∂L (CircleWord.reciprocal w v p.ρ), y.1.valid ∧ y.1.life ≠ 0 ∧
      ∀ t : ℝ≥0, 0 < t → ∀ D' : Set ℝ, Ioo 0 (2 * π) ⊆ closure D' →
        ∃ s < t, y.1.V 0 s + 2 * π - y.1.W s ∈ D' := by
    have h := IGBlueprint.Lib.N79_1GapMoves.ae_gap_moves (μ := 0 / Real.sqrt p.q) hq hρ ho
    have e := ((hL.2 _ ho).1).1
    rw [← e] at h
    exact ae_of_ae_map measurable_fst.aemeasurable h
  filter_upwards [hafter, hmove] with y hy hm t ht htΩ N hN e he
  have hnorm : ‖radialTip y.1.W t‖ < 1 := by
    have h := (hΩD htΩ).1
    rwa [IGBlueprint.D, mem_ball_zero_iff] at h
  obtain ⟨s, hs, hoff⟩ := IGBlueprint.Lib.N79_1GapMoves.exists_notMem_trace hm.1 hm.2.1 hnorm
  obtain ⟨t₀, ht₀, hS⟩ := hm.2.2 (min s t) (lt_min hs ht) S hSd
  exact hy _ hS t₀ t rfl (ht₀.trans_le (min_le_right _ _)) htΩ
    (hoff t₀ (ht₀.le.trans (min_le_left _ _))) N hN e he

section RayMembers

open Metric LQGMetric InteractingSLE.GFF

/-! ### The members of the rays (22.1), and the move of the chart

The one borrowed fact is the plane graph property of a flow seed (28.3, proved in the tree modulo its external
results; its module cannot be imported next to Joint3). -/

/-- A disc, read in the coordinate centred at `z`. -/
theorem around_disc (c z : ℂ) (r : ℝ) : around (win (ball c r)) z = win (ball (c-z) r) := by
  have hp : points (win (ball c r)) = ball c r := isOpen_ball.interior_eq
  have ht : win (ball c r) ≠ ⊤ := by
    intro h
    have h1 : points (win (ball c r)) = univ := by rw [h]; rfl
    rw [hp] at h1
    have h2 : Bornology.IsBounded (univ : Set ℂ) := h1 ▸ isBounded_ball
    exact NormedSpace.unbounded_univ ℝ ℂ h2
  rw [around, ite_eq_right ht, hp]
  congr 1
  ext w
  simp [mem_ball, dist_eq_norm, sub_sub_eq_add_sub]

theorem points_disc (c : ℂ) (r : ℝ) : points (win (ball c r)) = ball c r := isOpen_ball.interior_eq

/-- Two discs about one point. -/
theorem disc_compactly (c : ℂ) {d e : ℝ} (hd : 0 < d) (h : d < e) :
    insideCompactly (win (ball c d)) (win (ball c e)) := by
  unfold insideCompactly
  rw [points_disc, points_disc, closure_ball c hd.ne']
  exact ⟨isCompact_closedBall c d, closedBall_subset_ball h⟩

theorem disc_exitWindow {c : ℂ} {d e : ℝ} (h0 : (0 : ℂ) ∈ ball c d) (h : d < e) :
    exitWindow (win (ball c d)) (win (ball c e)) := by
  have hd : 0 < d := pos_of_mem_ball h0
  refine ⟨by rw [points_disc]; exact h0, ?_, disc_compactly c hd h⟩
  rw [points_disc]
  exact (convex_ball c d).isConnected ⟨0,h0⟩

theorem disc_properData {c : ℂ} {r : ℝ} (h0 : (0 : ℂ) ∈ ball c r) :
    properData (win (ball c r)) (fun _ => 0) := by
  have hr : 0 < r := pos_of_mem_ball h0
  have hfar : Disjoint (points (win (ball c r))) (ball (c+((2*r+1 : ℝ) : ℂ)) 1) := by
    rw [points_disc]
    refine ball_disjoint_ball ?_
    rw [dist_self_add_right, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  refine ⟨⟨⟨0, by rw [points_disc]; exact h0⟩, IGBlueprint.Lib.N22_1.zbAdmissible_of_disjoint_ball one_pos hfar⟩, ?_, ?_, ?_, ?_⟩
  · rw [points_disc]
    exact (convex_ball c r).isConnected ⟨0,h0⟩
  · rw [points_disc]
    exact h0
  · intro h
    have h1 : points (win (ball c r)) = univ := by rw [h]; rfl
    rw [points_disc] at h1
    have h2 : Bornology.IsBounded (univ : Set ℂ) := h1 ▸ isBounded_ball
    exact NormedSpace.unbounded_univ ℝ ℂ h2
  · exact fun x _ => ⟨contDiffAt_const, Eventually.of_forall fun _ => by simp⟩

/-- **A member, from 22.1.** `V`, `O`, `U` are discs about `c` with radii `d < e < ε`, and `z` lies in the smallest one.
The one hypothesis is the plane graph property of the flow seed. -/
theorem ray_member_of_planeGraph (q : ℝ) (hq : flowing q) (hg : PlaneGraph (.flow q 0 0)) (c z : ℂ) {d e ε : ℝ}
    (hz : z ∈ ball c d) (h1 : d < e) (h2 : e < ε) :
    let V := win (ball c d)
    let O := win (ball c e)
    let U := win (ball c ε)
    ∃ F : Fld (around O z) → Curve, Measurable F ∧ properData (around U z) (fun _ => 0) ∧
      ∀ᵐ x ∂exitJoint (.flow q 0 0) (fun _ => 0) (around V z) (around U z),
        F (restrictField (around O z) x.2) = x.1.exitPath (around V z) := by
  intro V O U
  have h0 : (0 : ℂ) ∈ ball (c-z) d := by
    rw [mem_ball, dist_eq_norm]
    rw [mem_ball, dist_eq_norm] at hz
    rwa [zero_sub, neg_sub]
  have hd : 0 < d := pos_of_mem_ball h0
  have hV : around V z = win (ball (c-z) d) := around_disc c z d
  have hO : around O z = win (ball (c-z) e) := around_disc c z e
  have hU : around U z = win (ball (c-z) ε) := around_disc c z ε
  have hpr : properData (around U z) (fun _ => 0) := by
    rw [hU]
    exact disc_properData (ball_subset_ball (h1.trans h2).le h0)
  have hVU : exitWindow (around V z) (around U z) := by
    rw [hV, hU]; exact disc_exitWindow h0 (h1.trans h2)
  have hOU : exitWindow (around O z) (around U z) := by
    rw [hO, hU]; exact disc_exitWindow (ball_subset_ball h1.le h0) h2
  have hVO : insideCompactly (around V z) (around O z) := by
    rw [hV, hO]; exact disc_compactly _ hd h1
  obtain ⟨_, f, hf, hae⟩ :=
    (((n22_1 _ (around U z) (fun _ => 0) (IGBlueprint.Lib.PlaneTurn.flow_good hq) hpr).1 _ hVU).2.2
      _ hOU hVO).2 hg
  exact ⟨fun h => f (reduceField _ h), hf.comp (fun _ hs => hs), hpr, hae⟩

/-- the annular map is differentiable, one to one up to the period, and takes the strip into itself -/
theorem cut_chart (I : AnnularCut) (hI : I.marked) (ht : TipRead I) :
    DifferentiableOn ℂ (fun w => value (I.logPoint w)) (strip I.modulus) ∧
      (∀ w ∈ strip I.modulus, pt (value (I.logPoint w)) = I.logPoint w) ∧
      (∀ w ∈ strip I.modulus, ∀ w' ∈ strip I.modulus, value (I.logPoint w) = value (I.logPoint w') →
        ∃ j : ℤ, w' = w + (j * (2 * π) : ℝ) * Complex.I) := by
  have he : (refRay I).generated ∧ I.stub = (refRay I).prefixTo I.time ∧ ReadsTip I (refRay I) :=
    Classical.epsilon_spec ht
  obtain ⟨-, hF, -, -, -, -, -, hpole, -, -, -⟩ := cut_data hI he.1 he.2.1
  have hV : pole ∉ I.outer.region ∩ (refRay I).domain I.time := fun h => hpole h.1
  obtain ⟨hLd, hLpt, -, hLinj, -⟩ := logMap_props hF hV
  exact ⟨hLd, hLpt, hLinj⟩

/-- the shift of the disk field, read on the strip, has the period of the strip -/
theorem shift_periodic (p : PairParameters) (I : AnnularCut) (hp : p.good) (hI : I.marked) (ht : TipRead I) :
    ∀ w ∈ strip I.modulus, ∀ j : ℤ,
      let f : ℂ → ℝ := fun w => (refWord p I).strength p.q * refArg I w - chi p.q * refTurn I w +
        AnnularCut.γ p * (I.diskLift w).im + chi p.q * I.diskTurn w
      f (w + (j * (2 * π) : ℝ) * Complex.I) = f w := by
  intro w hw j f
  obtain ⟨α, -, -, -, -, -, -, ⟨-, -, -, hap, -⟩, -, -, hbp, -⟩ := ref_data hI ht
  obtain ⟨-, hζp, -, -, -, -, hτp⟩ := cut_lift hI
  have hs' : (refWord p I).strength p.q = chi p.q + AnnularCut.γ p := by
    have htot : (refWord p I).total = p.ρ := by
      change ∑ _i : Fin 1, p.ρ = p.ρ
      exact Fin.sum_univ_one _
    have hq : 0 < Real.sqrt p.q := Real.sqrt_pos.2 hp.1.1
    unfold CircleWord.strength AnnularCut.γ fullTurn
    rw [htot]
    congr 1
    unfold PairParameters.ρ PairParameters.left PairParameters.right lam InteractingSLE.sleLambda
    field_simp
    ring
  have hmem : ∀ v ∈ strip I.modulus, ∀ k : ℤ, v + (k * (2 * π) : ℝ) * Complex.I ∈ strip I.modulus := by
    intro v hv k
    have e : (v + (k * (2 * π) : ℝ) * Complex.I).re = v.re := by simp
    change _ ∈ Ioo 0 I.modulus
    rw [e]; exact hv
  have h1 : ∀ v ∈ strip I.modulus, f (v + (2 * π : ℝ) * Complex.I) = f v := fun v hv => by
    simp only [f, hap v hv, hbp v hv, hζp v hv, hτp v hv, Complex.add_im,
      Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
      Complex.I_re, mul_zero, add_zero, hs']
    ring
  have hper : Function.Periodic (fun k : ℤ => f (w + (k * (2 * π) : ℝ) * Complex.I)) 1 := by
    intro k
    have e : w + (((k + 1 : ℤ) : ℝ) * (2 * π) : ℝ) * Complex.I =
        (w + ((k : ℝ) * (2 * π) : ℝ) * Complex.I) + (2 * π : ℝ) * Complex.I := by
      push_cast; ring
    change f (w + (((k + 1 : ℤ) : ℝ) * (2 * π) : ℝ) * Complex.I) = _
    rw [e]
    exact h1 _ (hmem w hw k)
  have h := hper.int_mul_eq j
  simpa using h

/-- an injective holomorphic function is open -/
theorem isOpen_image_univalent {g : ℂ → ℂ} {s t : Set ℂ} (hs : IsOpen s) (hg : DifferentiableOn ℂ g s)
    (hi : InjOn g s) (hto : IsOpen t) (hts : t ⊆ s) : IsOpen (g '' t) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z, hz, rfl⟩
  have han := hg.analyticAt (hs.mem_nhds (hts hz))
  rw [← han.hasStrictDerivAt.map_nhds_eq (QuantumZipper.CA.deriv_ne_zero_of_injOn hs hg hi (hts hz))]
  exact image_mem_map (hto.mem_nhds hz)

theorem differentiableOn_inverse {g : ℂ → ℂ} {s : Set ℂ} (hs : IsOpen s) (hg : DifferentiableOn ℂ g s)
    (hi : InjOn g s) : DifferentiableOn ℂ (Function.invFunOn g s) (g '' s) := by
  rintro _ ⟨z, hz, rfl⟩
  set h := Function.invFunOn g s with hh
  have hhg : ∀ x ∈ s, h (g x) = x := fun x hx => hi.leftInvOn_invFunOn hx
  have hW : IsOpen (g '' s) := isOpen_image_univalent hs hg hi hs Subset.rfl
  have hc : ContinuousAt h (g z) := by
    rw [ContinuousAt, hhg z hz]
    intro N hN
    rw [mem_map]
    obtain ⟨t, ht, hto, hzt⟩ := _root_.mem_nhds_iff.1 (inter_mem hN (hs.mem_nhds hz))
    have hts : t ⊆ s := fun x hx => (ht hx).2
    refine mem_of_superset ((isOpen_image_univalent hs hg hi hto hts).mem_nhds ⟨z, hzt, rfl⟩) ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_preimage, hhg x (hts hx)]
    exact (ht hx).1
  have hd : HasDerivAt g (deriv g z) (h (g z)) := by
    rw [hhg z hz]
    exact (hg.differentiableAt (hs.mem_nhds hz)).hasDerivAt
  have hev : ∀ᶠ y in 𝓝 (g z), g (h y) = y := by
    filter_upwards [hW.mem_nhds ⟨z, hz, rfl⟩] with y hy
    exact Function.invFunOn_eq hy
  exact (HasDerivAt.of_local_left_inverse hc hd
    (QuantumZipper.CA.deriv_ne_zero_of_injOn hs hg hi hz) hev).differentiableAt.differentiableWithinAt

/-- **The rays move with the chart** (24.3 for the change of coordinate, `N79_1RayWindow.ray_window` for the mean and
the ambient disc): a ray of the disk field is a piece of the image of the ray of the strip. -/
theorem ray_transport (p : PairParameters) (I : AnnularCut) (hp : p.good) (hI : I.marked)
    (hs : I.separated) (ht : TipRead I) (x' : ℝ) (hx : x' ∈ Ioo 0 I.modulus)
    (c z c' : ℂ) (δ η ε δ' η' ε' : ℚ) (β C : ℝ)
    (h1 : δ < η) (h2 : η < ε) (h3 : (ε : ℝ) < π) (hz : z ∈ Metric.ball c δ)
    (hU : Metric.closedBall c ε ⊆ {u : ℂ | u.re ∈ Ioo 0 x'})
    (h1' : δ' < η') (h2' : η' < ε') (hz' : stubMap I z ∈ Metric.ball c' δ')
    (hU' : Metric.ball c' ε' ⊆ stubMap I '' Metric.ball c δ)
    (hβ : ∀ u ∈ Metric.ball c ε, refArg I u = β + Complex.arg (stubMap I u * Complex.exp (-(β : ℂ) * Complex.I))) :
    ∀ᵐ φ ∂gffLaw dWin ((refWord p I).harmonic p.q C), ∀ h : Fld I.window,
      restrictField (collar I x') h = toCollar p I x' φ →
      ∃ R : ℝ → ℂ, ContinuousOn R unitInterval ∧ MapsTo R unitInterval (Metric.closedBall c ε) ∧
        I.localRay p false (win (Metric.ball c δ)) (win (Metric.ball c η)) (win (Metric.ball c ε)) z h =
          (Curve.ofFun fun u => pt (R u)) ∧
        ∃ σ ∈ Ioc (0 : ℝ) 1, diskRay p ((refWord p I).strength p.q) β (win (Metric.ball c' δ'))
          (win (Metric.ball c' η')) (win (Metric.ball c' ε')) (stubMap I z) φ =
          Curve.ofFun fun u => pt (stubMap I (R (σ * u))) := by
  have hk : flowing p.q := hp.1
  have h1r : (δ : ℝ) < η := by exact_mod_cast h1
  have h2r : (η : ℝ) < ε := by exact_mod_cast h2
  have h1r' : (δ' : ℝ) < η' := by exact_mod_cast h1'
  have h2r' : (η' : ℝ) < ε' := by exact_mod_cast h2'
  set G : ℂ → ℂ := stubMap I with hGd
  set w0 : ℂ := G z with hw0
  set s : ℝ := (refWord p I).strength p.q with hsd
  have hδ0 : (0 : ℝ) < δ := Metric.pos_of_mem_ball hz
  have hδ'0 : (0 : ℝ) < δ' := Metric.pos_of_mem_ball hz'
  -- the discs about the centres of the two charts
  have h0d : (0 : ℂ) ∈ ball (c - z) (δ : ℝ) := by
    rw [mem_ball, dist_eq_norm, zero_sub, neg_sub, ← dist_eq_norm]
    exact mem_ball.1 hz
  have h0d' : (0 : ℂ) ∈ ball (c' - w0) (δ' : ℝ) := by
    rw [mem_ball, dist_eq_norm, zero_sub, neg_sub, ← dist_eq_norm]
    exact mem_ball.1 hz'
  have hadd : ∀ (a b u : ℂ) (r : ℝ), u ∈ ball (a - b) r ↔ u + b ∈ ball a r := by
    intro a b u r
    rw [mem_ball, mem_ball, dist_eq_norm, dist_eq_norm, sub_sub_eq_add_sub]
  have hBU : ∀ u ∈ closedBall c (ε : ℝ), u ∈ strip I.modulus := fun u hu =>
    ⟨(hU hu).1, (hU hu).2.trans hx.2⟩
  have hBS : ball c (ε : ℝ) ⊆ strip I.modulus := fun u hu => hBU u (ball_subset_closedBall hu)
  have hBx : ∀ u ∈ ball c (ε : ℝ), u.re ∈ Ioo 0 x' := fun u hu => hU (ball_subset_closedBall hu)
  obtain ⟨hGd', hG1, -, hGinj, -⟩ := ref_read I hI ht
  obtain ⟨hLd, hLpt, hLinj⟩ := cut_chart I hI ht
  set L : ℂ → ℂ := fun w => value (I.logPoint w) with hL
  -- two points of the small disc do not differ by a period
  have hper : ∀ a ∈ ball c (ε : ℝ), ∀ b ∈ ball c (ε : ℝ), ∀ j : ℤ,
      b = a + (j * (2 * π) : ℝ) * Complex.I → a = b := by
    intro a ha b hb j hj
    have h4 : ‖b - a‖ < 2 * π := by
      have := dist_triangle_right b a c
      rw [dist_eq_norm] at this
      rw [mem_ball] at ha hb
      linarith
    have h5 : ‖b - a‖ = |(j : ℝ)| * (2 * π) := by
      rw [hj, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_mul, abs_of_pos Real.two_pi_pos]
    have h6 : |(j : ℝ)| < 1 := by
      rw [h5] at h4
      exact (mul_lt_iff_lt_one_left Real.two_pi_pos).1 h4
    have h7 : j = 0 := by
      have : |j| < 1 := by exact_mod_cast h6
      exact Int.abs_lt_one_iff.1 this
    rw [hj, h7]; simp
  have hGiB : InjOn G (ball c ε) := fun a ha b hb e => by
    obtain ⟨j, hj⟩ := hGinj a (hBS ha) b (hBS hb) e
    exact hper a ha b hb j hj
  have hLiB : InjOn L (ball c ε) := fun a ha b hb e => by
    obtain ⟨j, hj⟩ := hLinj a (hBS ha) b (hBS hb) e
    exact hper a ha b hb j hj
  -- the chart in the coordinates centred at `z` and at `w0`
  set g : ℂ → ℂ := fun u => G (u + z) - w0 with hg
  have hmapz : ∀ r : ℝ, r ≤ ε → MapsTo (fun u => u + z) (ball (c - z) r) (ball c ε) := fun r hr u hu =>
    ball_subset_ball hr ((hadd c z u r).1 hu)
  have hgd : DifferentiableOn ℂ g (ball (c - z) ε) :=
    ((hGd'.mono hBS).comp (differentiableOn_id.add_const z) (hmapz ε le_rfl)).sub_const w0
  have hgi : InjOn g (ball (c - z) ε) := fun a ha b hb e =>
    add_right_cancel (hGiB (hmapz ε le_rfl ha) (hmapz ε le_rfl hb) (sub_left_injective e))
  have hg0 : g 0 = 0 := by simp [g, hw0]
  have hsmall : ∀ r : ℝ, r ≤ ε → ball (c - z) r ⊆ ball (c - z) (ε : ℝ) := fun r hr => ball_subset_ball hr
  have hop : ∀ r : ℝ, r ≤ ε → IsOpen (g '' ball (c - z) r) := fun r hr =>
    isOpen_image_univalent isOpen_ball hgd hgi isOpen_ball (hsmall r hr)
  have hpts : ∀ r : ℝ, r ≤ ε → points (win (g '' ball (c - z) r)) = g '' ball (c - z) r := fun r hr =>
    (hop r hr).interior_eq
  have hg1 : ∀ u ∈ ball (c - z) (ε : ℝ), ‖g u + w0‖ < 1 := fun u hu => by
    simp only [g, sub_add_cancel]
    exact hG1 _ (hBS (hmapz ε le_rfl hu))
  have hw01 : ‖w0‖ < 1 := by
    have h := hg1 0 (hsmall δ (h1r.trans h2r).le h0d)
    rwa [hg0, zero_add] at h
  have hZB : ∀ V : Window, points V ⊆ g '' ball (c - z) (ε : ℝ) → ZBAdmissible V := by
    intro V hV
    refine IGBlueprint.Lib.N22_1.zbAdmissible_of_disjoint_ball (c := 5) one_pos (disjoint_left.2 fun y hy h5 => ?_)
    obtain ⟨u, hu, rfl⟩ := hV hy
    have h6 := hg1 u hu
    have h7 : ‖g u‖ < 2 := by
      have := norm_sub_le (g u + w0) w0
      rw [add_sub_cancel_right] at this
      linarith
    rw [mem_ball, dist_eq_norm] at h5
    have h8 := norm_sub_norm_le (5 : ℂ) (g u)
    rw [norm_sub_rev (5 : ℂ)] at h8
    have h9 : ‖(5 : ℂ)‖ = 5 := by norm_num
    linarith
  have hdisc : ∀ r : ℝ, r ≤ ε → ball (c' - w0) (ε' : ℝ) ⊆ g '' ball (c - z) (δ : ℝ) := by
    intro _ _ y hy
    obtain ⟨t, htm, hte⟩ := hU' ((hadd c' w0 y _).1 hy)
    refine ⟨t - z, (hadd c z _ _).2 (by rwa [sub_add_cancel]), ?_⟩
    simp only [g, sub_add_cancel, hte, add_sub_cancel_right]
  have hdiscδ := hdisc ε le_rfl
  have hdiscη : ball (c' - w0) (ε' : ℝ) ⊆ g '' ball (c - z) (η : ℝ) :=
    hdiscδ.trans (image_mono (ball_subset_ball h1r.le))
  have hdiscε : ball (c' - w0) (ε' : ℝ) ⊆ g '' ball (c - z) (ε : ℝ) :=
    hdiscδ.trans (image_mono (ball_subset_ball (h1r.trans h2r).le))
  set f : ℂ → ℂ := Function.invFunOn g (ball (c - z) ε) with hf
  have hfg : ∀ u ∈ ball (c - z) (ε : ℝ), f (g u) = u := fun u hu => hgi.leftInvOn_invFunOn hu
  -- the windows
  set DW : Window := win (g '' ball (c - z) (ε : ℝ)) with hDd
  have hpD : points DW = g '' ball (c - z) ε := hpts ε le_rfl
  have hpV : points (around (win (ball c δ)) z) = ball (c - z) δ := by rw [around_disc, points_disc]
  have hpO : points (around (win (ball c η)) z) = ball (c - z) η := by rw [around_disc, points_disc]
  have hpU : points (around (win (ball c ε)) z) = ball (c - z) ε := by rw [around_disc, points_disc]
  have hpV' : points (around (win (ball c' δ')) w0) = ball (c' - w0) δ' := by rw [around_disc, points_disc]
  have hpO' : points (around (win (ball c' η')) w0) = ball (c' - w0) η' := by rw [around_disc, points_disc]
  have hfD : MapsTo f (points DW) (points (around (win (ball c ε)) z)) := by
    rw [hpD, hpU]
    rintro _ ⟨u, hu, rfl⟩
    rw [hfg u hu]; exact hu
  have hfdiff : DifferentiableOn ℂ f (points DW) := by
    rw [hpD]; exact differentiableOn_inverse isOpen_ball hgd hgi
  have hgdU : DifferentiableOn ℂ g (points (around (win (ball c ε)) z)) := by rw [hpU]; exact hgd
  have h0U : (0 : ℂ) ∈ ball (c - z) (ε : ℝ) := hsmall δ (h1r.trans h2r).le h0d
  have hf0 : f 0 = 0 := by
    have := hfg 0 h0U
    rwa [hg0] at this
  have hbij : BijOn f (points DW) (points (around (win (ball c ε)) z)) := by
    refine ⟨hfD, fun a ha b hb e => ?_, fun u hu => ?_⟩
    · rw [hpD] at ha hb
      rw [← Function.invFunOn_eq ha, ← Function.invFunOn_eq hb]
      exact congrArg g e
    · rw [hpU] at hu
      exact ⟨g u, hpD ▸ mem_image_of_mem g hu, hfg u hu⟩
  have hinv : InvOn g f (points DW) (points (around (win (ball c ε)) z)) := by
    refine ⟨fun y hy => ?_, fun u hu => ?_⟩
    · rw [hpD] at hy; exact Function.invFunOn_eq hy
    · rw [hpU] at hu; exact hfg u hu
  -- the arguments
  obtain ⟨α, -, -, -, -, -, -, ⟨-, -, hah, -, -⟩, hbl, hbh, -, -⟩ := ref_data hI ht
  set a : ℂ → ℝ := fun u => refTurn I (u + z) with haa
  have hLift : Lift (points (around (win (ball c ε)) z)) g a := by
    rw [hpU]
    refine ⟨hbl.1.comp (continuous_add_const z).continuousOn fun u hu => hBS (hmapz ε le_rfl hu), fun u hu => ?_⟩
    have e : deriv g u = deriv G (u + z) := by
      simp only [g, deriv_sub_const]
      exact deriv_comp_add_const G z u
    rw [e]
    exact hbl.2 _ (hBS (hmapz ε le_rfl hu))
  have hDp : properData DW (fun w => chi p.q * a (f w)) := by
    refine ⟨⟨⟨0, ?_⟩, hZB DW hpD.le⟩, ?_, ?_, ?_,
      IGBlueprint.Lib.N79_1.harmonic_chart_mean p.q hfdiff hfD hgdU hLift⟩
    · exact hpD ▸ ⟨0, h0U, hg0⟩
    · rw [hpD]
      exact ((convex_ball _ _).isConnected ⟨0, h0U⟩).image g hgd.continuousOn
    · exact hpD ▸ ⟨0, h0U, hg0⟩
    · intro htop
      have h10 : (10 : ℂ) ∈ points DW := by rw [htop]; trivial
      rw [hpD] at h10
      obtain ⟨u, hu, e⟩ := h10
      have h6 := hg1 u hu
      rw [e] at h6
      have h8 := norm_sub_le ((10 : ℂ) + w0) w0
      rw [add_sub_cancel_right] at h8
      have h9 : ‖(10 : ℂ)‖ = 10 := by norm_num
      linarith
  have hUp : properData (around (win (ball c ε)) z) (fun _ => 0) := by
    rw [around_disc]; exact disc_properData h0U
  have hV : exitWindow (around (win (ball c δ)) z) (around (win (ball c ε)) z) := by
    rw [around_disc, around_disc]; exact disc_exitWindow h0d (h1r.trans h2r)
  have hO : around (win (ball c η)) z ≤ around (win (ball c ε)) z := by
    intro u hu
    change u ∈ points _ at hu ⊢
    rw [hpO] at hu; rw [hpU]; exact hsmall η h2r.le hu
  -- the two windows between the images
  set r1 : ℝ := η + (ε - η) / 3 with hr1
  set r2 : ℝ := η + 2 * ((ε - η) / 3) with hr2
  have hr1a : (η : ℝ) < r1 := by rw [hr1]; linarith
  have hr12 : r1 < r2 := by rw [hr1, hr2]; linarith
  have hr2e : r2 < ε := by rw [hr2]; linarith
  have hpE := hpts η h2r.le
  have hpE1 := hpts r1 (hr12.trans hr2e).le
  have hpE2 := hpts r2 hr2e.le
  have hcomp : ∀ r t : ℝ, 0 < r → r < t → t ≤ ε →
      insideCompactly (win (g '' ball (c - z) r)) (win (g '' ball (c - z) t)) := by
    intro r t hr hrt htε
    have hcl : closedBall (c - z) r ⊆ ball (c - z) (ε : ℝ) := closedBall_subset_ball (hrt.trans_le htε)
    have hK : IsCompact (g '' closedBall (c - z) r) :=
      (isCompact_closedBall _ _).image_of_continuousOn (hgd.continuousOn.mono hcl)
    have hsub : closure (g '' ball (c - z) r) ⊆ g '' closedBall (c - z) r :=
      closure_minimal (image_mono ball_subset_closedBall) hK.isClosed
    unfold insideCompactly
    rw [hpts r (hrt.le.trans htε), hpts t htε]
    exact ⟨hK.of_isClosed_subset isClosed_closure hsub,
      hsub.trans (image_mono (closedBall_subset_ball hrt))⟩
  have hη0 : (0 : ℝ) < η := hδ0.trans h1r
  set E : Window := win (g '' ball (c - z) (η : ℝ)) with hEd
  set E1 : Window := win (g '' ball (c - z) r1) with hE1d
  set E2 : Window := win (g '' ball (c - z) r2) with hE2d
  have hEO : points E = g '' points (around (win (ball c η)) z) := by rw [hpO]; exact hpE
  have hED : E2 ≤ DW := by
    intro y hy
    change y ∈ points _ at hy ⊢
    rw [hpE2] at hy; rw [hpD]; exact image_mono (hsmall r2 hr2e.le) hy
  have hEE : points E ⊆ points E2 := by
    rw [hpE, hpE2]; exact image_mono (ball_subset_ball (hr1a.trans hr12).le)
  have hne : (points E1).Nonempty := by
    rw [hpE1]; exact ⟨0, 0, ball_subset_ball (h1r.le.trans hr1a.le) h0d, hg0⟩
  -- the disk windows
  have hVd : exitWindow (around (win (ball c' δ')) w0) DW := by
    refine ⟨by rw [hpV']; exact h0d', ?_, ?_⟩
    · rw [hpV']; exact (convex_ball _ _).isConnected ⟨0, h0d'⟩
    · unfold insideCompactly
      rw [hpV', closure_ball _ hδ'0.ne', hpD]
      exact ⟨isCompact_closedBall _ _,
        (closedBall_subset_ball (h1r'.trans h2r')).trans hdiscε⟩
  have hVdB : points (around (win (ball c' δ')) w0) ⊆ g '' points (around (win (ball c δ)) z) := by
    rw [hpV', hpV]; exact (ball_subset_ball (h1r'.trans h2r').le).trans hdiscδ
  have hOdE : around (win (ball c' η')) w0 ≤ E := by
    intro y hy
    change y ∈ points _ at hy ⊢
    rw [hpO'] at hy; rw [hpE]; exact hdiscη (ball_subset_ball h2r'.le hy)
  -- the disk field
  set M : ℂ → ℝ := (refWord p I).harmonic p.q C with hM
  have hMh : Harmonic (points dWin) M := by
    rw [IGBlueprint.Lib.N21_1Pair.points_diskWin]
    exact IGBlueprint.Lib.N21_1.harmonic_harmonic _ _ _
  set τ : ℂ → ℂ := fun u => u + w0 with hτ
  have hτm : MapsTo τ (points E2) (points dWin) := by
    intro y hy
    rw [hpE2] at hy
    obtain ⟨u, hu, rfl⟩ := hy
    rw [IGBlueprint.Lib.N21_1Pair.points_diskWin]
    exact mem_ball_zero_iff.2 (hg1 u (hsmall r2 hr2e.le hu))
  set B : ℂ → ℝ := fun u => s * (β + Complex.arg ((u + w0) * Complex.exp (-(β : ℂ) * Complex.I))) with hB
  have hBg : ∀ u ∈ ball (c - z) (ε : ℝ), B (g u) = s * refArg I (u + z) := by
    intro u hu
    simp only [B, g, sub_add_cancel]
    rw [hβ _ (hmapz ε le_rfl hu)]
  have hBh : Harmonic (points E2) B := by
    intro y hy
    have hy' := hy
    rw [hpE2] at hy'
    obtain ⟨u, hu, rfl⟩ := hy'
    have huε := hsmall r2 hr2e.le hu
    have hyD : g u ∈ points DW := hpD ▸ mem_image_of_mem g huε
    have heq : B =ᶠ[𝓝 (g u)] fun v => s * refArg I (f v + z) := by
      filter_upwards [DW.isOpen.mem_nhds hyD] with v hv
      have hv' : v ∈ g '' ball (c - z) (ε : ℝ) := hpD ▸ hv
      have e : g (f v) = v := Function.invFunOn_eq hv'
      have hm : f v ∈ ball (c - z) (ε : ℝ) := Function.invFunOn_mem hv'
      calc B v = B (g (f v)) := by rw [e]
        _ = _ := hBg _ hm
    refine (InnerProductSpace.harmonicAt_congr_nhds heq).2 ?_
    have hfu : f (g u) = u := hfg u huε
    have h0 : InnerProductSpace.HarmonicAt (fun v => refArg I (v + z)) (f (g u)) := by
      rw [hfu]
      have hd : AnalyticAt ℂ (fun v => v + z) u := analyticAt_id.add analyticAt_const
      exact IGBlueprint.Lib.N4_1.harmonicAt_comp (hah _ (hBS (hmapz ε le_rfl huε))) hd
    have h4 := IGBlueprint.Lib.N4_1.harmonicAt_comp h0 (hfdiff.analyticAt (DW.isOpen.mem_nhds hyD))
    exact IGBlueprint.Lib.N21_3.harmonicAt_const_mul h4 s
  -- the ray functions of the two charts
  have hexS : ∃ F, AnnularCut.RayVersion p (win (ball c δ)) (win (ball c η)) (win (ball c ε)) z F := by
    obtain ⟨F, hF, -, hae⟩ := ray_member_of_planeGraph p.q hk (plane_graph p.q hk) c z hz h1r h2r
    exact ⟨F, hF, hae⟩
  have hexD : ∃ F, AnnularCut.RayVersion p (win (ball c' δ')) (win (ball c' η')) (win (ball c' ε')) w0 F := by
    obtain ⟨F, hF, -, hae⟩ := ray_member_of_planeGraph p.q hk (plane_graph p.q hk) c' w0 hz' h1r' h2r'
    exact ⟨F, hF, hae⟩
  set Fs := Classical.epsilon (AnnularCut.RayVersion p (win (ball c δ)) (win (ball c η)) (win (ball c ε)) z)
    with hFsd
  set Fd := Classical.epsilon (AnnularCut.RayVersion p (win (ball c' δ')) (win (ball c' η')) (win (ball c' ε')) w0)
    with hFdd
  have hFsS : AnnularCut.RayVersion p (win (ball c δ)) (win (ball c η)) (win (ball c ε)) z Fs :=
    Classical.epsilon_spec hexS
  have hFdS : AnnularCut.RayVersion p (win (ball c' δ')) (win (ball c' η')) (win (ball c' ε')) w0 Fd :=
    Classical.epsilon_spec hexD
  have h0U' : (0 : ℂ) ∈ ball (c' - w0) (ε' : ℝ) := ball_subset_ball (h1r'.trans h2r').le h0d'
  have hFd : ∀ᵐ x ∂exitJoint (.flow p.q 0 0) (fun w => chi p.q * a (f w)) (around (win (ball c' δ')) w0) DW,
      Fd (restrictField (around (win (ball c' η')) w0) x.2) = x.1.exitPath (around (win (ball c' δ')) w0) := by
    have hgood : (Seed.flow p.q 0 0).good := IGBlueprint.Lib.PlaneTurn.flow_good hk
    have hU0 : properData (around (win (ball c' ε')) w0) (fun _ => 0) := by
      rw [around_disc]; exact disc_properData h0U'
    have hVU0 : exitWindow (around (win (ball c' δ')) w0) (around (win (ball c' ε')) w0) := by
      rw [around_disc, around_disc]; exact disc_exitWindow h0d' (h1r'.trans h2r')
    have hVO : insideCompactly (around (win (ball c' δ')) w0) (around (win (ball c' η')) w0) := by
      rw [around_disc, around_disc]; exact disc_compactly _ hδ'0 h1r'
    have hOU : insideCompactly (around (win (ball c' η')) w0) (around (win (ball c' ε')) w0) := by
      rw [around_disc, around_disc]; exact disc_compactly _ (hδ'0.trans h1r') h2r'
    have hOD : insideCompactly (around (win (ball c' η')) w0) DW := by
      unfold insideCompactly
      rw [hpO', closure_ball _ (hδ'0.trans h1r').ne', hpD]
      exact ⟨isCompact_closedBall _ _, (closedBall_subset_ball h2r').trans hdiscε⟩
    exact IGBlueprint.Lib.N79_1.ray_window hgood (m' := fun w => chi p.q * a (f w)) hU0 hDp hVU0 hVO hOU hOD
      (fun A hA hVA => ((IGBlueprint.n22_1 _ _ _ hgood hU0).1 _ hVU0 |>.2.2 A hA hVA).2
        (plane_graph p.q hk)) hFdS.1 hFdS.2
  -- the transport
  have hε0 : (0 : ℝ) < ε := hδ0.trans (h1r.trans h2r)
  have haff : ∀ (a : ℂ) (r : ℝ), 0 < r → BijOn (fun w => a + (r : ℂ) * w) IGBlueprint.D (ball a r) := by
    intro a r hr
    have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have hn : ∀ w : ℂ, ‖(r : ℂ) * w‖ = r * ‖w‖ := fun w => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    refine ⟨fun w hw => ?_, fun u _ v _ e => mul_left_cancel₀ hr' (add_left_cancel e), fun y hy => ?_⟩
    · have h4 : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, hn]
      exact mul_lt_of_lt_one_right hr h4
    · have h4 : (r : ℂ) * ((y - a) / r) = y - a := mul_div_cancel₀ _ hr'
      refine ⟨(y - a) / r, mem_ball_zero_iff.2 ?_, by simp [h4]⟩
      have h5 := hn ((y - a) / r)
      rw [h4, ← dist_eq_norm] at h5
      have h6 := mem_ball.1 hy
      rw [h5] at h6
      exact (mul_lt_iff_lt_one_right hr).1 h6
  have haffd : ∀ (a : ℂ) (r : ℝ), DifferentiableOn ℂ (fun w => a + (r : ℂ) * w) IGBlueprint.D :=
    fun a r => ((differentiable_id.const_mul _).const_add _).differentiableOn
  have hsD : scDomain DW := IGBlueprint.Lib.N27_1.Q025.Items.Transfer.scDomain_of_disk (fun w => g ((c - z) + (ε : ℂ) * w))
    (hpD ▸ hgi.bijOn_image.comp (haff _ _ hε0)) (hgd.comp (haffd _ _) (haff _ _ hε0).mapsTo)
  have hsU : scDomain (around (win (ball c ε)) z) := IGBlueprint.Lib.N27_1.Q025.Items.Transfer.scDomain_of_disk
    (fun w => (c - z) + (ε : ℂ) * w) (hpU ▸ haff _ _ hε0) (haffd _ _)
  have hcore := IGBlueprint.Lib.N79_1.ray_transport_core (k := p.q) hk (V := around (win (ball c δ)) z)
    (U := around (win (ball c ε)) z) (D := DW) (O := around (win (ball c η)) z)
    (Od := around (win (ball c' η')) w0) (Vd := around (win (ball c' δ')) w0) (E := E) (E'' := E1) (E' := E2)
    (N := dWin) (f := f) (g := g) (a := a) (M := M) (β := B) (τ := τ)
    hsD hsU
    hf0 hfdiff hgdU hbij hinv hLift hDp hUp hV hO hEO hVd hVdB hOdE
    (hcomp η r1 hη0 hr1a (hr12.trans hr2e).le) (hcomp r1 r2 (hη0.trans hr1a) hr12 hr2e.le) hED hne
    (hZB E2 (hpE2.le.trans (image_mono (hsmall r2 hr2e.le)))) IGBlueprint.Lib.N21_1Pair.diskWin_admissible hMh
    (differentiableOn_id.add_const w0) (fun u _ v _ e => add_right_cancel e) hτm hBh
    (Fs := Fs) (Fd := Fd) hFsS.2 hFd
  filter_upwards [hcore] with φ hφ h hh
  obtain ⟨R, hRc, hRm, hRs, σ, hσ, hRd⟩ := hφ
  have hwin : collar I x' ≤ I.window := (collar_equivalent p I hp hI hs ht x' hx).2.1
  obtain ⟨hcd, hci, hcm, hcc⟩ := ref_chart p I hp hI hs ht x' hx
  -- the chart of the strip takes the small disc into the collar
  have hLC : MapsTo L (ball c ε) (points (collar I x')) := by
    have hopen : IsOpen (L '' ball c ε) :=
      isOpen_image_univalent isOpen_ball (hLd.mono hBS) hLiB isOpen_ball Subset.rfl
    have hsub : L '' ball c ε ⊆ pt ⁻¹' (I.logPoint '' {z : ℂ | z.re ∈ Ioo 0 x'}) := by
      rintro _ ⟨u, hu, rfl⟩
      exact ⟨u, hBx u hu, (hLpt u (hBS hu)).symm⟩
    intro u hu
    exact interior_maximal hsub hopen (mem_image_of_mem L hu)
  have hmO : MapsTo (fun u => u + z) (points (around (win (ball c η)) z)) (ball c ε) := by
    rw [hpO]; exact hmapz η h2r.le
  -- the field of the strip, moved to `z`, is the field of the disk read in the coordinate of `g`
  have hx1 : moveField (around (win (ball c η)) z) z (AnnularCut.pathAngle p false * chi p.q)
      (I.angularField p h (win (ball c η))) =
      coordField (around (win (ball c η)) z) g a (chi p.q) (pullAdd E τ B φ) := by
    have h00 : AnnularCut.pathAngle p false * chi p.q = 0 := by simp [AnnularCut.pathAngle]
    rw [h00]
    have hpO0 : points (win (ball c (η : ℝ))) = ball c η := points_disc _ _
    have hηS : ball c (η : ℝ) ⊆ ball c ε := ball_subset_ball h2r.le
    obtain ⟨⟨hζd, -, -⟩, -, -, hτl, -, -, -⟩ := cut_lift hI
    set g1 : ℂ → ℝ := fun w => -AnnularCut.γ p * (I.diskLift w).im - chi p.q * I.diskTurn w with hg1d
    have hg1c : ContinuousOn g1 (strip I.modulus) :=
      (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn hζd.continuousOn)).sub
        (continuousOn_const.mul hτl.1)
    have hLd0 : DifferentiableOn ℂ L (points (win (ball c (η : ℝ)))) := by
      rw [hpO0]; exact hLd.mono (hηS.trans hBS)
    have hLi0 : InjOn L (points (win (ball c (η : ℝ)))) := by rw [hpO0]; exact hLiB.mono hηS
    have hLm0 : MapsTo L (points (win (ball c (η : ℝ)))) (points I.window) := by
      intro u hu
      rw [hpO0] at hu
      exact hwin (hLC (hηS hu))
    have hsh : DifferentiableOn ℂ (fun u => u + z) (points (around (win (ball c η)) z)) :=
      (differentiable_id.add_const z).differentiableOn
    have hshi : InjOn (fun u => u + z) (points (around (win (ball c η)) z)) := fun u _ v _ e =>
      add_right_cancel e
    have hshm : MapsTo (fun u => u + z) (points (around (win (ball c η)) z)) (points (win (ball c (η : ℝ)))) := by
      intro u hu
      rw [hpO] at hu; rw [hpO0]; exact (hadd c z u _).1 hu
    have hmS : MapsTo (fun u => u + z) (points (around (win (ball c η)) z)) (strip I.modulus) :=
      fun u hu => hBS (hmO hu)
    have hLsd : DifferentiableOn ℂ (L ∘ fun u => u + z) (points (around (win (ball c η)) z)) :=
      hLd0.comp hsh hshm
    have hLsi : InjOn (L ∘ fun u => u + z) (points (around (win (ball c η)) z)) := hLi0.comp hshi hshm
    have hLsm : MapsTo (L ∘ fun u => u + z) (points (around (win (ball c η)) z)) (points (collar I x')) :=
      fun u hu => hLC (hmO hu)
    have hg2 : ContinuousOn (fun y => g1 (y + z) + 0) (points (around (win (ball c η)) z)) :=
      (hg1c.comp (continuous_add_const z).continuousOn hmS).add continuousOn_const
    have hx0 : moveField (around (win (ball c η)) z) z 0 (I.angularField p h (win (ball c η))) =
        pullAdd (around (win (ball c η)) z) (diskPoint I ∘ (L ∘ fun u => u + z))
          (fun y => diskShift p I ((L ∘ fun u => u + z) y) + (g1 (y + z) + 0)) φ := by
      have e1 : I.angularField p h (win (ball c η)) = pullAdd (win (ball c (η : ℝ))) L g1 h := rfl
      unfold moveField
      rw [e1, IGBlueprint.Lib.N4_6FieldCompose.pullAdd_comp (f := L) (g := fun w => w + z) (a := g1)
          (b := fun _ => (0 : ℝ)) hLd0 hLi0 hLm0 (hg1c.mono (by rw [hpO0]; exact hηS.trans hBS)) hsh hshi hshm
          continuousOn_const,
        ← IGBlueprint.Lib.N27_5.pullAdd_restrict_left hwin hLsd hLsi hLsm hg2 h, hh]
      unfold toCollar
      exact IGBlueprint.Lib.N4_6FieldCompose.pullAdd_comp hcd hci hcm hcc hLsd hLsi hLsm hg2 φ
    have hBc : ContinuousOn B (points E2) := fun y hy => (hBh y hy).1.continuousAt.continuousWithinAt
    have hgm2 : MapsTo g (points (around (win (ball c η)) z)) (points E) := by
      intro u hu
      rw [hpO] at hu; rw [hpE]
      exact ⟨u, hu, rfl⟩
    have hac : ContinuousOn (fun y => -chi p.q * a y) (points (around (win (ball c η)) z)) :=
      continuousOn_const.mul (hLift.1.mono hO)
    rw [hx0]
    unfold coordField
    rw [IGBlueprint.Lib.N4_6FieldCompose.pullAdd_comp (f := τ) (g := g) (a := B)
        (differentiableOn_id.add_const w0) (fun u _ v _ e => add_right_cancel e) (hτm.mono_left hEE) (hBc.mono hEE)
        (hgdU.mono hO) (hgi.mono (hpO ▸ ball_subset_ball h2r.le)) hgm2 hac φ]
    -- the two pull-backs of the disk field agree on the window
    have hlp : ∀ (w : ℂ) (j : ℤ), I.logPoint (w + (j * (2 * π) : ℝ) * Complex.I) = I.logPoint w := by
      intro w j
      unfold AnnularCut.logPoint
      rw [show w + (j * (2 * π) : ℝ) * Complex.I - (I.modulus : ℂ) =
          (w - (I.modulus : ℂ)) + j * (2 * π * Complex.I) by push_cast; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hsp : ∀ u ∈ strip I.modulus, ∃ j : ℤ, stripPoint I (L u) = u + (j * (2 * π) : ℝ) * Complex.I := by
      intro u hu
      have hex : ∃ w : ℂ, w.re ∈ Ioo 0 I.modulus ∧ w.im ∈ Ico 0 fullTurn ∧ I.logPoint w = pt (L u) := by
        set n := ⌊u.im / (2 * π)⌋ with hn
        set w := u + ((-n : ℤ) * (2 * π) : ℝ) * Complex.I with hw
        have hwre : w.re = u.re := by simp [hw]
        have hwim : w.im = u.im - n * (2 * π) := by
          simp [hw]; ring
        refine ⟨w, hwre ▸ hu, ?_, ?_⟩
        · rw [hwim]
          show _ ∈ Ico 0 (2 * π)
          have h4 := Real.two_pi_pos
          have h5 := Int.floor_le (u.im / (2 * π))
          have h6 := Int.lt_floor_add_one (u.im / (2 * π))
          rw [← hn, le_div_iff₀ h4] at h5
          rw [← hn, div_lt_iff₀ h4] at h6
          exact ⟨by linarith, by linarith⟩
        · rw [hw, hlp]
          exact (hLpt u hu).symm
      have h4 : (stripPoint I (L u)).re ∈ Ioo 0 I.modulus ∧ (stripPoint I (L u)).im ∈ Ico 0 fullTurn ∧
          I.logPoint (stripPoint I (L u)) = pt (L u) := Classical.epsilon_spec hex
      have h5 : L (stripPoint I (L u)) = L u := by
        change value (I.logPoint (stripPoint I (L u))) = L u
        rw [h4.2.2]
        rfl
      have h6 := h4.1
      generalize stripPoint I (L u) = W at h5 h6 ⊢
      obtain ⟨j, hj⟩ := hLinj W h6 u hu h5
      refine ⟨-j, ?_⟩
      rw [hj]; push_cast; ring
    refine IGBlueprint.Lib.N4_6FieldRead.pullAdd_congr_on _ (fun y hy => ?_) (fun y hy => ?_)
    · have huS : y + z ∈ strip I.modulus := hmS hy
      obtain ⟨j, hj⟩ := hsp _ huS
      change G (stripPoint I (L (y + z))) = g y + w0
      rw [hj]
      simp only [g, sub_add_cancel]
      change value ((refRay I).j I.time (I.logPoint (y + z + (j * (2 * π) : ℝ) * Complex.I))) = _
      rw [hlp]
      rfl
    · have huS : y + z ∈ strip I.modulus := hmS hy
      have huB : y ∈ ball (c - z) (ε : ℝ) := by
        rw [hpO] at hy; exact ball_subset_ball h2r.le hy
      obtain ⟨j, hj⟩ := hsp _ huS
      have h4 := shift_periodic p I hp hI ht _ huS j
      simp only at h4
      change diskShift p I (L (y + z)) + (g1 (y + z) + 0) = B (g y) + -chi p.q * a y
      unfold diskShift
      rw [hj, h4, hBg y huB]
      simp only [g1, a, s]
      ring
  -- the disk field, moved to `w0`
  have hx2 : moveField (around (win (ball c' η')) w0) w0 0 (diskAngular s β (win (ball c' η')) φ) =
      restrictField (around (win (ball c' η')) w0) (pullAdd E τ B φ) := by
    set α' : ℂ → ℝ := fun ζ => s * (β + Complex.arg (ζ * Complex.exp (-(β : ℂ) * Complex.I))) with hα'
    have hpO0 : points (win (ball c' (η' : ℝ))) = ball c' η' := points_disc _ _
    have hm2 : ∀ y ∈ ball (c' - w0) (η' : ℝ), y ∈ points E2 := fun y hy => by
      rw [hpE2]
      exact image_mono (ball_subset_ball (hr1a.trans hr12).le) (hdiscη (ball_subset_ball h2r'.le hy))
    have hBc : ContinuousOn B (points E2) := fun y hy => (hBh y hy).1.continuousAt.continuousWithinAt
    have hm1 : MapsTo (fun ζ => ζ - w0) (ball c' (η' : ℝ)) (ball (c' - w0) η') := fun ζ hζ =>
      (hadd c' w0 _ _).2 (by rwa [sub_add_cancel])
    have hαc : ContinuousOn α' (ball c' (η' : ℝ)) := by
      refine (hBc.comp (continuous_sub_right w0).continuousOn fun ζ hζ => hm2 _ (hm1 hζ)).congr fun ζ _ => ?_
      simp only [α', B, Function.comp, sub_add_cancel]
    have hdisk : MapsTo id (points (win (ball c' (η' : ℝ)))) (points dWin) := by
      intro ζ hζ
      rw [hpO0] at hζ
      rw [IGBlueprint.Lib.N21_1Pair.points_diskWin]
      have h4 := hτm (hm2 _ (hm1 hζ))
      rw [IGBlueprint.Lib.N21_1Pair.points_diskWin] at h4
      simpa only [τ, sub_add_cancel, id] using h4
    have hm3 : MapsTo (fun w => w + w0) (points (around (win (ball c' η')) w0))
        (points (win (ball c' (η' : ℝ)))) := by
      intro y hy
      rw [hpO'] at hy; rw [hpO0]; exact (hadd c' w0 _ _).1 hy
    have hOE : around (win (ball c' η')) w0 ≤ E := hOdE
    have hOE2 : around (win (ball c' η')) w0 ≤ E2 := by
      intro y hy
      change y ∈ points _ at hy ⊢
      rw [hpO'] at hy; exact hm2 y hy
    unfold moveField diskAngular
    rw [IGBlueprint.Lib.N4_6FieldCompose.pullAdd_comp (f := id) (g := fun w => w + w0) (a := α')
        (b := fun _ => (0 : ℝ)) differentiableOn_id (injOn_id _) hdisk (by rw [hpO0]; exact hαc)
        (differentiable_id.add_const w0).differentiableOn (fun u _ v _ e => add_right_cancel e) hm3
        continuousOn_const,
      ← IGBlueprint.Lib.N21_2.pullAdd_id_restrict hOE,
      IGBlueprint.Lib.N4_6FieldCompose.pullAdd_comp (f := τ) (g := id) (a := B) (b := fun _ => (0 : ℝ))
        (differentiableOn_id.add_const w0) (fun u _ v _ e => add_right_cancel e) (hτm.mono_left hEE) (hBc.mono hEE)
        differentiableOn_id (injOn_id _) hOE continuousOn_const]
    refine IGBlueprint.Lib.N4_6FieldRead.pullAdd_congr_on _ (fun y _ => rfl) (fun y _ => ?_)
    simp only [α', B, id]
  have hRm' : MapsTo (fun u => R u + z) unitInterval (closedBall c (δ : ℝ)) := by
    intro u hu
    have h := hRm hu
    rw [hpV, closure_ball _ hδ0.ne', mem_closedBall, dist_eq_norm, sub_sub_eq_add_sub] at h
    rwa [mem_closedBall, dist_eq_norm]
  refine ⟨fun u => R u + z, hRc.add continuousOn_const, fun u hu =>
    closedBall_subset_closedBall (h1r.trans h2r).le (hRm' hu), ?_, σ, hσ, ?_⟩
  · change (Fs (moveField (around (win (ball c η)) z) z (AnnularCut.pathAngle p false * chi p.q)
      (I.angularField p h (win (ball c η))))).map (translate z) = _
    rw [hx1, hRs]
    exact IGBlueprint.Lib.N79_1.map_ofFun_pt hRc (mapsTo_univ R unitInterval)
      (continuous_add_const z).continuousOn
  · change (Fd (moveField (around (win (ball c' η')) w0) w0 0
      (diskAngular s β (win (ball c' η')) φ))).map (translate w0) = _
    rw [hx2, hRd]
    have hmul : MapsTo (fun u : ℝ => σ * u) unitInterval unitInterval := fun u hu =>
      ⟨mul_nonneg hσ.1.le hu.1, mul_le_one₀ hσ.2 hu.1 hu.2⟩
    have hgR : ContinuousOn (fun u => g (R (σ * u))) unitInterval := by
      have hRB : MapsTo R unitInterval (ball (c - z) (ε : ℝ)) := by
        intro u hu
        have h := hRm hu
        rw [hpV, closure_ball _ hδ0.ne'] at h
        exact closedBall_subset_ball (h1r.trans h2r) h
      exact (hgd.continuousOn.comp hRc hRB).comp (continuous_const_mul σ).continuousOn hmul
    refine (IGBlueprint.Lib.N79_1.map_ofFun_pt (f := fun w => w + w0) hgR (mapsTo_univ _ unitInterval)
      (continuous_add_const w0).continuousOn).trans ?_
    exact congrArg Curve.ofFun (funext fun u => by simp only [g, sub_add_cancel])

end RayMembers

set_option maxHeartbeats 1000000 in
/-- in the coupling of 21.1 the line follows the rays and edge lines of the field -/
/- the interior clause: equal-angle lines merge (paper route in q-lines.md, MERGE) -/
theorem follows_inside_gen (p : PairParameters) (I : AnnularCut) (hp : p.good) (hI : I.marked)
    (hs : I.separated) (ht : TipRead I) (x : ℝ) (hx : x ∈ Ioo 0 I.modulus) (C : ℝ) (P : Measure DiskPair)
    (hcp : P.map Prod.snd = gffLaw dWin ((refWord p I).harmonic p.q C))
    (hDF : ∀ Ω : Set ℂ, IsOpen Ω → Ω ⊆ D \ {0} → ∀ Z : ℕ → ℂ, Ω ⊆ closure (range Z ∩ Ω) →
      ∀ᵐ y ∂P, DiskFollowed p ((refWord p I).strength p.q) Ω Z y.1 y.2) :
    ∀ᵐ y ∂P, ∀ A : Curve, RefPath I x y.1 A → ∀ h : Fld I.window,
      restrictField (collar I (mid I x)) h = toCollar p I (mid I x) y.2 → ∀ t ∈ Ioo (0 : ℝ) 1, A.run t ∈ I.strip →
      ∃ (c z : ℂ) (δ η ε : ℚ) (a b : ℝ), ratPoint c ∧ ratPoint z ∧ δ < η ∧ η < ε ∧ 2*(ε : ℝ) < π ∧
        z ∈ points (win (Metric.ball c δ)) ∧ onSphere (win (Metric.ball c ε)) ⊆ I.strip ∧ 0 < a ∧ a < t ∧ t < b ∧
        b < 1 ∧ (A.part a b).subarc (I.localRay p false (win (Metric.ball c δ)) (win (Metric.ball c η))
          (win (Metric.ball c ε)) z h) := by
  set G : ℂ → ℂ := stubMap I with hGd
  have hS : I.openStrip = {w : ℂ | w.re ∈ Ioo 0 I.modulus} := rfl
  have hSo : IsOpen I.openStrip := hS ▸ (isOpen_Ioo.preimage Complex.continuous_re)
  obtain ⟨hd, h1, -, hinj, -, -, -, harg, hargOf⟩ := ref_read I hI ht
  have hmid : x < mid I x ∧ mid I x < I.modulus := by
    obtain ⟨-, hx2⟩ := hx
    unfold mid; constructor <;> linarith
  -- the map is injective on small discs
  have hGi : ∀ (c : ℂ) (ε : ℝ), ε < π → Metric.closedBall c ε ⊆ I.openStrip → InjOn G (Metric.closedBall c ε) := by
    intro c ε hε hsub w hw w' hw' e
    obtain ⟨j, hj⟩ := hinj w (hsub hw) w' (hsub hw') e
    have h2 : |w'.im - w.im| ≤ 2 * ε := by
      have a1 := (Complex.abs_im_le_norm (w - c)).trans (mem_closedBall_iff_norm.1 hw)
      have a2 := (Complex.abs_im_le_norm (w' - c)).trans (mem_closedBall_iff_norm.1 hw')
      rw [Complex.sub_im] at a1 a2
      rw [abs_le] at a1 a2 ⊢
      constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
    have h3 : w'.im - w.im = j * (2 * π) := by rw [hj]; simp
    have hj0 : j = 0 := by
      rw [h3, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * π)] at h2
      have h4 : |(j : ℝ)| < 1 := by
        have h2π : (0 : ℝ) < 2 * π := by positivity
        nlinarith
      have h5 : |j| < 1 := by exact_mod_cast h4
      exact Int.abs_lt_one_iff.1 h5
    rw [hj, hj0]; simp
  -- the countably many discs
  let cc : ℚ × ℚ → ℂ := fun c => (c.1 : ℂ) + (c.2 : ℂ) * Complex.I
  have hrat : ∀ c, ratPoint (cc c) := fun c => ⟨c.1, c.2, rfl⟩
  let Good : ℚ × ℚ → ℚ → ℚ → ℚ → Prop := fun c δ η ε => 0 < δ ∧ δ < η ∧ η < ε ∧ (ε : ℝ) < π ∧
    Metric.closedBall (cc c) ε ⊆ {u : ℂ | u.re ∈ Ioo 0 (mid I x)}
  have hsub : ∀ c (ε : ℚ), Metric.closedBall (cc c) ε ⊆ {u : ℂ | u.re ∈ Ioo 0 (mid I x)} →
      Metric.closedBall (cc c) ε ⊆ I.openStrip := fun c ε h u hu => ⟨(h hu).1, (h hu).2.trans hmid.2⟩
  have hq : ∀ (c : ℚ × ℚ) (δ : ℚ), 0 < δ → ∃ q : ℕ → ℂ, range q = Metric.ball (cc c) δ ∩ {z | ratPoint z} := by
    intro c δ hδ
    have hc : (Metric.ball (cc c) δ ∩ {z | ratPoint z}).Countable := by
      refine ((countable_range cc).mono fun z hz => ?_).mono inter_subset_right
      obtain ⟨a, b, e⟩ := hz
      exact ⟨(a, b), e.symm⟩
    have hne : (Metric.ball (cc c) δ ∩ {z | ratPoint z}).Nonempty :=
      ⟨cc c, Metric.mem_ball_self (by exact_mod_cast hδ), hrat c⟩
    obtain ⟨q, hq⟩ := hc.exists_eq_range hne
    exact ⟨q, hq.symm⟩
  choose! q hqr using hq
  have hopen : ∀ c (δ η ε : ℚ), Good c δ η ε → IsOpen (G '' Metric.ball (cc c) δ) := by
    intro c δ η ε hg
    obtain ⟨hδ, hδη, hηε, hεπ, hU⟩ := hg
    have hδε : (δ : ℝ) ≤ ε := by exact_mod_cast (hδη.trans hηε).le
    have hBS : Metric.ball (cc c) δ ⊆ I.openStrip := fun u hu =>
      hsub c ε hU (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hδε) hu)
    have han : AnalyticOnNhd ℂ G (Metric.ball (cc c) δ) := (hd.analyticOnNhd hSo).mono hBS
    rcases han.is_constant_or_isOpen (convex_ball _ _).isPreconnected with ⟨w, hw⟩ | ho
    · exfalso
      have hδ' : (0 : ℝ) < δ := by exact_mod_cast hδ
      have h0 : cc c ∈ Metric.ball (cc c) δ := Metric.mem_ball_self hδ'
      have h2 : cc c + ((δ / 2 : ℝ) : ℂ) ∈ Metric.ball (cc c) δ := by
        rw [mem_ball_iff_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        linarith
      have hsm : Metric.ball (cc c) δ ⊆ Metric.closedBall (cc c) ε :=
        Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hδε)
      have e := hGi (cc c) ε hεπ (hsub c ε hU) (hsm h2) (hsm h0) ((hw _ h2).trans (hw _ h0).symm)
      have e2 : ((δ / 2 : ℝ) : ℂ) = 0 := by simpa using e
      have e3 : (δ : ℝ) / 2 = 0 := by exact_mod_cast e2
      linarith
    · exact ho _ Subset.rfl Metric.isOpen_ball
  set s : ℝ := (refWord p I).strength p.q with hs'
  have hsnd : ∀ {Q : DiskField → Prop}, (∀ᵐ φ ∂gffLaw dWin ((refWord p I).harmonic p.q C), Q φ) →
      ∀ᵐ y ∂P, Q y.2 := by
    intro Q h
    rw [← hcp] at h
    exact ae_of_ae_map measurable_snd.aemeasurable h
  have hA : ∀ᵐ y ∂P, ∀ c δ η ε, Good c δ η ε →
      DiskFollowed p s (G '' Metric.ball (cc c) δ) (fun n => G (q c δ n)) y.1 y.2 ∧
      ∀ (n : ℕ) (c' : ℚ × ℚ) (δ' η' ε' β : ℚ), δ' < η' → η' < ε' → G (q c δ n) ∈ Metric.ball (cc c') δ' →
        Metric.ball (cc c') ε' ⊆ G '' Metric.ball (cc c) δ →
        (∀ u ∈ Metric.ball (cc c) ε, refArg I u = (β : ℝ) + Complex.arg (G u * Complex.exp (-((β : ℝ) : ℂ) * Complex.I))) →
        ∀ h : Fld I.window, restrictField (collar I (mid I x)) h = toCollar p I (mid I x) y.2 →
          ∃ R : ℝ → ℂ, ContinuousOn R unitInterval ∧
            MapsTo R unitInterval (Metric.closedBall (cc c) ε) ∧
            I.localRay p false (win (Metric.ball (cc c) δ)) (win (Metric.ball (cc c) η)) (win (Metric.ball (cc c) ε))
              (q c δ n) h = (Curve.ofFun fun u => pt (R u)) ∧
            ∃ σ ∈ Ioc (0 : ℝ) 1, diskRay p s β (win (Metric.ball (cc c') δ')) (win (Metric.ball (cc c') η'))
              (win (Metric.ball (cc c') ε')) (G (q c δ n)) y.2 = Curve.ofFun fun u => pt (G (R (σ * u))) := by
    refine ae_all_iff.2 fun c => ae_all_iff.2 fun δ => ae_all_iff.2 fun η => ae_all_iff.2 fun ε => ?_
    by_cases hg : Good c δ η ε
    swap
    · exact Eventually.of_forall fun y h => absurd h hg
    have hg' := hg
    obtain ⟨hδ, hδη, hηε, hεπ, hU⟩ := hg'
    have hδε : (δ : ℝ) ≤ ε := by exact_mod_cast (hδη.trans hηε).le
    have hBS : Metric.ball (cc c) δ ⊆ I.openStrip := fun u hu =>
      hsub c ε hU (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hδε) hu)
    have hqm : ∀ n, q c δ n ∈ Metric.ball (cc c) δ ∧ ratPoint (q c δ n) := fun n =>
      (hqr c δ hδ).subset (mem_range_self n)
    have hΩD : G '' Metric.ball (cc c) δ ⊆ D \ {0} := by
      rintro _ ⟨u, hu, rfl⟩
      refine ⟨?_, ?_⟩
      · simpa [D] using h1 u (hBS hu)
      · simpa using (hargOf u (hBS hu)).1
    have hZ : G '' Metric.ball (cc c) δ ⊆ closure (range (fun n => G (q c δ n)) ∩ G '' Metric.ball (cc c) δ) := by
      have e : range (fun n => G (q c δ n)) = G '' (Metric.ball (cc c) δ ∩ {z | ratPoint z}) := by
        rw [← hqr c δ hδ, ← range_comp]; rfl
      rw [e, inter_eq_left.2 (image_mono inter_subset_left)]
      have hdense : Metric.ball (cc c) δ ⊆ closure (Metric.ball (cc c) δ ∩ {z | ratPoint z}) := by
        refine Dense.open_subset_closure_inter ?_ Metric.isOpen_ball
        have hD : DenseRange cc := by
          have h1 : DenseRange fun c : ℚ × ℚ => ((c.1 : ℝ), (c.2 : ℝ)) :=
            Rat.denseRange_cast.prodMap Rat.denseRange_cast
          have h2 := Complex.equivRealProdCLM.symm.toHomeomorph.surjective.denseRange.comp h1
            Complex.equivRealProdCLM.symm.continuous
          refine h2.mono ?_
          rintro _ ⟨c, rfl⟩
          exact ⟨c, Complex.ext (by simp [cc]) (by simp [cc])⟩
        exact hD.mono fun z hz => by obtain ⟨c, rfl⟩ := hz; exact hrat c
      rintro _ ⟨u, hu, rfl⟩
      have hGc : ContinuousOn G (Metric.ball (cc c) δ) := hd.continuousOn.mono hBS
      exact ((hGc u hu).mono inter_subset_left).mem_closure_image (hdense hu)
    have hD := hDF _ (hopen c δ η ε hg) hΩD _ hZ
    have hT : ∀ᵐ y ∂P, ∀ (n : ℕ) (c' : ℚ × ℚ) (δ' η' ε' β : ℚ), δ' < η' → η' < ε' →
        G (q c δ n) ∈ Metric.ball (cc c') δ' → Metric.ball (cc c') ε' ⊆ G '' Metric.ball (cc c) δ →
        (∀ u ∈ Metric.ball (cc c) ε, refArg I u = (β : ℝ) + Complex.arg (G u * Complex.exp (-((β : ℝ) : ℂ) * Complex.I))) →
        ∀ h : Fld I.window, restrictField (collar I (mid I x)) h = toCollar p I (mid I x) y.2 →
          ∃ R : ℝ → ℂ, ContinuousOn R unitInterval ∧
            MapsTo R unitInterval (Metric.closedBall (cc c) ε) ∧
            I.localRay p false (win (Metric.ball (cc c) δ)) (win (Metric.ball (cc c) η)) (win (Metric.ball (cc c) ε))
              (q c δ n) h = (Curve.ofFun fun u => pt (R u)) ∧
            ∃ σ ∈ Ioc (0 : ℝ) 1, diskRay p s β (win (Metric.ball (cc c') δ')) (win (Metric.ball (cc c') η'))
              (win (Metric.ball (cc c') ε')) (G (q c δ n)) y.2 = Curve.ofFun fun u => pt (G (R (σ * u))) := by
      refine ae_all_iff.2 fun n => ae_all_iff.2 fun c' => ae_all_iff.2 fun δ' => ae_all_iff.2 fun η' =>
        ae_all_iff.2 fun ε' => ae_all_iff.2 fun β => ?_
      by_cases hc : δ' < η' ∧ η' < ε' ∧ G (q c δ n) ∈ Metric.ball (cc c') δ' ∧
          Metric.ball (cc c') ε' ⊆ G '' Metric.ball (cc c) δ ∧
          (∀ u ∈ Metric.ball (cc c) ε, refArg I u = (β : ℝ) + Complex.arg (G u * Complex.exp (-((β : ℝ) : ℂ) * Complex.I)))
      swap
      · exact Eventually.of_forall fun y a1 a2 a3 a4 a5 => absurd ⟨a1, a2, a3, a4, a5⟩ hc
      obtain ⟨a1, a2, a3, a4, a5⟩ := hc
      have h := ray_transport p I hp hI hs ht (mid I x) ⟨hx.1.trans hmid.1, hmid.2⟩ (cc c) (q c δ n) (cc c')
        δ η ε δ' η' ε' β C hδη hηε hεπ (hqm n).1 hU a1 a2 a3 a4 a5
      exact (hsnd h).mono fun y hy _ _ _ _ _ => hy
    exact (hD.and hT).mono fun y hy _ => hy
  filter_upwards [hA] with y hy A hRL h hh t htt htA
  obtain ⟨τ, hτ, Pt, hPc, hPi, hPu, -, hcov, hAe⟩ := hRL
  have hτ' : (0 : ℝ) < τ := by exact_mod_cast hτ
  have hmulτ : ∀ v ∈ unitInterval, v.toNNReal * τ ≤ τ := fun v hv =>
    mul_le_of_le_one_left zero_le (Real.toNNReal_le_one.2 hv.2)
  set P : ℝ → ℂ := fun v => Pt (v.toNNReal * τ) with hP
  have hPcI : ContinuousOn P unitInterval :=
    hPc.comp (continuous_real_toNNReal.mul continuous_const).continuousOn fun v hv => ⟨zero_le, hmulτ v hv⟩
  have hPiI : InjOn P unitInterval := by
    intro v hv w hw e
    have h2 := mul_right_cancel₀ hτ.ne' (hPi ⟨zero_le, hmulτ v hv⟩ ⟨zero_le, hmulτ w hw⟩ e)
    have h3 := congrArg (fun u : ℝ≥0 => (u : ℝ)) h2
    simpa [Real.coe_toNNReal _ hv.1, Real.coe_toNNReal _ hw.1] using h3
  have hptc : Continuous pt := OnePoint.continuous_coe
  have hPs : ContinuousOn (fun v => pt (P v)) unitInterval := hptc.comp_continuousOn hPcI
  have hPsi : InjOn (fun v => pt (P v)) unitInterval := fun v hv w hw e => hPiI hv hw (OnePoint.coe_injective e)
  obtain ⟨φ, hφ⟩ := IGBlueprint.Lib.N27_5.run_param hPs hPsi
  have htI : t ∈ unitInterval := ⟨htt.1.le, htt.2.le⟩
  set s0 : ℝ := (φ ⟨t, htI⟩ : ℝ) with hs0
  have hφ0 : (φ 0 : ℝ) = 0 := IGBlueprint.Lib.N46_1.iso_zero φ
  have hφ1 : (φ 1 : ℝ) = 1 := IGBlueprint.Lib.N46_1.iso_one φ
  have hs00 : 0 < s0 := by
    have h2 : φ 0 < φ ⟨t, htI⟩ := φ.strictMono (show (0 : ℝ) < t from htt.1)
    have h3 : (φ 0 : ℝ) < s0 := h2
    rwa [hφ0] at h3
  have hs01 : s0 < 1 := by
    have h2 : φ ⟨t, htI⟩ < φ 1 := φ.strictMono (show t < (1 : ℝ) from htt.2)
    have h3 : s0 < (φ 1 : ℝ) := h2
    rwa [hφ1] at h3
  set u0 : ℝ := s0 * τ with hu0
  have hu00 : 0 < u0 := mul_pos hs00 hτ'
  have hu0τ : u0 < τ := by
    have := mul_lt_mul_of_pos_right hs01 hτ'
    simpa [hu0] using this
  have hu0n : u0.toNNReal = s0.toNNReal * τ := by
    rw [hu0, Real.toNNReal_mul hs00.le, Real.toNNReal_coe]
  set w0 : ℂ := Pt u0.toNNReal with hw0
  have hrun : A.run t = pt w0 := by
    rw [hAe, hw0, hu0n]
    exact hφ ⟨t, htI⟩
  have hu0le : u0.toNNReal ≤ τ := Real.toNNReal_le_iff_le_coe.2 hu0τ.le
  have hw0S : w0 ∈ I.openStrip := by
    rw [hrun] at htA
    obtain ⟨z, hz, e⟩ := htA
    have e' : z = w0 := OnePoint.coe_injective e
    exact e' ▸ hz
  obtain ⟨hw0re, hw0f⟩ := hPu _ hu0le
  obtain ⟨-, hw0G, hw0a⟩ := hw0f hw0S.1
  -- a small rational disc around the point
  have hρ : ∃ ρ > 0, ρ ≤ π ∧ ∀ u : ℂ, ‖u - w0‖ < ρ →
      (u.re ∈ Ioo 0 (mid I x)) ∧ |refArg I u - refArg I w0| < π / 4 := by
    have hw0m : w0.re ∈ Ioo 0 (mid I x) := ⟨hw0S.1, hw0re.2.trans_lt hmid.1⟩
    have h2 : ∀ᶠ u in 𝓝 w0, u.re ∈ Ioo 0 (mid I x) :=
      Complex.continuous_re.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds hw0m)
    have h3 : ∀ᶠ u in 𝓝 w0, |refArg I u - refArg I w0| < π / 4 := by
      have := Metric.tendsto_nhds.1 (harg.continuousAt (hSo.mem_nhds hw0S)).tendsto (π / 4) (by positivity)
      simpa [Real.dist_eq] using this
    obtain ⟨ρ, hρ, hρs⟩ := Metric.eventually_nhds_iff.1 (h2.and h3)
    refine ⟨min ρ π, lt_min hρ Real.pi_pos, min_le_right _ _, fun u hu => ?_⟩
    exact hρs (by rw [dist_eq_norm]; exact hu.trans_le (min_le_left _ _))
  obtain ⟨ρ, hρ0, hρπ, hρs⟩ := hρ
  obtain ⟨c1, c1l, c1u⟩ := exists_rat_btwn (show w0.re - ρ / 16 < w0.re + ρ / 16 by linarith)
  obtain ⟨c2, c2l, c2u⟩ := exists_rat_btwn (show w0.im - ρ / 16 < w0.im + ρ / 16 by linarith)
  obtain ⟨δ, δl, δu⟩ := exists_rat_btwn (show ρ / 8 < 2 * ρ / 8 by linarith)
  obtain ⟨η, ηl, ηu⟩ := exists_rat_btwn (show 2 * ρ / 8 < 3 * ρ / 8 by linarith)
  obtain ⟨ε, εl, εu⟩ := exists_rat_btwn (show 3 * ρ / 8 < 4 * ρ / 8 by linarith)
  set c : ℚ × ℚ := (c1, c2) with hc
  have hcw : ‖cc c - w0‖ < ρ / 8 := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    have a1 : |(cc c - w0).re| < ρ / 16 := by
      rw [abs_lt]; simp [cc, hc]; constructor <;> linarith
    have a2 : |(cc c - w0).im| < ρ / 16 := by
      rw [abs_lt]; simp [cc, hc]; constructor <;> linarith
    linarith
  have hnear : ∀ u ∈ Metric.closedBall (cc c) ε, ‖u - w0‖ < ρ := by
    intro u hu
    have h2 := mem_closedBall_iff_norm.1 hu
    calc ‖u - w0‖ ≤ ‖u - cc c‖ + ‖cc c - w0‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < ρ := by linarith
  have hg : Good c δ η ε := by
    refine ⟨?_, ?_, ?_, ?_, fun u hu => (hρs u (hnear u hu)).1⟩
    · have : (0 : ℝ) < δ := by linarith
      exact_mod_cast this
    · have : (δ : ℝ) < η := by linarith
      exact_mod_cast this
    · have : (η : ℝ) < ε := by linarith
      exact_mod_cast this
    · linarith
  have hδε : (δ : ℝ) ≤ ε := by linarith
  have hw0δ : w0 ∈ Metric.ball (cc c) δ := by
    rw [mem_ball_iff_norm, norm_sub_rev]; linarith
  obtain ⟨hDF, hTR⟩ := hy c δ η ε hg
  have hδ0 : 0 < δ := hg.1
  have hεπ : (ε : ℝ) < π := hg.2.2.2.1
  have hUsub := hg.2.2.2.2
  have hUS := hsub c ε hUsub
  have hsm : Metric.ball (cc c) δ ⊆ Metric.closedBall (cc c) ε :=
    Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hδε)
  -- times near the point stay in the disc and keep the argument
  have htime : ∃ e > 0, e < u0 ∧ u0 + e < τ ∧ e ≤ π / 4 ∧ ∀ v : ℝ, |v - u0| < e →
      Pt v.toNNReal ∈ Metric.ball (cc c) δ ∧
      |(IGBlueprint.Lib.N23_1.radialCoverTip y.1.W v.toNNReal).re - refArg I w0| < π / 4 := by
    have hPat : ContinuousAt (fun v : ℝ => Pt v.toNNReal) u0 := by
      have h2 : ContinuousOn (fun v : ℝ => Pt v.toNNReal) (Ioo 0 (τ : ℝ)) :=
        hPc.comp continuous_real_toNNReal.continuousOn fun v hv =>
          ⟨zero_le, Real.toNNReal_le_iff_le_coe.2 hv.2.le⟩
      exact h2.continuousAt (isOpen_Ioo.mem_nhds ⟨hu00, hu0τ⟩)
    have hCat : ContinuousAt (fun v : ℝ => (IGBlueprint.Lib.N23_1.radialCoverTip y.1.W v.toNNReal).re) u0 :=
      (Complex.continuous_re.comp (hcov.comp continuous_real_toNNReal)).continuousAt
    have h3 : ∀ᶠ v in 𝓝 u0, Pt v.toNNReal ∈ Metric.ball (cc c) δ := hPat.eventually_mem (Metric.isOpen_ball.mem_nhds hw0δ)
    have h4 : ∀ᶠ v in 𝓝 u0, |(IGBlueprint.Lib.N23_1.radialCoverTip y.1.W v.toNNReal).re - refArg I w0| < π / 4 := by
      have := Metric.tendsto_nhds.1 hCat.tendsto (π / 4) (by positivity)
      rw [hw0a]; simpa [Real.dist_eq] using this
    obtain ⟨e, he, hes⟩ := Metric.eventually_nhds_iff.1 (h3.and h4)
    refine ⟨min (min e (π / 4)) (min (u0 / 2) ((τ - u0) / 2)), lt_min (lt_min he (by positivity))
      (lt_min (by linarith) (by linarith)), ?_, ?_, ?_, fun v hv => ?_⟩
    · exact ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith)
    · have : min (min e (π / 4)) (min (u0 / 2) ((τ - u0) / 2)) ≤ (τ - u0) / 2 :=
        (min_le_right _ _).trans (min_le_right _ _)
      linarith
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact hes (by rw [Real.dist_eq]; exact hv.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  obtain ⟨e, he0, heu, heτ, heπ, hes⟩ := htime
  have htipu : radialTip y.1.W u0.toNNReal = G w0 := hw0G.symm
  have hu0c : (u0.toNNReal : ℝ) = u0 := Real.coe_toNNReal _ hu00.le
  have hN : G '' Metric.ball (cc c) δ ∈ 𝓝 (radialTip y.1.W u0.toNNReal) := by
    rw [htipu]
    exact (hopen c δ η ε hg).mem_nhds (mem_image_of_mem G hw0δ)
  obtain ⟨n, c', δ', η', ε', β, a, b, hc', h1', h2', hball, hZn, ha0, hat, htb, hae, hbe, hβ, -, hsubarc⟩ :=
    hDF u0.toNNReal (Real.toNNReal_pos.2 hu00) (htipu ▸ mem_image_of_mem G hw0δ) _ hN e he0
  rw [hu0c] at hat htb hae hbe
  obtain ⟨d1, d2, hcc⟩ := hc'
  obtain rfl : c' = cc (d1, d2) := hcc
  have hav : |a - u0| < e := by rw [abs_lt]; constructor <;> linarith
  have hbeta : ∀ u ∈ Metric.ball (cc c) ε,
      refArg I u = (β : ℝ) + Complex.arg (G u * Complex.exp (-((β : ℝ) : ℂ) * Complex.I)) := by
    intro u hu
    have hu' := Metric.ball_subset_closedBall hu
    have huS := hUS hu'
    have h2 := (hρs u (hnear u hu')).2
    have h3 := (hes a hav).2
    have h4 : |refArg I u - β| < π := by
      rw [abs_lt] at h2 h3 ⊢
      have h5 := abs_lt.1 hβ
      constructor <;> linarith [h2.1, h2.2, h3.1, h3.2, h5.1, h5.2, Real.pi_pos]
    obtain ⟨hne, heq⟩ := hargOf u huS
    have h6 : G u * Complex.exp (-((β : ℝ) : ℂ) * Complex.I) =
        (‖G u‖ : ℂ) * (Complex.cos (refArg I u - β : ℝ) + Complex.sin (refArg I u - β : ℝ) * Complex.I) := by
      conv_lhs => rw [show G u = (‖G u‖ : ℂ) * cis (refArg I u) from heq]
      rw [← Complex.exp_mul_I]
      unfold cis
      rw [mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast; ring
    rw [h6, Complex.arg_mul_cos_add_sin_mul_I (norm_pos_iff.2 hne)
      ⟨(abs_lt.1 h4).1, (abs_lt.1 h4).2.le⟩]
    ring
  obtain ⟨R, hRc, hRm, hRe, σ, hσ, hRsub⟩ := hTR n (d1, d2) δ' η' ε' β h1' h2' hZn (hball.trans inter_subset_left) hbeta h hh
  -- the radial arc, read in the strip
  have haff : ∀ v ∈ unitInterval, |a + (b - a) * v - u0| < e := by
    intro v hv
    have hab' : 0 ≤ b - a := sub_nonneg.2 (hat.trans htb).le
    have h2 : a ≤ a + (b - a) * v := le_add_of_nonneg_right (mul_nonneg hab' hv.1)
    have h3 : a + (b - a) * v ≤ b := by
      have h4 := mul_le_of_le_one_right hab' hv.2
      linarith only [h4]
    rw [abs_lt]; constructor <;> linarith only [h2, h3, hat, htb, hae, hbe]
  have haffτ : ∀ v ∈ unitInterval, (a + (b - a) * v).toNNReal ≤ τ := by
    intro v hv
    have h2 := (abs_lt.1 (haff v hv)).2
    exact Real.toNNReal_le_iff_le_coe.2 (by linarith)
  set F3 : ℝ → ℂ := fun v => Pt (a + (b - a) * v).toNNReal with hF3
  have h3c : ContinuousOn F3 unitInterval :=
    hPc.comp (continuous_real_toNNReal.comp (continuous_const.add (continuous_const.mul continuous_id))).continuousOn
      fun v hv => ⟨zero_le, haffτ v hv⟩
  have hab : 0 < b - a := by linarith
  have h3i : InjOn F3 unitInterval := by
    intro v hv w hw ee
    have h2 := hPi ⟨zero_le, haffτ v hv⟩ ⟨zero_le, haffτ w hw⟩ ee
    have h3 := congrArg (fun u : ℝ≥0 => (u : ℝ)) h2
    have pos : ∀ z ∈ unitInterval, 0 ≤ a + (b - a) * z := fun z hz =>
      add_nonneg ha0.le (mul_nonneg hab.le hz.1)
    simp only [Real.coe_toNNReal _ (pos v hv), Real.coe_toNNReal _ (pos w hw)] at h3
    exact mul_left_cancel₀ hab.ne' (add_left_cancel h3)
  have h3m : MapsTo F3 unitInterval (Metric.closedBall (cc c) ε) := fun v hv => hsm (hes _ (haff v hv)).1
  have hGK : ContinuousOn G (Metric.closedBall (cc c) ε) := hd.continuousOn.mono hUS
  have hGiK := hGi (cc c) ε hεπ hUS
  have htip3 : (Curve.ofFun fun v => pt (radialTip y.1.W (a + (b - a) * v).toNNReal)) =
      Curve.ofFun fun v => pt (G (F3 v)) := by
    refine IGBlueprint.Lib.N46_1.ofFun_congr fun v hv => ?_
    have h2 : F3 v ∈ I.openStrip := hUS (h3m hv)
    exact congrArg pt (((hPu _ (haffτ v hv)).2 h2.1).2.1).symm
  rw [htip3, hRsub] at hsubarc
  -- assemble the two sub-arcs
  have haτ : a / τ ∈ unitInterval := ⟨div_nonneg ha0.le hτ'.le, (div_le_one hτ').2 (by linarith)⟩
  have hbτ : b / τ ∈ unitInterval := ⟨div_nonneg (by linarith) hτ'.le, (div_le_one hτ').2 (by linarith)⟩
  set a' : unitInterval := φ.symm ⟨a / τ, haτ⟩ with ha'
  set b' : unitInterval := φ.symm ⟨b / τ, hbτ⟩ with hb'
  have hφa : (φ a' : ℝ) = a / τ := by rw [ha', φ.apply_symm_apply]
  have hφb : (φ b' : ℝ) = b / τ := by rw [hb', φ.apply_symm_apply]
  have hlt : ∀ u v : unitInterval, (φ u : ℝ) < φ v → (u : ℝ) < v := fun u v huv =>
    φ.lt_iff_lt.1 (show φ u < φ v from huv)
  have e1 : (0 : ℝ) < a' := by
    have := hlt 0 a' (by rw [hφ0, hφa]; exact div_pos ha0 hτ')
    simpa using this
  have e2 : (a' : ℝ) < t := by
    refine hlt a' ⟨t, htI⟩ ?_
    rw [hφa, ← hs0, div_lt_iff₀ hτ']
    exact hat
  have e3 : t < (b' : ℝ) := by
    refine hlt ⟨t, htI⟩ b' ?_
    rw [hφb, ← hs0, lt_div_iff₀ hτ']
    exact htb
  have e4 : (b' : ℝ) < 1 := by
    have := hlt b' 1 (by rw [hφ1, hφb, div_lt_one hτ']; linarith)
    simpa using this
  have hApart : A.part a' b' = Curve.ofFun fun v => pt (F3 v) := by
    rw [hAe, part_rep hPs hPsi φ hφ (show a' < b' from e2.trans e3), hφa, hφb]
    refine IGBlueprint.Lib.N46_1.ofFun_congr fun v hv => ?_
    change pt (Pt ((a / τ + (b / τ - a / τ) * v).toNNReal * τ)) = pt (Pt (a + (b - a) * v).toNNReal)
    have h2 : 0 ≤ a / τ + (b / τ - a / τ) * v := (affine_mem haτ hbτ hv).1
    have h3 : (a / τ + (b / τ - a / τ) * v) * τ = a + (b - a) * v := by field_simp
    rw [← h3, Real.toNNReal_mul h2, Real.toNNReal_coe]
  have hfinal : (A.part a' b').subarc (I.localRay p false (win (Metric.ball (cc c) δ))
      (win (Metric.ball (cc c) η)) (win (Metric.ball (cc c) ε)) (q c δ n) h) := by
    rw [hRe, hApart]
    exact sub_lift (isCompact_closedBall _ _) hGK hGiK hRc hRm h3c h3i h3m hσ hsubarc
  have hqm := (hqr c δ hδ0).subset (mem_range_self n)
  have hwin : ∀ (r : ℚ), points (win (Metric.ball (cc c) r)) = Metric.ball (cc c) r := fun r =>
    Metric.isOpen_ball.interior_eq
  refine ⟨cc c, q c δ n, δ, η, ε, a', b', hrat c, hqm.2, hg.2.1, hg.2.2.1, by linarith, ?_, ?_, e1, e2, e3, e4, hfinal⟩
  · rw [hwin]; exact hqm.1
  · rw [onSphere, hwin]
    exact image_mono (Metric.ball_subset_closedBall.trans hUS)

theorem follows_inside (p : PairParameters) (I : AnnularCut) (hp : p.good) (hI : I.marked)
    (hs : I.separated) (ht : TipRead I) (x : ℝ) (hx : x ∈ Ioo 0 I.modulus)
    (L : CircleWord → Measure DiskPair) (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L) :
    ∀ᵐ y ∂L (refWord p I), ∀ A : Curve, RefLine I x y.1 A → ∀ h : Fld I.window,
      restrictField (collar I (mid I x)) h = toCollar p I (mid I x) y.2 → ∀ t ∈ Ioo (0 : ℝ) 1, A.run t ∈ I.strip →
      ∃ (c z : ℂ) (δ η ε : ℚ) (a b : ℝ), ratPoint c ∧ ratPoint z ∧ δ < η ∧ η < ε ∧ 2*(ε : ℝ) < π ∧
        z ∈ points (win (Metric.ball c δ)) ∧ onSphere (win (Metric.ball c ε)) ⊆ I.strip ∧ 0 < a ∧ a < t ∧ t < b ∧
        b < 1 ∧ (A.part a b).subarc (I.localRay p false (win (Metric.ball c δ)) (win (Metric.ball c η))
          (win (Metric.ball c ε)) z h) := by
  have hcp : (L (refWord p I)).map Prod.snd = gffLaw dWin ((refWord p I).harmonic p.q (refC p)) :=
    (hL.2 _ (ref_ordered p I hp hI hs ht)).1.2
  refine (follows_inside_gen p I hp hI hs ht x hx (refC p) _ hcp
    (fun Ω hΩ hΩD Z hZ => disk_followed p hp L hL _ _ (ref_ordered p I hp hI hs ht) Ω hΩ hΩD Z hZ)).mono
    fun y hy A hA => ?_
  obtain ⟨-, -, -, -, -, -, -, hP⟩ := hA
  exact hy A hP

theorem follows_edge (p : PairParameters) (I : AnnularCut) (hp : p.good) (hI : I.marked)
    (hs : I.separated) (ht : TipRead I) (x : ℝ) (hx : x ∈ Ioo 0 I.modulus)
    (L : CircleWord → Measure DiskPair) (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L) :
    ∀ᵐ y ∂L (refWord p I), ∀ A : Curve, RefLine I x y.1 A → ∀ h : Fld I.window,
      restrictField (collar I (mid I x)) h = toCollar p I (mid I x) y.2 → ∀ t ∈ Ico (0 : ℝ) 1, A.run t ∈ I.base →
      ∃ (c ε : ℚ) (y a b : ℝ), 0 < ε ∧ 2*(ε : ℝ) < min π I.modulus ∧ |y-c| < ε ∧
        ((t = 0 ∧ a = 0 ∧ y = I.driver) ∨ (0 < a ∧ a < t ∧ ∃ x : ℚ, y = x)) ∧
        ((I.edgeSteps p c ε).word p.q (-y) (AnnularCut.pathAngle p false)).ready ∧ t < b ∧ b < 1 ∧
        (A.part a b).subarc (I.edgeLine p false c ε y h) := by
  sorry

theorem ref_follows (p : PairParameters) (I : AnnularCut) (hp : p.good) (hI : I.marked)
    (hs : I.separated) (ht : TipRead I) (x : ℝ) (hx : x ∈ Ioo 0 I.modulus)
    (L : CircleWord → Measure DiskPair) (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L) :
    ∀ᵐ y ∂L (refWord p I), ∀ A : Curve, RefLine I x y.1 A → ∀ h : Fld I.window,
      restrictField (collar I (mid I x)) h = toCollar p I (mid I x) y.2 → I.follows p h false A := by
  filter_upwards [follows_inside p I hp hI hs ht x hx L hL, follows_edge p I hp hI hs ht x hx L hL] with y hin hed
  intro A hA h hh
  exact ⟨hin A hA h hh, by simpa using hed A hA h hh⟩

/-- an almost sure statement about an image of a radial-field pair, with no measurability of the statement -/
theorem ae_map_pair {C : Type} [MeasurableSpace C] [StandardBorelSpace C] {P : Measure DiskPair}
    [IsFiniteMeasure P] {Ψ : DiskPair → C} (hΨ : Measurable Ψ)
    (hc : ∀ᵐ y ∂P, Continuous y.1.W ∧ ∀ i, Continuous (y.1.V i)) {q : C → Prop}
    (h : ∀ᵐ y ∂P, q (Ψ y)) : ∀ᵐ z ∂P.map Ψ, q z := by
  have : StandardBorelSpace DiskField := LQGMetric.standardBorelSpace_distOn dWin
  let X : DiskPair → IGBlueprint.Lib.N21_1Pair.RadialCode × DiskField := fun y =>
    (IGBlueprint.Lib.N21_1Pair.encodeRadial y.1, y.2)
  let D : IGBlueprint.Lib.N21_1Pair.RadialCode × DiskField → DiskPair := fun c =>
    (IGBlueprint.Lib.N21_1Pair.decodeRadial c.1, c.2)
  have hX : Measurable X :=
    (IGBlueprint.Lib.N21_1Pair.measurable_encodeRadial.comp measurable_fst).prodMk measurable_snd
  have hD : Measurable D :=
    (IGBlueprint.Lib.N21_1Pair.measurable_decodeRadial.comp measurable_fst).prodMk measurable_snd
  have hDX : ∀ᵐ y ∂P, D (X y) = y := by
    filter_upwards [hc] with y hy
    exact Prod.ext (IGBlueprint.Lib.N21_1Pair.decodeRadial_encode hy) rfl
  have h1 : P.map Ψ = (P.map X).map (Ψ ∘ D) := by
    rw [Measure.map_map (hΨ.comp hD) hX]
    exact Measure.map_congr (hDX.mono fun y hy => by simp only [Function.comp_apply, hy])
  have h2 : ∀ᵐ c ∂P.map X, q (Ψ (D c)) := by
    refine IGBlueprint.Lib.RadTransfer.ae_map_of_leftInverse hX hD (R := {c | X (D c) = c})
      (measurableSet_eq_fun (hX.comp hD) measurable_id) (fun c hc => hc)
      (hDX.mono fun y hy => ⟨show X (D (X y)) = X y by rw [hy], hy⟩) (p := fun c => q (Ψ (D c))) ?_
    filter_upwards [h, hDX] with y hy he
    rw [he]; exact hy
  rw [h1]
  exact IGBlueprint.Lib.AeFactor.ae_map_of_ae (hΨ.comp hD) h2

/-- E1, E3: the first path in the reference. -/
theorem line_reference_first (p : PairParameters) (I : AnnularCut) (hp : p.good) (hI : I.marked)
    (hs : I.separated) (ht : TipRead I) (x : ℝ) (hx : x ∈ Ioo 0 I.modulus) :
    ∃ ν : Measure (Fld (collar I ((x + I.modulus) / 2)) × Curve), IsProbabilityMeasure ν ∧
      ν.fst = (refLaw p I).map (toCollar p I ((x + I.modulus) / 2)) ∧
      ∀ᵐ y ∂ν, ∀ h : Fld I.window, restrictField (collar I ((x + I.modulus) / 2)) h = y.1 →
        StoppedLine p I h false x y.2 ∧ Driven I y.2 := by
  have hx' : mid I x ∈ Ioo 0 I.modulus := by
    unfold mid; exact ⟨by linarith [hx.1, hx.2], by linarith [hx.2]⟩
  obtain ⟨-, L, hL⟩ := IGBlueprint.Lib.N21_1Final.n21_1 p.q 0 (refC p) hp.1.1
  have ha := ref_ordered p I hp hI hs ht
  obtain ⟨hc, -⟩ := hL.2 (refWord p I) ha
  have hprob : IsProbabilityMeasure (L (refWord p I)) := hL.1.2 _ ha
  have h1 : (L (refWord p I)).map Prod.fst = radial p.q 0 (refWord p I) := by
    simpa only [zero_div] using hc.1
  have h2 : (L (refWord p I)).map Prod.snd = refLaw p I := hc.2
  obtain ⟨hd, hi, hm, hb⟩ := ref_chart p I hp hI hs ht _ hx'
  have hT : Measurable (toCollar p I (mid I x)) :=
    IGBlueprint.Lib.N27_1.measurable_pullAdd_fixed hd hi hm hb
  obtain ⟨G, hG, hline⟩ := ref_line p I hp hI hs ht x hx
  let Ψ : DiskPair → Fld (collar I (mid I x)) × Curve := fun y => (toCollar p I (mid I x) y.2, G y.1)
  have hΨ : Measurable Ψ := (hT.comp measurable_snd).prodMk (hG.comp measurable_fst)
  refine ⟨(L (refWord p I)).map Ψ, ⟨by rw [Measure.map_apply hΨ MeasurableSet.univ, Set.preimage_univ]; exact measure_univ⟩, ?_, ?_⟩
  · change ((L (refWord p I)).map Ψ).map Prod.fst = (refLaw p I).map (toCollar p I (mid I x))
    rw [Measure.map_map measurable_fst hΨ, ← h2, Measure.map_map hT measurable_snd]
    rfl
  · have hline' : ∀ᵐ y ∂L (refWord p I), RefLine I x y.1 (G y.1) := by
      rw [← h1] at hline
      exact ae_of_ae_map measurable_fst.aemeasurable hline
    have hfol := ref_follows p I hp hI hs ht x hx L hL
    have hcont : ∀ᵐ y ∂L (refWord p I), Continuous y.1.W ∧ ∀ i, Continuous (y.1.V i) := by
      have hk : ¬(refWord p I).killed := by
        have hr : 0 < p.r := hp.2.1.trans hp.2.2
        have hl : 0 < lam p.q := by unfold lam; exact div_pos Real.pi_pos (Real.sqrt_pos.2 hp.1.1)
        have hρ : -2 < p.ρ := by
          have := div_pos hr hl
          have e : p.ρ = p.r / lam p.q - 2 := by
            unfold PairParameters.ρ PairParameters.left PairParameters.right; ring
          rw [e]; linarith
        have hz : ∀ z, -2 < (refWord p I).atGap z := fun z => by
          have e : (refWord p I).atGap z =
              if (refWord p I).gap (0 : Fin 1) = z then p.ρ else 0 := Fin.sum_univ_one _
          rw [e]; split_ifs
          · exact hρ
          · norm_num
        rintro (h | h) <;> exact absurd h (not_le.2 (hz _))
      have h := IGBlueprint.Lib.N21_1Pair.ae_radial_live_cuts (μ := 0) hp.1.1 ha hk
      rw [← h1] at h
      exact (ae_of_ae_map measurable_fst.aemeasurable h).mono fun y hy => hy.1
    have : StandardBorelSpace (Fld (collar I (mid I x))) := LQGMetric.standardBorelSpace_distOn _
    refine ae_map_pair hΨ hcont (q := fun z => ∀ h : Fld I.window,
      restrictField (collar I (mid I x)) h = z.1 → StoppedLine p I h false x z.2 ∧ Driven I z.2) ?_
    filter_upwards [hline', hfol] with y hy hf h hh
    have hfl := hf (G y.1) hy h hh
    obtain ⟨hS, h0, h3, h4, h5, h6, ⟨e, -, hg, hst, t, htt, hj⟩, -⟩ := hy
    exact ⟨⟨⟨hS, h0, h3, h4, hfl⟩, h5, h6⟩, e, hg, hst, t, htt, hj⟩

/-! ### The second line: the ray of angle `d` from the force point -/

/-- the word of the second line: it starts at the force point, and the tip of the stub is a force point of weight 2 -/
def foreWord (p : PairParameters) (I : AnnularCut) : CircleWord :=
  IGBlueprint.Lib.N79_1F.forceWord ((refRay I).w I.time) (refForce I) p.right p.left

theorem fore_data (p : PairParameters) (I : AnnularCut) (hp : p.good) (hI : I.marked)
    (hs : I.separated) (ht : TipRead I) :
    -2 < p.right ∧ -2 < p.left ∧ (refRay I).w I.time - refForce I ∈ Icc 0 (2 * π) ∧
      (foreWord p I).ordered ∧ (foreWord p I).strength p.q = (refWord p I).strength p.q ∧
      ∀ C : ℝ, (foreWord p I).harmonic p.q C = (refWord p I).harmonic p.q C := by
  have hl : 0 < lam p.q := by unfold lam; exact div_pos Real.pi_pos (Real.sqrt_pos.2 hp.1.1)
  have hR : -2 < p.right := by
    have := div_pos hp.2.1 hl
    unfold PairParameters.right; linarith
  have hL : -2 < p.left := by
    have := div_pos (sub_pos.2 hp.2.2) hl
    unfold PairParameters.left; linarith
  have hx : (refRay I).w I.time - refForce I ∈ Icc 0 (2 * π) := by
    have h := (ref_ordered p I hp hI hs ht).2 (0 : Fin 1)
    have e : (refWord p I).gap (0 : Fin 1) = refForce I + 2 * π - (refRay I).w I.time := by
      change refForce I + 2 * π * (((1 : ℤ)) : ℝ) - (refRay I).w I.time = _
      push_cast; ring
    rw [e] at h
    exact ⟨by linarith [h.2], by linarith [h.1]⟩
  have htot : (foreWord p I).total = (refWord p I).total := by
    have h1 : (refWord p I).total = p.ρ := Fin.sum_univ_one _
    rw [h1]
    unfold foreWord
    rw [IGBlueprint.Lib.N79_1F.forceWord_total]
    unfold PairParameters.ρ; ring
  refine ⟨hR, hL, hx, IGBlueprint.Lib.N79_1F.forceWord_ordered hx, ?_, fun C => ?_⟩
  · unfold CircleWord.strength; rw [htot]
  · unfold foreWord
    rw [IGBlueprint.Lib.N79_1F.forceWord_harmonic]
    have e : p.right + p.left + 2 = p.ρ := by unfold PairParameters.ρ; ring
    rw [e]
    rfl

/-- the radial tip of the word of the second line is simple, never returns and tends to the target -/
theorem force_tip (q w v α β : ℝ) (hq : flowing q) (hα : -2 < α) (hβ : -2 < β) (hx : w - v ∈ Icc 0 (2 * π)) :
    ∀ᵐ r ∂radial q 0 (IGBlueprint.Lib.N79_1F.forceWord w v α β), IGBlueprint.Lib.N23_1Fin.AllGen r.W ∧
      Continuous (IGBlueprint.Lib.N23_1.radialCoverTip r.W) ∧
      Function.Injective (IGBlueprint.Lib.N23_1.radialCoverTip r.W) ∧
      (∀ t : ℝ≥0, Complex.exp (Complex.I * IGBlueprint.Lib.N23_1.radialCoverTip r.W t) = radialTip r.W t) ∧
      Tendsto (radialTip r.W) atTop (𝓝 0) ∧ r.W 0 = v := by
  exact IGBlueprint.Lib.N79_1F.ae_forceWord hq hα hβ hx

/-- the radial path of the second word, read back in the strip and stopped at the level `x` -/
theorem fore_curve (p : PairParameters) (I : AnnularCut) (hp : p.good) (hI : I.marked)
    (hs : I.separated) (ht : TipRead I) (x : ℝ) (hx : x ∈ Ioo 0 I.modulus) :
    ∃ G : Radial → Curve, Measurable G ∧ ∀ᵐ r ∂radial p.q 0 (foreWord p I),
      (G r).Simple ∧ (G r).start = I.start true ∧ (G r).finish ∈ I.strip ∧ (G r).trace ⊆ I.strip ∪ I.base ∧
      (G r).finish ∈ level x ∧ (G r).firstTime (level x) = 1 ∧ RefPath I x r (G r) := by
  obtain ⟨hR, hL, hxw, -⟩ := fore_data p I hp hI hs ht
  obtain ⟨hg, hst, -⟩ : (refRay I).generated ∧ I.stub = (refRay I).prefixTo I.time ∧ ReadsTip I (refRay I) :=
    Classical.epsilon_spec ht
  obtain ⟨α, hα, hanti, hαper, hαd, -, hlim⟩ := ref_edge I hI ht
  obtain ⟨hd, h1, hper, hinj, himg, hcpt, hmod, harg, hargOf⟩ := ref_read I hI ht
  have hforce : α I.force = refForce I := by
    have hSeq : I.openStrip = {w : ℂ | w.re ∈ Ioo 0 I.modulus} := rfl
    have hm : 0 < I.modulus := hI.2.2.2.1
    have : (𝓝[I.openStrip] ((I.force : ℂ) * Complex.I)).NeBot := by
      refine mem_closure_iff_nhdsWithin_neBot.1 ?_
      rw [hSeq]
      have e : {w : ℂ | w.re ∈ Ioo 0 I.modulus} = Ioo 0 I.modulus ×ℂ (univ : Set ℝ) := by
        ext w; simp [Complex.mem_reProdIm]
      rw [e, Complex.closure_reProdIm, closure_Ioo hm.ne, closure_univ]
      exact ⟨by simp [hm.le], trivial⟩
    exact (hlim I.force).limUnder_eq.symm
  have htip : ∀ᵐ r ∂radial p.q 0 (foreWord p I), IGBlueprint.Lib.N23_1Fin.AllGen r.W ∧
      Continuous (IGBlueprint.Lib.N23_1.radialCoverTip r.W) ∧
      Function.Injective (IGBlueprint.Lib.N23_1.radialCoverTip r.W) ∧
      (∀ t : ℝ≥0, Complex.exp (Complex.I * IGBlueprint.Lib.N23_1.radialCoverTip r.W t) = radialTip r.W t) ∧
      Tendsto (radialTip r.W) atTop (𝓝 0) ∧ r.W 0 = α I.force := by
    rw [hforce]
    exact force_tip p.q _ _ _ _ hp.1 hR hL hxw
  obtain ⟨G, hG, hae⟩ := IGBlueprint.Lib.N79_1RefCurve.ref_curve_path hg hx
    (rfl : I.openStrip = {w : ℂ | w.re ∈ Ioo 0 I.modulus}) hd h1 hper hinj himg hcpt hα hanti hαper harg hargOf
    hlim hmod (logPoint_cont I hI) (logPoint_domain I hI hg hst) (fun w _ => rfl) htip
  refine ⟨G, hG, (hae.and htip).mono fun r hr => ?_⟩
  obtain ⟨⟨r1, r2, r3, r4, r5, r6, -, τ, hτ, Pt, hPc, hPi, hPu, hGe, -⟩, -, hcov, -, hexp, -⟩ := hr
  refine ⟨r1, r2, r3, r4, r5, r6, τ, hτ, Pt, hPc, hPi, fun u hu => ⟨(hPu u hu).1, (hPu u hu).2.1⟩, ?_, hcov, hGe⟩
  intro u hu h1
  refine lt_of_le_of_ne (hPu u hu).1.1 fun h0 => ?_
  have h2 := ((hPu u hu).2.2 h0.symm).1
  rw [← hexp u, Complex.norm_exp] at h1
  simp [Complex.mul_re, h2] at h1

open Metric in
/-- the logarithm chart takes the strip into the window of the strip -/
theorem chart_window (p : PairParameters) (I : AnnularCut) (hp : p.good) (hI : I.marked)
    (hs : I.separated) (ht : TipRead I) :
    MapsTo (fun w => value (I.logPoint w)) (strip I.modulus) (points I.window) := by
  intro u hu
  have hu1 : 0 < u.re := hu.1
  have hu2 : u.re < I.modulus := hu.2
  set x' : ℝ := (u.re + I.modulus) / 2 with hx'
  have hx : x' ∈ Ioo 0 I.modulus := ⟨by rw [hx']; linarith, by rw [hx']; linarith⟩
  have hwin : collar I x' ≤ I.window := (collar_equivalent p I hp hI hs ht x' hx).2.1
  obtain ⟨hLd, hLpt, hLinj⟩ := cut_chart I hI ht
  set r : ℝ := min (min u.re (x' - u.re)) 1 with hr
  have hr0 : 0 < r := lt_min (lt_min hu1 (by rw [hx']; linarith)) one_pos
  have hBx : ∀ v ∈ ball u r, v.re ∈ Ioo 0 x' := by
    intro v hv
    rw [mem_ball, dist_eq_norm] at hv
    have h1 := (Complex.abs_re_le_norm (v - u)).trans_lt hv
    rw [Complex.sub_re, abs_lt] at h1
    have h2 : r ≤ u.re := (min_le_left _ _).trans (min_le_left _ _)
    have h3 : r ≤ x' - u.re := (min_le_left _ _).trans (min_le_right _ _)
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have hBS : ball u r ⊆ strip I.modulus := fun v hv => ⟨(hBx v hv).1, (hBx v hv).2.trans hx.2⟩
  have hLi : InjOn (fun w => value (I.logPoint w)) (ball u r) := by
    intro a ha b hb e
    obtain ⟨j, hj⟩ := hLinj a (hBS ha) b (hBS hb) e
    have h4 : ‖b - a‖ < 2 * π := by
      have := dist_triangle_right b a u
      rw [dist_eq_norm] at this
      rw [mem_ball] at ha hb
      have hr1 : r ≤ 1 := min_le_right _ _
      linarith [Real.pi_gt_three]
    have h5 : ‖b - a‖ = |(j : ℝ)| * (2 * π) := by
      rw [hj, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_mul, abs_of_pos Real.two_pi_pos]
    have h6 : |(j : ℝ)| < 1 := by
      rw [h5] at h4
      exact (mul_lt_iff_lt_one_left Real.two_pi_pos).1 h4
    have h7 : j = 0 := by
      have : |j| < 1 := by exact_mod_cast h6
      exact Int.abs_lt_one_iff.1 this
    rw [hj, h7]; simp
  have hopen : IsOpen ((fun w => value (I.logPoint w)) '' ball u r) :=
    isOpen_image_univalent isOpen_ball (hLd.mono hBS) hLi isOpen_ball Subset.rfl
  have hsub : (fun w => value (I.logPoint w)) '' ball u r ⊆ pt ⁻¹' (I.logPoint '' {z : ℂ | z.re ∈ Ioo 0 x'}) := by
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨v, hBx v hv, (hLpt v (hBS hv)).symm⟩
  exact hwin (interior_maximal hsub hopen (mem_image_of_mem _ (mem_ball_self hr0)))

open Metric in
/-- the ray of angle `d` of a field is the ray of angle 0 of the field plus `d` -/
theorem localRay_shift (p : PairParameters) (I : AnnularCut) (hp : p.good) (hI : I.marked)
    (hs : I.separated) (ht : TipRead I) (s : Bool) (V U : Window) (c z : ℂ) (η : ℚ) (hη : (η : ℝ) < π)
    (hsub : ball c (η : ℝ) ⊆ strip I.modulus) (h : Fld I.window) :
    I.localRay p s V (win (ball c η)) U z h =
      I.localRay p false V (win (ball c η)) U z (shift h (AnnularCut.pathAngle p s * chi p.q)) := by
  unfold AnnularCut.localRay
  have h0 : AnnularCut.pathAngle p false * chi p.q = 0 := by simp [AnnularCut.pathAngle]
  rw [h0]
  set d : ℝ := AnnularCut.pathAngle p s * chi p.q with hdd
  obtain ⟨hLd, -, hLinj⟩ := cut_chart I hI ht
  obtain ⟨⟨hζd, -, -⟩, -, -, hτl, -, -, -⟩ := cut_lift hI
  set L : ℂ → ℂ := fun w => value (I.logPoint w) with hL
  set g1 : ℂ → ℝ := fun w => -AnnularCut.γ p * (I.diskLift w).im - chi p.q * I.diskTurn w with hg1d
  have hg1c : ContinuousOn g1 (strip I.modulus) :=
    (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn hζd.continuousOn)).sub
      (continuousOn_const.mul hτl.1)
  have hpO0 : points (win (ball c (η : ℝ))) = ball c η := points_disc _ _
  have hLd0 : DifferentiableOn ℂ L (points (win (ball c (η : ℝ)))) := by rw [hpO0]; exact hLd.mono hsub
  have hLi0 : InjOn L (points (win (ball c (η : ℝ)))) := by
    rw [hpO0]
    intro a ha b hb e
    obtain ⟨j, hj⟩ := hLinj a (hsub ha) b (hsub hb) e
    have h4 : ‖b - a‖ < 2 * π := by
      have := dist_triangle_right b a c
      rw [dist_eq_norm] at this
      rw [mem_ball] at ha hb
      linarith
    have h5 : ‖b - a‖ = |(j : ℝ)| * (2 * π) := by
      rw [hj, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_mul, abs_of_pos Real.two_pi_pos]
    have h6 : |(j : ℝ)| < 1 := by
      rw [h5] at h4
      exact (mul_lt_iff_lt_one_left Real.two_pi_pos).1 h4
    have h7 : j = 0 := by
      have : |j| < 1 := by exact_mod_cast h6
      exact Int.abs_lt_one_iff.1 this
    rw [hj, h7]; simp
  have hLm0 : MapsTo L (points (win (ball c (η : ℝ)))) (points I.window) := by
    rw [hpO0]; exact (chart_window p I hp hI hs ht).mono_left hsub
  have hpO : points (around (win (ball c η)) z) = ball (c - z) η := by rw [around_disc, points_disc]
  have hsh : DifferentiableOn ℂ (fun u => u + z) (points (around (win (ball c η)) z)) :=
    (differentiable_id.add_const z).differentiableOn
  have hshi : InjOn (fun u => u + z) (points (around (win (ball c η)) z)) := fun u _ v _ e =>
    add_right_cancel e
  have hshm : MapsTo (fun u => u + z) (points (around (win (ball c η)) z)) (points (win (ball c (η : ℝ)))) := by
    intro u hu
    rw [hpO] at hu; rw [hpO0]
    rw [mem_ball, dist_eq_norm] at hu ⊢
    rwa [sub_sub_eq_add_sub] at hu
  have hang : I.angularField p (shift h d) (win (ball c η)) = shift (I.angularField p h (win (ball c η))) d := by
    change pullAdd (win (ball c (η : ℝ))) L g1 (shift h d) = shift (pullAdd (win (ball c (η : ℝ))) L g1 h) d
    rw [IGBlueprint.Lib.PlaneTurn.pullAdd_shift hLd0 hLi0 hLm0 (hg1c.mono (by rw [hpO0]; exact hsub)) d 0
      (g' := g1) (fun _ _ => (sub_zero _).symm) h, sub_zero]
  have hmv : ∀ A : Fld (win (ball c (η : ℝ))), moveField (around (win (ball c η)) z) z d A =
      shift (moveField (around (win (ball c η)) z) z 0 A) d := by
    intro A
    have h0s : shift A 0 = A := by
      refine DFunLike.ext _ _ fun φ => ?_
      rw [IGBlueprint.Lib.N25_2Pin.shift_apply]; ring
    unfold moveField
    have := IGBlueprint.Lib.PlaneTurn.pullAdd_shift hsh hshi hshm (g := fun _ => (0 : ℝ)) continuousOn_const 0 (-d)
      (g' := fun _ => d) (fun _ _ => by simp) A
    rwa [h0s, zero_sub, neg_neg] at this
  have hmv0 : ∀ A : Fld (win (ball c (η : ℝ))), moveField (around (win (ball c η)) z) z 0 (shift A d) =
      shift (moveField (around (win (ball c η)) z) z 0 A) d := by
    intro A
    unfold moveField
    rw [IGBlueprint.Lib.PlaneTurn.pullAdd_shift hsh hshi hshm continuousOn_const d 0 (g' := fun _ => (0 : ℝ))
      (fun _ _ => (sub_zero _).symm) A, sub_zero]
  rw [hmv, hang, hmv0]

/-- adding and taking away the same constant -/
theorem shift_back {V : Window} (g : Fld V) (c : ℝ) : shift (shift g (-c)) c = g := by
  refine DFunLike.ext _ _ fun φ => ?_
  rw [IGBlueprint.Lib.N25_2Pin.shift_apply, IGBlueprint.Lib.N25_2Pin.shift_apply]
  ring

/-- disk_followed for the word of the second line -/
theorem fore_followed (p : PairParameters) (I : AnnularCut) (hp : p.good) (hI : I.marked)
    (hs : I.separated) (ht : TipRead I) (L : CircleWord → Measure DiskPair)
    (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p + p.d) L)
    (Ω : Set ℂ) (hΩ : IsOpen Ω) (hΩD : Ω ⊆ D \ {0}) (Z : ℕ → ℂ) (hZ : Ω ⊆ closure (range Z ∩ Ω)) :
    ∀ᵐ y ∂L (foreWord p I), DiskFollowed p ((refWord p I).strength p.q) Ω Z y.1 y.2 := by
  sorry

open Metric in
/-- the interior clause of the second line -/
theorem fore_inside (p : PairParameters) (I : AnnularCut) (hp : p.good) (hI : I.marked)
    (hs : I.separated) (ht : TipRead I) (x : ℝ) (hx : x ∈ Ioo 0 I.modulus)
    (L : CircleWord → Measure DiskPair) (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p + p.d) L) :
    ∀ᵐ y ∂L (foreWord p I), ∀ A : Curve, RefPath I x y.1 A → ∀ h : Fld I.window,
      restrictField (collar I (mid I x)) h = toCollar p I (mid I x) (shift y.2 (-p.d)) →
      ∀ t ∈ Ioo (0 : ℝ) 1, A.run t ∈ I.strip →
      ∃ (c z : ℂ) (δ η ε : ℚ) (a b : ℝ), ratPoint c ∧ ratPoint z ∧ δ < η ∧ η < ε ∧ 2*(ε : ℝ) < π ∧
        z ∈ points (win (Metric.ball c δ)) ∧ onSphere (win (Metric.ball c ε)) ⊆ I.strip ∧ 0 < a ∧ a < t ∧ t < b ∧
        b < 1 ∧ (A.part a b).subarc (I.localRay p true (win (Metric.ball c δ)) (win (Metric.ball c η))
          (win (Metric.ball c ε)) z h) := by
  obtain ⟨-, -, -, hord, hstr, hhar⟩ := fore_data p I hp hI hs ht
  have hcp : (L (foreWord p I)).map Prod.snd = gffLaw dWin ((refWord p I).harmonic p.q (refC p + p.d)) := by
    rw [← hhar]; exact (hL.2 _ hord).1.2
  have hd : AnnularCut.pathAngle p true * chi p.q = p.d :=
    div_mul_cancel₀ _ (IGBlueprint.Lib.N27_5.chi_pos' hp.1).ne'
  have hx' : mid I x ∈ Ioo 0 I.modulus := by
    unfold mid; exact ⟨by linarith [hx.1, hx.2], by linarith [hx.2]⟩
  have hwin : collar I (mid I x) ≤ I.window := (collar_equivalent p I hp hI hs ht _ hx').2.1
  obtain ⟨hcd, hci, hcm, hcc⟩ := ref_chart p I hp hI hs ht _ hx'
  refine (follows_inside_gen p I hp hI hs ht x hx (refC p + p.d) _ hcp
    (fun Ω hΩ hΩD Z hZ => fore_followed p I hp hI hs ht L hL Ω hΩ hΩD Z hZ)).mono fun y hy A hA h hh t htI hS => ?_
  have hback : toCollar p I (mid I x) (shift y.2 (-p.d)) = shift (toCollar p I (mid I x) y.2) (-p.d) :=
    (IGBlueprint.Lib.PlaneTurn.pullAdd_shift hcd hci hcm hcc (-p.d) 0 (fun _ _ => (sub_zero _).symm) y.2).trans
      (by rw [sub_zero]; rfl)
  have hres : restrictField (collar I (mid I x)) (shift h p.d) = toCollar p I (mid I x) y.2 := by
    rw [IGBlueprint.Lib.N21_2.restrict_shift hwin, hh, hback, shift_back]
  obtain ⟨c, z, δ, η, ε, a, b, hc, hz, h1, h2, h3, h4, h5, ha, hat, htb, hb, hsub⟩ :=
    hy A hA (shift h p.d) hres t htI hS
  refine ⟨c, z, δ, η, ε, a, b, hc, hz, h1, h2, h3, h4, h5, ha, hat, htb, hb, ?_⟩
  have hηε : (η : ℝ) < ε := by exact_mod_cast h2
  have hε : (η : ℝ) < π := by
    have : (0 : ℝ) < π := Real.pi_pos
    linarith
  have hηS : ball c (η : ℝ) ⊆ strip I.modulus := by
    intro u hu
    have hmem : pt u ∈ I.strip := h5 ⟨u, by rw [points_disc]; exact ball_subset_ball hηε.le hu, rfl⟩
    obtain ⟨v, hv, e⟩ := hmem
    rw [OnePoint.coe_injective e] at hv
    exact hv
  rw [localRay_shift p I hp hI hs ht true _ _ c z η hε hηS h, hd]
  exact hsub

/-- the edge clause of the second line -/
theorem fore_edge (p : PairParameters) (I : AnnularCut) (hp : p.good) (hI : I.marked)
    (hs : I.separated) (ht : TipRead I) (x : ℝ) (hx : x ∈ Ioo 0 I.modulus)
    (L : CircleWord → Measure DiskPair) (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p + p.d) L) :
    ∀ᵐ y ∂L (foreWord p I), ∀ A : Curve, A.start = I.start true → RefPath I x y.1 A → ∀ h : Fld I.window,
      restrictField (collar I (mid I x)) h = toCollar p I (mid I x) (shift y.2 (-p.d)) →
      ∀ t ∈ Ico (0 : ℝ) 1, A.run t ∈ I.base →
      ∃ (c ε : ℚ) (y a b : ℝ), 0 < ε ∧ 2*(ε : ℝ) < min π I.modulus ∧ |y-c| < ε ∧
        ((t = 0 ∧ a = 0 ∧ y = I.force) ∨ (0 < a ∧ a < t ∧ ∃ x : ℚ, y = x)) ∧
        ((I.edgeSteps p c ε).word p.q (-y) (AnnularCut.pathAngle p true)).ready ∧ t < b ∧ b < 1 ∧
        (A.part a b).subarc (I.edgeLine p true c ε y h) := by
  sorry

/-- E2, E3: the second path in the reference. -/
theorem line_reference_second (p : PairParameters) (I : AnnularCut) (hp : p.good) (hI : I.marked)
    (hs : I.separated) (ht : TipRead I) (x : ℝ) (hx : x ∈ Ioo 0 I.modulus) :
    ∃ ν : Measure (Fld (collar I ((x + I.modulus) / 2)) × Curve), IsProbabilityMeasure ν ∧
      ν.fst = (refLaw p I).map (toCollar p I ((x + I.modulus) / 2)) ∧
      ∀ᵐ y ∂ν, ∀ h : Fld I.window, restrictField (collar I ((x + I.modulus) / 2)) h = y.1 →
        StoppedLine p I h true x y.2 := by
  have hx' : mid I x ∈ Ioo 0 I.modulus := by
    unfold mid; exact ⟨by linarith [hx.1, hx.2], by linarith [hx.2]⟩
  obtain ⟨-, L, hL⟩ := IGBlueprint.Lib.N21_1Final.n21_1 p.q 0 (refC p + p.d) hp.1.1
  obtain ⟨-, -, -, ha, -, hhar⟩ := fore_data p I hp hI hs ht
  obtain ⟨hc, -⟩ := hL.2 (foreWord p I) ha
  have hprob : IsProbabilityMeasure (L (foreWord p I)) := hL.1.2 _ ha
  have h1 : (L (foreWord p I)).map Prod.fst = radial p.q 0 (foreWord p I) := by
    simpa only [zero_div] using hc.1
  have h2 : (L (foreWord p I)).map Prod.snd = gffLaw dWin ((refWord p I).harmonic p.q (refC p + p.d)) := by
    rw [← hhar]; exact hc.2
  obtain ⟨hd, hi, hm, hb⟩ := ref_chart p I hp hI hs ht _ hx'
  have hT : Measurable (toCollar p I (mid I x)) :=
    IGBlueprint.Lib.N27_1.measurable_pullAdd_fixed hd hi hm hb
  have hsm : Measurable fun T : DiskField => shift T (-p.d) := IGBlueprint.Lib.N25_2.measurable_add_fld _
  -- the reference law is the coupled law shifted back
  have hlaw : (gffLaw dWin ((refWord p I).harmonic p.q (refC p + p.d))).map (fun T => shift T (-p.d)) =
      refLaw p I := by
    have hG : Greenian dWin :=
      ⟨by rw [IGBlueprint.Lib.N21_1Pair.points_diskWin]; exact ⟨0, by simp [IGBlueprint.D]⟩,
        IGBlueprint.Lib.N21_1Pair.diskWin_admissible⟩
    have hM : ContinuousOn ((refWord p I).harmonic p.q (refC p + p.d)) (points dWin) := by
      have hh : Harmonic (points dWin) ((refWord p I).harmonic p.q (refC p + p.d)) := by
        rw [IGBlueprint.Lib.N21_1Pair.points_diskWin]
        exact IGBlueprint.Lib.N21_1.harmonic_harmonic _ _ _
      exact fun y hy => (hh y hy).1.continuousAt.continuousWithinAt
    have h := IGBlueprint.Lib.N29_8Prop.gffLaw_shift hG hM (-p.d)
    rw [h]
    congr 1
    funext z; unfold CircleWord.harmonic; simp only [refC]; ring
  obtain ⟨G, hG, hline⟩ := fore_curve p I hp hI hs ht x hx
  let Ψ : DiskPair → Fld (collar I (mid I x)) × Curve := fun y =>
    (toCollar p I (mid I x) (shift y.2 (-p.d)), G y.1)
  have hΨ : Measurable Ψ := (hT.comp (hsm.comp measurable_snd)).prodMk (hG.comp measurable_fst)
  refine ⟨(L (foreWord p I)).map Ψ, ⟨by rw [Measure.map_apply hΨ MeasurableSet.univ, Set.preimage_univ]; exact measure_univ⟩, ?_, ?_⟩
  · change ((L (foreWord p I)).map Ψ).map Prod.fst = (refLaw p I).map (toCollar p I (mid I x))
    rw [Measure.map_map measurable_fst hΨ, ← hlaw, ← h2, Measure.map_map hsm measurable_snd,
      Measure.map_map hT (hsm.comp measurable_snd)]
    rfl
  · have hline' : ∀ᵐ y ∂L (foreWord p I),
        (G y.1).Simple ∧ (G y.1).start = I.start true ∧ (G y.1).finish ∈ I.strip ∧
        (G y.1).trace ⊆ I.strip ∪ I.base ∧ (G y.1).finish ∈ level x ∧ (G y.1).firstTime (level x) = 1 ∧
        RefPath I x y.1 (G y.1) := by
      rw [← h1] at hline
      exact ae_of_ae_map measurable_fst.aemeasurable hline
    have hcont : ∀ᵐ y ∂L (foreWord p I), Continuous y.1.W ∧ ∀ i, Continuous (y.1.V i) := by
      obtain ⟨hR, hL', -⟩ := fore_data p I hp hI hs ht
      have hk : ¬(foreWord p I).killed := IGBlueprint.Lib.N79_1F.forceWord_live hR hL'
      have h := IGBlueprint.Lib.N21_1Pair.ae_radial_live_cuts (μ := 0) hp.1.1 ha hk
      rw [← h1] at h
      exact (ae_of_ae_map measurable_fst.aemeasurable h).mono fun y hy => hy.1
    have : StandardBorelSpace (Fld (collar I (mid I x))) := LQGMetric.standardBorelSpace_distOn _
    refine ae_map_pair hΨ hcont (q := fun z => ∀ h : Fld I.window,
      restrictField (collar I (mid I x)) h = z.1 → StoppedLine p I h true x z.2) ?_
    filter_upwards [hline', fore_inside p I hp hI hs ht x hx L hL, fore_edge p I hp hI hs ht x hx L hL]
      with y hy hin hed h hh
    obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := hy
    exact ⟨⟨g1, g2, g3, g4, hin _ g7 h hh, by simpa using hed _ g2 g7 h hh⟩, g5, g6⟩

/-- c1's piece (ii): two lines of one path for the same field are nested. -/
theorem lines_nested (p : PairParameters) (I : AnnularCut) (hp : p.good) (hI : I.marked)
    (hs : I.separated) (s : Bool) :
    ∀ᵐ h ∂I.gaussian p, ∀ A B : Curve, I.lineBefore p h s A → I.lineBefore p h s B →
      A.Prefix B ∨ B.Prefix A := by
  have hmean := physicalMean_harmonic p hI
  obtain ⟨-, -, him, -, -, hturn, hper⟩ := cut_lift hI
  have hcl := cut_lift hI
  have hshift : ∀ w ∈ I.openStrip, I.diskLift (deck 1 w) = deck 1 (I.diskLift w) := by
    intro w hw
    have h := hcl.2.1 w hw
    simpa [deck, fullTurn] using h
  have hturnper : ∀ w ∈ I.openStrip, I.diskTurn (deck 1 w) = I.diskTurn w := by
    intro w hw
    have h := hper w hw
    simpa [deck, fullTurn] using h
  have hangle := I.angle_of_harmonic p him hturn
  have hray := IGBlueprint.AnnularCut.rayFacts_of_marked p I hI hmean hangle
  have hread := I.read_of_lift p hI (IGBlueprint.AnnularCut.exists_harmonicCylinder p hI) hshift hturnper
  have hedge := IGBlueprint.AnnularCut.edgeFacts_of_marked p I hI hray hread
    (IGBlueprint.AnnularCut.regularMean_bounded p hI) (IGBlueprint.AnnularCut.regularMean_bank p hI)
  filter_upwards [IGBlueprint.AnnularCut.rays_ae p I s hp hray,
    IGBlueprint.AnnularCut.lines_ae_of_facts p I hp hedge s] with h h2 h134 A B hA hB
  exact IGBlueprint.AnnularCut.lineBefore_nested ⟨h134.1, h2, h134.2.1, h134.2.2⟩ hA hB

/-- Proved in `Lib/N79_1DrivenPrefix`. -/
theorem prefix_driven {e : PlaneRay} (hg : e.generated) {T t : ℝ} {Φ : Sph → Sph} {A B : Curve}
    (hAB : A.Prefix B) (hΦ : ContinuousOn Φ B.trace) (hS : (e.prefixTo T).finish = Φ B.start)
    (hP : (e.prefixTo T).join (B.map Φ) = e.prefixTo t) (hA : Φ A.finish ∉ (e.prefixTo T).trace) :
    ∃ t' > T, (e.prefixTo T).join (A.map Φ) = e.prefixTo t' :=
  IGBlueprint.Lib.N79_1Driven.prefix_driven hg hAB hΦ hS hP hA

/-- A prefix of a driven line which reaches into the strip is driven. -/
theorem driven_prefix (I : AnnularCut) (hI : I.marked) (A B : Curve) (h : A.Prefix B)
    (hBs : B.start = I.start false)
    (hT : B.trace ⊆ I.strip ∪ I.base) (hB : Driven I B) (hA : A.finish ∈ I.strip) : Driven I A := by
  obtain ⟨e, hg, hst, t, ht, hP⟩ := hB
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hE : Extended I.map (pt '' AnnularCut.ring I.modulus) I.region := hI.2.2.2.2.1
  have hL : I.logPoint (I.driver*Complex.I) = I.stub.finish := hI.2.2.2.2.2.1
  have hring : ∀ z : ℂ, z.re ∈ Ioo 0 I.modulus → Complex.exp (z - I.modulus) ∈ AnnularCut.ring I.modulus := by
    intro z hz
    constructor
    · rw [Complex.norm_exp]; apply Real.exp_lt_exp.2; simp; linarith [hz.1]
    · rw [Complex.norm_exp, Real.exp_lt_one_iff]; simp; linarith [hz.2]
  have hcl : ∀ z : ℂ, z.re ∈ Ico 0 I.modulus →
      pt (Complex.exp (z - I.modulus)) ∈ closure (pt '' AnnularCut.ring I.modulus) := by
    intro z hz
    have hc : Tendsto (fun ε : ℝ => pt (Complex.exp (z + ε - I.modulus))) (𝓝[>] 0)
        (𝓝 (pt (Complex.exp (z - I.modulus)))) := by
      have : Continuous fun ε : ℝ => pt (Complex.exp (z + ε - I.modulus)) :=
        OnePoint.continuous_coe.comp (by fun_prop)
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto hc ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < I.modulus - z.re by linarith [hz.2])] with ε hε
    refine ⟨_, hring _ ⟨?_, ?_⟩, rfl⟩
    · simp; linarith [hz.1, hε.1]
    · simp; linarith [hε.2]
  have hfin : ∀ x ∈ B.trace, ∃ z : ℂ, x = pt z ∧ z.re ∈ Ico 0 I.modulus := by
    intro x hx
    rcases hT hx with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
    · exact ⟨z, rfl, hz.1.le, hz.2⟩
    · exact ⟨z, rfl, by rw [show z.re = 0 from hz]; exact ⟨le_rfl, hm⟩⟩
  have hΦ : ContinuousOn (I.logPoint ∘ value) B.trace := by
    intro x hx
    obtain ⟨z, rfl, _⟩ := hfin x hx
    have hmt : MapsTo (fun y : Sph => pt (Complex.exp (value y - I.modulus))) B.trace
        (closure (pt '' AnnularCut.ring I.modulus)) := fun y hy => by
      obtain ⟨w, rfl, hw⟩ := hfin y hy
      exact hcl w hw
    have hg' : ContinuousAt (fun y : Sph => pt (Complex.exp (value y - I.modulus))) (pt z) :=
      OnePoint.continuous_coe.continuousAt.comp
        (Complex.continuous_exp.continuousAt.comp ((show ContinuousAt value (pt z) from OnePoint.continuousAt_coe.2 continuousAt_id).sub
          continuousAt_const))
    have hc := ContinuousWithinAt.comp (f := fun y : Sph => pt (Complex.exp (value y - I.modulus))) (x := pt z)
      (hE.2 _ (hmt hx)) hg'.continuousWithinAt hmt
    exact hc
  have hS : (e.prefixTo I.time).finish = (I.logPoint ∘ value) B.start := by
    rw [← hst, ← hL, hBs]; rfl
  have hAf : (I.logPoint ∘ value) A.finish ∉ (e.prefixTo I.time).trace := by
    obtain ⟨z, hz, hzA⟩ := hA
    rw [← hst, ← hzA]
    have h1 : I.logPoint z ∈ I.region := hE.1.2.2.1.mapsTo ⟨_, hring z hz, rfl⟩
    exact fun h2 => h1.2 fun h3 => connectedComponentIn_subset _ _ h3 h2
  obtain ⟨t', ht', h'⟩ := prefix_driven (T := I.time) (t := t) hg h hΦ hS (by rw [← hst]; exact hP) hAf
  exact ⟨e, hg, hst, t', ht', by rw [hst]; exact h'⟩

/-! ### Assembly -/

/-- A coupling on the values of `r`, with `r` of the field absolutely continuous to its first variable, gives a
coupling of the field. No measurability of the property is needed. -/
theorem transfer {H K C : Type*} [MeasurableSpace H] [MeasurableSpace K] [MeasurableSpace C]
    [StandardBorelSpace C] [Nonempty C] (μ : Measure H) [IsProbabilityMeasure μ] (r : H → K)
    (hr : Measurable r) (ν' : Measure (K × C)) [IsFiniteMeasure ν'] (hac : μ.map r ≪ ν'.fst)
    {R : H → C → Prop} (hR : ∀ᵐ y ∂ν', ∀ h, r h = y.1 → R h y.2) :
    ∃ ν : Measure (H × C), IsProbabilityMeasure ν ∧ ν.fst = μ ∧ ∀ᵐ y ∂ν, R y.1 y.2 := by
  obtain ⟨N, hsub, hN, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hR)
  have h0 : ∀ᵐ k ∂ν'.fst, ν'.condKernel k (Prod.mk k ⁻¹' N) = 0 := by
    have e1 : (ν'.fst ⊗ₘ ν'.condKernel) N = 0 := by rw [ν'.disintegrate ν'.condKernel]; exact hN0
    rw [Measure.compProd_apply hN] at e1
    exact (lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hN)).1 e1
  have h1 : ∀ᵐ h ∂μ, ν'.condKernel (r h) (Prod.mk (r h) ⁻¹' N) = 0 :=
    ae_of_ae_map hr.aemeasurable (hac.ae_le h0)
  set κ : Kernel H C := ν'.condKernel.comap r hr with hκ
  refine ⟨μ ⊗ₘ κ, inferInstance, Measure.fst_compProd _ _, ?_⟩
  have hM : MeasurableSet ((fun y : H × C => (r y.1, y.2)) ⁻¹' N) :=
    ((hr.comp measurable_fst).prodMk measurable_snd) hN
  have h2 : (μ ⊗ₘ κ) ((fun y : H × C => (r y.1, y.2)) ⁻¹' N) = 0 := by
    rw [Measure.compProd_apply hM]
    refine (lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hM)).2 ?_
    filter_upwards [h1] with h hh
    rw [hκ, Kernel.comap_apply]
    exact hh
  rw [ae_iff]
  refine measure_mono_null (fun y hy => ?_) h2
  exact hsub (fun hc => hy (hc y.1 rfl))

/-- The coupling of the annular field with a stopped line, for either path. The first one is driven. -/
theorem line_coupled (p : PairParameters) (I : AnnularCut) (hp : p.good) (hI : I.marked)
    (hs : I.separated) (ht : TipRead I) (s : Bool) (x : ℝ) (hx : x ∈ Ioo 0 I.modulus) :
    ∃ ν : Measure (Fld I.window × Curve), IsProbabilityMeasure ν ∧ ν.fst = I.gaussian p ∧
      ∀ᵐ y ∂ν, StoppedLine p I y.1 s x y.2 ∧ (s = false → Driven I y.2) := by
  have hx' : (x + I.modulus) / 2 ∈ Ioo 0 I.modulus :=
    ⟨by linarith [hx.1, hx.2], by linarith [hx.2]⟩
  obtain ⟨hμ, hle, hac⟩ := collar_equivalent p I hp hI hs ht _ hx'
  have href : ∃ ν : Measure (Fld (collar I ((x + I.modulus) / 2)) × Curve), IsProbabilityMeasure ν ∧
      ν.fst = (refLaw p I).map (toCollar p I ((x + I.modulus) / 2)) ∧
      ∀ᵐ y ∂ν, ∀ h : Fld I.window, restrictField (collar I ((x + I.modulus) / 2)) h = y.1 →
        StoppedLine p I h s x y.2 ∧ (s = false → Driven I y.2) := by
    cases s
    · obtain ⟨ν, hν, hf, hR⟩ := line_reference_first p I hp hI hs ht x hx
      refine ⟨ν, hν, hf, ?_⟩
      filter_upwards [hR] with y hy h e
      exact ⟨(hy h e).1, fun _ => (hy h e).2⟩
    · obtain ⟨ν, hν, hf, hR⟩ := line_reference_second p I hp hI hs ht x hx
      refine ⟨ν, hν, hf, ?_⟩
      filter_upwards [hR] with y hy h e
      exact ⟨hy h e, fun c => Bool.noConfusion c⟩
  obtain ⟨ν', hν', hf, hR⟩ := href
  rw [← hf] at hac
  exact transfer (I.gaussian p) (restrictField (collar I ((x + I.modulus) / 2)))
    (IGBlueprint.Lib.N25_2.measurable_restrictField hle) ν' hac
    (R := fun h A => StoppedLine p I h s x A ∧ (s = false → Driven I A)) hR

/-- Two nested curves which both end at their first visit of a set are equal. -/
theorem stopped_unique {L : Set Sph} {A B : Curve} (h : A.Prefix B) (hA : A.finish ∈ L)
    (hB : B.firstTime L = 1) : A = B := by
  obtain ⟨t, ht, rfl⟩ := h
  rw [IGBlueprint.Lib.N31_6.finish_part] at hA
  have h1 : B.firstTime L ≤ t := by
    refine csInf_le ⟨0, ?_⟩ (mem_insert_of_mem _ ⟨ht, hA⟩)
    rintro u (rfl | hu)
    · exact zero_le_one
    · exact hu.1.1
  rw [le_antisymm ht.2 (hB ▸ h1), IGBlueprint.Lib.N1_1.part_zero_one]

/-- A coupling whose second variable is determined by the first gives a measurable function. -/
theorem point_mass {H C : Type*} [MeasurableSpace H] [MeasurableSpace C] [StandardBorelSpace C]
    [Nonempty C] (ν : Measure (H × C)) [IsFiniteMeasure ν] {R : H → C → Prop}
    (hR : ∀ᵐ y ∂ν, R y.1 y.2) (huniq : ∀ᵐ h ∂ν.fst, ∀ a b, R h a → R h b → a = b) :
    ∃ F : H → C, Measurable F ∧ ∀ᵐ h ∂ν.fst, R h (F h) := by
  obtain ⟨e, he⟩ := exists_measurableEmbedding_real C
  refine ⟨fun h => he.invFun (∫ a, e a ∂ν.condKernel h), ?_, ?_⟩
  · exact he.measurable_invFun.comp
      (he.measurable.stronglyMeasurable.integral_kernel (κ := ν.condKernel)).measurable
  obtain ⟨N, hsub, hN, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hR)
  have h0 : ∀ᵐ h ∂ν.fst, ν.condKernel h (Prod.mk h ⁻¹' N) = 0 := by
    have e1 : (ν.fst ⊗ₘ ν.condKernel) N = 0 := by rw [ν.disintegrate ν.condKernel]; exact hN0
    rw [Measure.compProd_apply hN] at e1
    exact (lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hN)).1 e1
  filter_upwards [h0, huniq] with h hh hu
  set T : Set C := (Prod.mk h ⁻¹' N)ᶜ with hT
  have hTm : MeasurableSet T := (measurable_prodMk_left hN).compl
  have hTR : ∀ a ∈ T, R h a := fun a ha => by
    by_contra hc
    exact ha (hsub hc)
  have h1 : ∀ᵐ a ∂ν.condKernel h, a ∈ T := by
    rw [ae_iff]
    have : {a | a ∉ T} = Prod.mk h ⁻¹' N := by ext a; simp [hT]
    rw [this]; exact hh
  obtain ⟨a0, ha0⟩ := h1.exists
  have h2 : (fun a => e a) =ᵐ[ν.condKernel h] fun _ => e a0 := by
    filter_upwards [h1] with a ha
    rw [hu a a0 (hTR a ha) (hTR a0 ha0)]
  have h3 : (∫ a, e a ∂ν.condKernel h) = e a0 := by
    rw [integral_congr_ae h2]; simp
  show R h (he.invFun (∫ a, e a ∂ν.condKernel h))
  rw [h3, he.leftInverse_invFun]
  exact hTR a0 ha0

/-- **The measurable stopped line.** -/
theorem exists_stopped_line (p : PairParameters) (I : AnnularCut) (hp : p.good) (hI : I.marked)
    (hs : I.separated) (ht : TipRead I) (s : Bool) (x : ℝ) (hx : x ∈ Ioo 0 I.modulus) :
    ∃ F : Fld I.window → Curve, Measurable F ∧
      ∀ᵐ h ∂I.gaussian p, StoppedLine p I h s x (F h) ∧ (s = false → Driven I (F h)) := by
  obtain ⟨ν, hν, hfst, hR⟩ := line_coupled p I hp hI hs ht s x hx
  have huniq : ∀ᵐ h ∂ν.fst, ∀ A B : Curve,
      (StoppedLine p I h s x A ∧ (s = false → Driven I A)) →
      (StoppedLine p I h s x B ∧ (s = false → Driven I B)) → A = B := by
    rw [hfst]
    filter_upwards [lines_nested p I hp hI hs s] with h hn A B hA hB
    rcases hn A B hA.1.1 hB.1.1 with hAB | hBA
    · exact stopped_unique hAB hA.1.2.1 hB.1.2.2
    · exact (stopped_unique hBA hB.1.2.1 hA.1.2.2).symm
  have := point_mass ν
    (R := fun h A => StoppedLine p I h s x A ∧ (s = false → Driven I A)) hR huniq
  rwa [hfst] at this

/-- The trace of a line stays at a positive distance from the outer edge. -/
theorem trace_bound (I : AnnularCut) (hm : 0 < I.modulus) (A : Curve) (hT : A.trace ⊆ I.strip ∪ I.base) :
    ∃ M < I.modulus, ∀ w : ℂ, pt w ∈ A.trace → w.re ≤ M := by
  have he : Topology.IsEmbedding (pt : ℂ → Sph) := OnePoint.isOpenEmbedding_coe.isEmbedding
  have hc : IsCompact (pt ⁻¹' A.trace) := by
    refine he.isCompact_iff.2 ?_
    have : pt '' (pt ⁻¹' A.trace) = A.trace := by
      refine image_preimage_eq_of_subset fun y hy => ?_
      rcases hT hy with ⟨w, _, rfl⟩ | ⟨w, _, rfl⟩ <;> exact ⟨w, rfl⟩
    rw [this]; exact IGBlueprint.Lib.N4_1.isCompact_trace A
  have hlt : ∀ w : ℂ, pt w ∈ A.trace → w.re < I.modulus := by
    intro w hw
    rcases hT hw with ⟨z, hz, e⟩ | ⟨z, hz, e⟩
    · rw [← he.injective e]; exact hz.2
    · rw [← he.injective e, show z.re = 0 from hz]; exact hm
  rcases (pt ⁻¹' A.trace).eq_empty_or_nonempty with h0 | h0
  · refine ⟨I.modulus - 1, by linarith, fun w hw => ?_⟩
    have : w ∈ pt ⁻¹' A.trace := hw
    rw [h0] at this; exact this.elim
  · obtain ⟨z, hz, hmax⟩ := hc.exists_isMaxOn h0 Complex.continuous_re.continuousOn
    exact ⟨z.re, hlt z hz, fun w hw => hmax hw⟩

/-- **Every line of the first path is driven**: `J.stub` of a part of it is a prefix of a generated plane ray. -/
theorem lines_driven (p : PairParameters) (I : AnnularCut) (hp : p.good) (hI : I.marked)
    (hs : I.separated) (ht : TipRead I) :
    ∀ᵐ h ∂I.gaussian p, ∀ A : Curve, I.lineBefore p h false A → Driven I A := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hx : ∀ n : ℕ, I.modulus - I.modulus / ((n : ℝ) + 2) ∈ Ioo 0 I.modulus := fun n => by
    have h2 : (1 : ℝ) < (n : ℝ) + 2 := by have := n.cast_nonneg (α := ℝ); linarith
    have h3 := div_lt_self hm h2
    have h4 : 0 < I.modulus / ((n : ℝ) + 2) := div_pos hm (by linarith)
    exact ⟨by linarith, by linarith⟩
  choose F _ hF using fun n => exists_stopped_line p I hp hI hs ht false _ (hx n)
  filter_upwards [lines_nested p I hp hI hs false, ae_all_iff.2 hF] with h hn hF' A hA
  obtain ⟨M, hM, hb⟩ := trace_bound I hm A hA.2.2.2.1
  obtain ⟨n, hn'⟩ := exists_nat_gt (I.modulus / (I.modulus - M))
  have hxn : M < I.modulus - I.modulus / ((n : ℝ) + 2) := by
    have h1 : 0 < I.modulus - M := by linarith
    have h2 : I.modulus / ((n : ℝ) + 2) < I.modulus - M := by
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ h1] at hn'
      nlinarith
    linarith
  have hB := hF' n
  rcases hn A (F n h) hA hB.1.1 with hAB | hBA
  · exact driven_prefix I hI A (F n h) hAB hB.1.1.2.1 hB.1.1.2.2.2.1 (hB.2 rfl) hA.2.2.1
  · exfalso
    obtain ⟨u, hu, e⟩ := hBA
    obtain ⟨w, hw, hwf⟩ := hB.1.2.1
    have h1 : pt w ∈ A.trace := by
      refine ⟨u, hu, ?_⟩
      rw [hwf, ← e, IGBlueprint.Lib.N31_6.finish_part]
    have := hb w h1
    have hw' : w.re = I.modulus - I.modulus / ((n : ℝ) + 2) := hw
    linarith

/-- The words agreed with c3. -/
theorem exists_line (p : PairParameters) (I : AnnularCut) (hp : p.good) (hI : I.marked)
    (hs : I.separated) (ht : TipRead I) (s : Bool) (n : ℕ) (hn : 1 / ((n : ℝ) + 1) < I.modulus) :
    ∃ F : Fld I.window → Curve, Measurable F ∧
      ∀ᵐ h ∂I.gaussian p, I.lineBefore p h s (F h) ∧
        (∃ w, (F h).finish = pt w ∧ w.re = I.modulus - 1 / ((n : ℝ) + 1)) ∧
        (F h).firstTime (level (I.modulus - 1 / ((n : ℝ) + 1))) = 1 := by
  have h0 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  obtain ⟨F, hF, hae⟩ := exists_stopped_line p I hp hI hs ht s (I.modulus - 1 / ((n : ℝ) + 1))
    ⟨by linarith, by linarith⟩
  refine ⟨F, hF, ?_⟩
  filter_upwards [hae] with h hh'
  have hh := hh'.1
  obtain ⟨w, hw, he⟩ := hh.2.1
  exact ⟨hh.1, ⟨w, he.symm, hw⟩, hh.2.2⟩

/-! ### Every time of the reference line -/

/-- An initial piece of a sub-arc of `X` is a sub-arc of `X`. -/
theorem subarc_initial_of (X : Curve) {p q v : ℝ} (hp : p ∈ unitInterval) (hq : q ∈ Icc p 1)
    (hv : v ∈ unitInterval) : ((X.part p q).part 0 v).subarc X := by
  set G : ℝ → Sph := fun u => X.run (p + (q - p) * u) with hG
  have hq1 : q ∈ unitInterval := ⟨hp.1.trans hq.1, hq.2⟩
  have hGc : ContinuousOn G unitInterval :=
    (IGBlueprint.Lib.N1_2.continuousOn_run _).comp
      (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
      fun u hu => affine_mem hp hq1 hu
  have e : X.part p q = Curve.ofFun G := rfl
  obtain ⟨κ, hm, hc, hI, h0, -, hs, hrun⟩ := IGBlueprint.Lib.N11_1FinFin.clock_exists hGc
  obtain ⟨u0, hu0, rfl⟩ := hs v hv
  have h := part_clock hGc hm hc hI hrun (s1 := 0) ⟨le_rfl, zero_le_one⟩ hu0 hu0.1
  rw [h0] at h
  have hu1 : (q - p) * u0 ≤ q - p := mul_le_of_le_one_right (sub_nonneg.2 hq.1) hu0.2
  have hu2 : 0 ≤ (q - p) * u0 := mul_nonneg (sub_nonneg.2 hq.1) hu0.1
  refine ⟨p, hp, p + (q - p) * u0, ⟨le_add_of_nonneg_right hu2, by linarith [hq.2]⟩, ?_⟩
  rw [e, h]
  refine IGBlueprint.Lib.N46_1.ofFun_congr fun u _ => ?_
  simp only [G]
  congr 1; ring

/-- What the normalized run of a curve keeps from an injective parametrization. -/
theorem ofFun_facts {F : ℝ → Sph} (hF : ContinuousOn F unitInterval) (hFi : InjOn F unitInterval) :
    ∃ φ : ℝ → ℝ, StrictMonoOn φ unitInterval ∧ ContinuousOn φ unitInterval ∧ MapsTo φ unitInterval unitInterval ∧
      φ 0 = 0 ∧ φ 1 = 1 ∧ (∀ t ∈ unitInterval, ∃ s ∈ unitInterval, φ s = t) ∧
      (∀ s ∈ unitInterval, (Curve.ofFun F).run (φ s) = F s) ∧ (Curve.ofFun F).Simple ∧
      (Curve.ofFun F).start = F 0 ∧ (Curve.ofFun F).finish = F 1 ∧ (Curve.ofFun F).trace = F '' unitInterval := by
  obtain ⟨φ, hm, hc, hI, h0, h1, hs, hrun⟩ := IGBlueprint.Lib.N11_1FinFin.clock_exists hF
  have hinj : InjOn φ unitInterval := fun a ha b hb e => hFi ha hb (by rw [← hrun a ha, ← hrun b hb, e])
  have z : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  have o : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  refine ⟨φ, fun a ha b hb hab => (hm ha hb hab.le).lt_of_ne fun e => hab.ne (hinj ha hb e), hc, hI, h0, h1, hs,
    hrun, ?_, ?_, ?_, ?_⟩
  · intro a ha b hb e
    obtain ⟨a', ha', rfl⟩ := hs a ha
    obtain ⟨b', hb', rfl⟩ := hs b hb
    rw [hrun _ ha', hrun _ hb'] at e
    rw [hFi ha' hb' e]
  · change (Curve.ofFun F).run 0 = F 0
    have := hrun 0 z; rwa [h0] at this
  · change (Curve.ofFun F).run 1 = F 1
    have := hrun 1 o; rwa [h1] at this
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨t, ht, rfl⟩
      obtain ⟨s, hs', rfl⟩ := hs t ht
      exact ⟨s, hs', (hrun s hs').symm⟩
    · rintro _ ⟨s, hs', rfl⟩
      exact ⟨φ s, hI hs', hrun s hs'⟩

/-- The arcs of a path about its times give arcs of an initial piece about its times. -/
theorem initial_arcs {F : ℝ → Sph} (hF : ContinuousOn F unitInterval) (hFi : InjOn F unitInterval) {σ : ℝ}
    (hσ : σ ∈ Ioc (0 : ℝ) 1) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    ∃ t' ∈ Ico (0 : ℝ) 1, (Curve.ofFun F).run t' = (Curve.ofFun fun s => F (σ * s)).run t ∧ (0 < t → 0 < t') ∧
      (t = 0 → t' = 0) ∧ ∀ a b : ℝ, 0 ≤ a → a ≤ t' → t' < b → b < 1 → ∀ X : Curve,
        ((Curve.ofFun F).part a b).subarc X → ∃ a' b' : ℝ, 0 ≤ a' ∧ t < b' ∧ b' < 1 ∧ (a = 0 → a' = 0) ∧
          (0 < a → 0 < a') ∧ (a < t' → a' < t) ∧ ((Curve.ofFun fun s => F (σ * s)).part a' b').subarc X := by
  have hmul : ∀ s ∈ unitInterval, σ * s ∈ unitInterval := fun s hs =>
    ⟨mul_nonneg hσ.1.le hs.1, mul_le_one₀ hσ.2 hs.1 hs.2⟩
  have hGc : ContinuousOn (fun s => F (σ * s)) unitInterval := hF.comp (continuous_const_mul σ).continuousOn hmul
  have hGi : InjOn (fun s => F (σ * s)) unitInterval := fun a ha b hb e =>
    mul_left_cancel₀ hσ.1.ne' (hFi (hmul a ha) (hmul b hb) e)
  obtain ⟨φ, hm, hc, hI, h0, h1, hs, hrun, -⟩ := ofFun_facts hF hFi
  obtain ⟨ψ, hm', hc', hI', h0', h1', hs', hrun', -⟩ := ofFun_facts hGc hGi
  have z : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  have o : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  obtain ⟨s, hsI, rfl⟩ := hs' t ⟨ht.1, ht.2.le⟩
  have hs1 : s < 1 := (hm'.lt_iff_lt hsI o).1 (by rw [h1']; exact ht.2)
  have hσs : σ * s < σ := mul_lt_of_lt_one_right hσ.1 hs1
  have hσsI := hmul s hsI
  have ht'1 : φ (σ * s) < 1 := by
    rw [← h1]; exact hm hσsI o (hσs.trans_le hσ.2)
  refine ⟨φ (σ * s), ⟨(hI hσsI).1, ht'1⟩, (hrun _ hσsI).trans (hrun' s hsI).symm, ?_, ?_, ?_⟩
  · intro h
    have : 0 < s := (hm'.lt_iff_lt z hsI).1 (by rw [h0']; exact h)
    rw [← h0]; exact hm z hσsI (mul_pos hσ.1 this)
  · intro h
    have : s = 0 := hm'.injOn hsI z (by rw [h, h0'])
    rw [this, mul_zero, h0]
  intro a b ha hat htb hb X hX
  obtain ⟨s1, hs1I, rfl⟩ := hs a ⟨ha, hat.trans ht'1.le⟩
  obtain ⟨s2, hs2I, rfl⟩ := hs b ⟨(hI hσsI).1.trans htb.le, hb.le⟩
  have h1s : s1 ≤ σ * s := (hm.le_iff_le hs1I hσsI).1 hat
  have h2s : σ * s < s2 := (hm.lt_iff_lt hσsI hs2I).1 htb
  have h21 : s2 < 1 := (hm.lt_iff_lt hs2I o).1 (by rw [h1]; exact hb)
  set β0 : ℝ := min s2 ((σ * s + σ) / 2) with hβ0
  have hβ1 : σ * s < β0 := lt_min h2s (by linarith)
  have hβ2 : β0 ≤ s2 := min_le_left _ _
  have hβ3 : β0 < σ := (min_le_right _ _).trans_lt (by linarith)
  set α : ℝ := s1 / σ with hα
  set β : ℝ := β0 / σ with hβ
  have eα : σ * α = s1 := mul_div_cancel₀ _ hσ.1.ne'
  have eβ : σ * β = β0 := mul_div_cancel₀ _ hσ.1.ne'
  have hα0 : 0 ≤ α := div_nonneg hs1I.1 hσ.1.le
  have hαs : α ≤ s := (div_le_iff₀ hσ.1).2 (by rw [mul_comm]; exact h1s)
  have hsβ : s < β := (lt_div_iff₀ hσ.1).2 (by rw [mul_comm]; exact hβ1)
  have hβ4 : β < 1 := (div_lt_one hσ.1).2 hβ3
  have hαI : α ∈ unitInterval := ⟨hα0, hαs.trans hsI.2⟩
  have hβI : β ∈ unitInterval := ⟨hsI.1.trans hsβ.le, hβ4.le⟩
  refine ⟨ψ α, ψ β, (hI' hαI).1, hm' hsI hβI hsβ, by rw [← h1']; exact hm' hβI o hβ4, ?_, ?_, ?_, ?_⟩
  · intro h
    have : s1 = 0 := hm.injOn hs1I z (by rw [h, h0])
    rw [hα, this, zero_div, h0']
  · intro h
    have : 0 < s1 := (hm.lt_iff_lt z hs1I).1 (by rw [h0]; exact h)
    rw [← h0']; exact hm' z hαI (div_pos this hσ.1)
  · intro h
    have : s1 < σ * s := (hm.lt_iff_lt hs1I hσsI).1 h
    exact hm' hαI hsI ((div_lt_iff₀ hσ.1).2 (by rw [mul_comm]; exact this))
  · have h12 : s1 < s2 := h1s.trans_lt h2s
    have e1 := part_clock hGc hm'.monotoneOn hc' hI' hrun' hαI hβI (hαs.trans hsβ.le)
    have e2 := part_clock hF hm.monotoneOn hc hI hrun hs1I hs2I h12.le
    set H : ℝ → Sph := fun u => F (s1 + (s2 - s1) * u) with hH
    have hHc : ContinuousOn H unitInterval :=
      hF.comp (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
        fun u hu => affine_mem hs1I hs2I hu
    obtain ⟨κ, km, kc, kI, k0, -, -, krun⟩ := IGBlueprint.Lib.N11_1FinFin.clock_exists hHc
    set τ : ℝ := (β0 - s1) / (s2 - s1) with hτ
    have hτI : τ ∈ unitInterval :=
      ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
    have e3 := part_clock hHc km kc kI krun (s1 := 0) z hτI hτI.1
    rw [k0] at e3
    have e4 : (Curve.ofFun fun s => F (σ * s)).part (ψ α) (ψ β) = (Curve.ofFun H).part 0 (κ τ) := by
      rw [e1, e3]
      refine IGBlueprint.Lib.N46_1.ofFun_congr fun u _ => ?_
      have eτ : (s2 - s1) * τ = β0 - s1 := mul_div_cancel₀ _ (by linarith : s2 - s1 ≠ 0)
      simp only [H]
      congr 1
      linear_combination (1 - u) * eα + u * eβ - u * eτ
    rw [e4, ← e2]
    obtain ⟨p, hp, q, hq, e⟩ := hX
    rw [← e]
    exact subarc_initial_of X hp hq (kI hτI)

/-- An initial piece of a followed path is followed. -/
theorem follows_initial (p : PairParameters) (I : AnnularCut) (h : Fld I.window) (s : Bool) {F : ℝ → Sph}
    (hF : ContinuousOn F unitInterval) (hFi : InjOn F unitInterval) {σ : ℝ} (hσ : σ ∈ Ioc (0 : ℝ) 1)
    (hfol : I.follows p h s (Curve.ofFun F)) : I.follows p h s (Curve.ofFun fun u => F (σ * u)) := by
  refine ⟨fun t ht hS => ?_, fun t ht hb => ?_⟩
  · obtain ⟨t', ht', hr, hpos, -, harc⟩ := initial_arcs hF hFi hσ (t := t) ⟨ht.1.le, ht.2⟩
    obtain ⟨c, z, δ, η, ε, a, b, hc, hz, h1, h2, h3, hrest⟩ := hfol.1 t' ⟨hpos ht.1, ht'.2⟩ (by rw [hr]; exact hS)
    obtain ⟨hzV, hUS, ha, hat, htb, hb1, hsub⟩ := hrest
    obtain ⟨a', b', ha'0, htb', hb', -, hapos, halt, hsub'⟩ := harc a b ha.le hat.le htb hb1 _ hsub
    exact ⟨c, z, δ, η, ε, a', b', hc, hz, h1, h2, h3, hzV, hUS, hapos ha, halt hat, htb', hb', hsub'⟩
  · obtain ⟨t', ht', hr, hpos, hzero, harc⟩ := initial_arcs hF hFi hσ (t := t) ht
    obtain ⟨c, ε, y, a, b, h1, h2, h3, hcase, hready, htb, hb1, hsub⟩ := hfol.2 t' ht' (by rw [hr]; exact hb)
    have hat : 0 ≤ a ∧ a ≤ t' := by
      rcases hcase with ⟨e1, e2, -⟩ | ⟨e1, e2, -⟩
      · exact ⟨e2.ge, by rw [e1, e2]⟩
      · exact ⟨e1.le, e2.le⟩
    obtain ⟨a', b', ha'0, htb', hb', hazero, hapos, halt, hsub'⟩ := harc a b hat.1 hat.2 htb hb1 _ hsub
    refine ⟨c, ε, y, a', b', h1, h2, h3, ?_, hready, htb', hb', hsub'⟩
    rcases hcase with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
    · refine Or.inl ⟨?_, hazero e2, e3⟩
      rcases ht.1.eq_or_lt with h0 | h0
      · exact h0.symm
      · exact absurd e1 (hpos h0).ne'
    · exact Or.inr ⟨hapos e1, halt e2, e3⟩

/-- **The reference line at every time** (group L's form): for each level `x`, the radial tip lifted to the strip and
stopped at any time up to the level where it is in the open strip satisfies `lineBefore`, for every field of the cut with
the given collar part. -/
theorem tip_lineBefore (p : PairParameters) (I : AnnularCut) (hp : p.good) (hI : I.marked)
    (hs : I.separated) (ht : TipRead I) (x : ℝ) (hx : x ∈ Ioo 0 I.modulus)
    (L : CircleWord → Measure DiskPair) (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L) :
    ∀ᵐ y ∂L (refWord p I), ∃ τ : ℝ≥0, 0 < τ ∧ ∃ Pt : ℝ≥0 → ℂ, ContinuousOn Pt (Icc 0 τ) ∧
      (∀ u ≤ τ, (Pt u).re ∈ Icc 0 x ∧ (0 < (Pt u).re → Pt u ∈ I.openStrip ∧ stubMap I (Pt u) = radialTip y.1.W u)) ∧
      (∀ u ≤ τ, ‖radialTip y.1.W u‖ < 1 → 0 < (Pt u).re) ∧ (Pt τ).re = x ∧
      ∀ h : Fld I.window, restrictField (collar I (mid I x)) h = toCollar p I (mid I x) y.2 →
        ∀ u ≤ τ, 0 < u → 0 < (Pt u).re →
          I.lineBefore p h false (Curve.ofFun fun s => pt (Pt (s.toNNReal * u))) ∧
            Driven I (Curve.ofFun fun s => pt (Pt (s.toNNReal * u))) := by
  have ha := ref_ordered p I hp hI hs ht
  obtain ⟨hc, -⟩ := hL.2 (refWord p I) ha
  have h1 : (L (refWord p I)).map Prod.fst = radial p.q 0 (refWord p I) := by
    simpa only [zero_div] using hc.1
  obtain ⟨G, hG, hline⟩ := ref_line p I hp hI hs ht x hx
  have hline' : ∀ᵐ y ∂L (refWord p I), RefLine I x y.1 (G y.1) := by
    refine ae_of_ae_map (p := fun r => RefLine I x r (G r)) measurable_fst.aemeasurable ?_
    rw [h1]; exact hline
  filter_upwards [hline', ref_follows p I hp hI hs ht x hx L hL] with y hy hf
  have hfl := hf (G y.1) hy
  obtain ⟨-, h0, -, h4, h5, -, ⟨e, -, hg, hst, t, htt, hj⟩, τ, hτ, Pt, hPc, hPi, hPu, htip, -, hAe⟩ := hy
  set F : ℝ → Sph := fun s => pt (Pt (s.toNNReal * τ)) with hF
  have hτ' : (0 : ℝ) < τ := by exact_mod_cast hτ
  have hmulτ : ∀ v ∈ unitInterval, v.toNNReal * τ ≤ τ := fun v hv =>
    mul_le_of_le_one_left zero_le (Real.toNNReal_le_one.2 hv.2)
  have hFc : ContinuousOn F unitInterval :=
    OnePoint.continuous_coe.comp_continuousOn (hPc.comp
      (continuous_real_toNNReal.mul continuous_const).continuousOn fun v hv => ⟨zero_le, hmulτ v hv⟩)
  have hFi : InjOn F unitInterval := by
    intro a ha' b hb' e'
    have h2 := hPi ⟨zero_le, hmulτ a ha'⟩ ⟨zero_le, hmulτ b hb'⟩ (OnePoint.coe_injective e')
    have h3 := congrArg NNReal.toReal (mul_right_cancel₀ hτ.ne' h2)
    rwa [Real.coe_toNNReal _ ha'.1, Real.coe_toNNReal _ hb'.1] at h3
  obtain ⟨φ, hm, hc', hI', hφ0, -, -, hrun, -, hstart, hfin, htr⟩ := ofFun_facts hFc hFi
  have z : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  have o : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  have hre : (Pt τ).re = x := by
    rw [hAe, hfin] at h5
    obtain ⟨w, hw, e'⟩ := h5
    have h2 : w = Pt τ := OnePoint.coe_injective (by
      rw [show Pt τ = Pt ((1 : ℝ).toNNReal * τ) by rw [Real.toNNReal_one, one_mul]]; exact e')
    exact h2 ▸ hw
  refine ⟨τ, hτ, Pt, hPc, fun u hu => ⟨(hPu u hu).1, fun h => ⟨((hPu u hu).2 h).1, ((hPu u hu).2 h).2.1⟩⟩, htip,
    hre, fun h hh u hu hu0 hpos => ?_⟩
  set σ : ℝ := (u : ℝ) / τ with hσd
  have hσ : σ ∈ Ioc (0 : ℝ) 1 :=
    ⟨div_pos (by exact_mod_cast hu0) hτ', (div_le_one hτ').2 (by exact_mod_cast hu)⟩
  have eA : (Curve.ofFun fun s => pt (Pt (s.toNNReal * u))) = Curve.ofFun fun s => F (σ * s) := by
    refine IGBlueprint.Lib.N46_1.ofFun_congr fun s hs' => ?_
    have h2 : (σ * s).toNNReal * τ = s.toNNReal * u := by
      apply NNReal.eq
      rw [NNReal.coe_mul, NNReal.coe_mul, Real.coe_toNNReal _ (mul_nonneg hσ.1.le hs'.1),
        Real.coe_toNNReal _ hs'.1, hσd]
      field_simp
    simp only [F, h2]
  have hmul : ∀ s ∈ unitInterval, σ * s ∈ unitInterval := fun s hs' =>
    ⟨mul_nonneg hσ.1.le hs'.1, mul_le_one₀ hσ.2 hs'.1 hs'.2⟩
  have hGc : ContinuousOn (fun s => F (σ * s)) unitInterval := hFc.comp (continuous_const_mul σ).continuousOn hmul
  have hGi : InjOn (fun s => F (σ * s)) unitInterval := fun a ha' b hb' e' =>
    mul_left_cancel₀ hσ.1.ne' (hFi (hmul a ha') (hmul b hb') e')
  obtain ⟨-, -, -, -, -, -, -, -, hS, hstart', hfin', htr'⟩ := ofFun_facts hGc hGi
  have hfinS : (Curve.ofFun fun s => F (σ * s)).finish ∈ I.strip := by
    rw [hfin', mul_one]
    have e' : F σ = pt (Pt u) := by
      have h2 : σ.toNNReal * τ = u := by
        apply NNReal.eq
        rw [NNReal.coe_mul, Real.coe_toNNReal _ hσ.1.le, hσd, div_mul_cancel₀ _ hτ'.ne']
      simp only [F, h2]
    rw [e']
    exact ⟨Pt u, ((hPu u hu).2 hpos).1, rfl⟩
  have htrS : (Curve.ofFun fun s => F (σ * s)).trace ⊆ I.strip ∪ I.base := by
    rw [htr']
    refine Subset.trans ?_ h4
    rw [hAe, htr]
    rintro _ ⟨s, hs', rfl⟩
    exact ⟨σ * s, hmul s hs', rfl⟩
  have hpre : (Curve.ofFun fun s => F (σ * s)).Prefix (G y.1) := by
    refine ⟨φ σ, hI' ⟨hσ.1.le, hσ.2⟩, ?_⟩
    have h2 := part_clock hFc hm.monotoneOn hc' hI' hrun z (s2 := σ) ⟨hσ.1.le, hσ.2⟩ hσ.1.le
    rw [hφ0] at h2
    rw [hAe, h2]
    exact IGBlueprint.Lib.N46_1.ofFun_congr fun s _ => by rw [zero_add, sub_zero]
  rw [eA]
  refine ⟨⟨hS, ?_, hfinS, htrS, follows_initial p I h false hFc hFi hσ ?_⟩,
    driven_prefix I hI _ _ hpre h0 h4 ⟨e, hg, hst, t, htt, hj⟩ hfinS⟩
  · rw [hstart', mul_zero, ← hstart, ← hAe]; exact h0
  · rw [← hAe]; exact hfl h hh

end IGBlueprint.QLines

#print axioms IGBlueprint.QLines.ray_transport
#print axioms IGBlueprint.QLines.disk_followed
#print axioms IGBlueprint.QLines.ref_follows
#print axioms IGBlueprint.QLines.follows_edge
#print axioms IGBlueprint.QLines.follows_inside
#print axioms IGBlueprint.QLines.stopped_unique
#print axioms IGBlueprint.QLines.point_mass
#print axioms IGBlueprint.QLines.exists_line
#print axioms IGBlueprint.QLines.transfer
#print axioms IGBlueprint.QLines.lines_driven
#print axioms IGBlueprint.QLines.ae_map_pair
#print axioms IGBlueprint.QLines.ref_glue
#print axioms IGBlueprint.QLines.ref_curve
#print axioms IGBlueprint.QLines.logPoint_domain
#print axioms IGBlueprint.QLines.line_reference_first
#print axioms IGBlueprint.QLines.tip_lineBefore

#print axioms IGBlueprint.QLines.lines_nested
