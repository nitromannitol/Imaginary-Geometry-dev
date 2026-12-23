import IGBlueprint.S77OrderedData
import IGBlueprint.Lib.N79_1Standard
import IGBlueprint.S76LimitData
import IGBlueprint.S29ConesData
import IGBlueprint.S29BanksData
import IGBlueprint.S30AccessData
import IGBlueprint.S60ShoreData
import IGBlueprint.Lib.N79_1CrossMeas
import IGBlueprint.Lib.N79_1FieldCode
import IGBlueprint.Lib.N79_1ImageAe
import IGBlueprint.Lib.N79_1RingMarked
import IGBlueprint.Lib.N30_2Trace

section File_S77OrderedData
-- the rest of this section is `IGBlueprint.S77OrderedData` of the tree
noncomputable section
open Set
namespace IGBlueprint

/-- Time on `A` of the tip of the outer stub. -/
def outerTime (A : Curve) (t : ℝ) :=
  A.firstTime {invert (pt ((coordinateRay (invertedReverse A)).η t))}

end IGBlueprint
end
end File_S77OrderedData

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
    (hI : I.marked) (hs : I.separated) :
    ∀ P Q : Measure DirectedPair, I.twoRules p P → I.twoRules p Q → P = Q := by
  sorry

theorem n78_1 (p : PairParameters) (P : Measure DirectedPair)
    (hp : p.good) (hP : OrderedResampling p P) :
    ∃ N : ℕ, ∀ s t : ℚ, s ≤ -(N : ℚ) → t ≤ -(N : ℚ) →
      let F := fun x : DirectedPair => retainedPair x.1 s t
      let J := P.restrict {x | singleEnds x.1 s t}
      ∃ (R : ℕ → Measure OuterTrial) (L : ℕ → (Curve × Curve × ℤ) → Measure OuterTrial),
        (∀ n, (R n).map OuterTrial.full = J ∧ OuterTrial.observationKernel p (R n) ∧
          Given (R n) (fun x => F x.full) id (L n)) ∧
        ∀ᵐ z ∂J.map F, ∃ n, 0 < L n z {x | x.success} := by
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
  Conditional (I.gaussian p) (I.unselectedGrowth p s) id fun J R => J.separated →
    (∀ᵐ h ∂ R, (I.crossing (I.experiment p h) ↔
      J.crossing (J.experiment p (restrictField J.window h)))) ∧
    ∀ u ∈ Ioo 0 s, ∀ᵐ h ∂ R,
      I.unselectedGrowth p u h = J.unselectedGrowth p u (restrictField J.window h)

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

/-! ## 79.1, `growthMeasurable`: the root over named pieces (igc-c3)

Every piece is a `Prop` below; `growth_measurable` proves the frozen statement from them. They are meant at `p.good`. -/

namespace IGBlueprint.QMeas

open IGBlueprint MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

/-- s4: the line continues the generated ray of the stub. -/
def Driven (I : AnnularCut) (A : Curve) : Prop :=
  ∃ e : PlaneRay, e.generated ∧ I.stub = e.prefixTo I.time ∧
    ∃ t > I.time, I.stub.join (A.map (I.logPoint ∘ value)) = e.prefixTo t

/-- PIECE N (c1, `lineBefore_nested`). -/
def Nested (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, I.marked → I.separated → ∀ᵐ h ∂I.gaussian p,
    ∀ A A', I.lineBefore p h false A → I.lineBefore p h false A' → A.Prefix A' ∨ A'.Prefix A

/-- PIECE U (c1, `graphAt_unique`). -/
def GraphUnique (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, I.marked → I.separated → ∀ᵐ h ∂I.gaussian p,
    ∀ s A A', I.graphAt p h s A → I.graphAt p h s A' → A = A'

/-- PIECE D (s4, the lines). -/
def DrivenLines (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, I.marked → I.separated → ∀ᵐ h ∂I.gaussian p,
    ∀ A, I.lineBefore p h false A → Driven I A

/-- PIECE G (`growth_det`, tasks/79.1/GrowthDetRoot; its three open pieces are s2's). -/
def Determined (p : PairParameters) : Prop :=
  ∀ (I J J' : AnnularCut) (h : Fld I.window) (u : ℝ) (A A' : Curve), I.marked → I.separated →
    I.lineBefore p h false A → I.lineBefore p h false A' → Driven I A → Driven I A' →
    (A.Prefix A' ∨ A'.Prefix A) → I.growthCut A u J → I.growthCut A' u J' → J = J'

/-- PIECE E: two other conjuncts of `n79_1` (its first and its last). -/
def Exists79 (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, I.marked → I.separated →
    I.twoGraphs p (I.experiment p) ∧ ∀ s ∈ Ioo 0 I.modulus, I.grows p s (I.unselectedGrowth p s)

/-- PIECE X: the success event is an event (up to a null set). -/
def CrossNull (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, I.marked → I.separated →
    NullMeasurableSet {h | I.crossing (I.experiment p h)} (I.gaussian p)

/-- PIECE C (the long one): one field space `H` for all windows, the Gaussian law of a cut as a kernel into it, and the
two relations "some growth cut lies in `B`" and "the two lines cross" equal to Borel sets, law by law. -/
def FieldCode (p : PairParameters) (R : Measure (AnnularCut × ℝ)) : Prop :=
  ∃ (H : Type) (_ : MeasurableSpace H) (dec : (I : AnnularCut) → H → Fld I.window) (κ : Kernel (AnnularCut × ℝ) H),
    IsMarkovKernel κ ∧
    (∀ᵐ z ∂ R, AEMeasurable (dec z.1) (κ z) ∧ (κ z).map (dec z.1) = z.1.gaussian p) ∧
    (∀ B : Set AnnularCut, MeasurableSet B → ∃ T : Set ((AnnularCut × ℝ) × H), MeasurableSet T ∧
      ∀ᵐ z ∂ R, ∀ᵐ x ∂κ z, ((z, x) ∈ T ↔ ∃ J ∈ B, z.1.grownIn p (dec z.1 x) z.2 J)) ∧
    ∃ T : Set ((AnnularCut × ℝ) × H), MeasurableSet T ∧
      ∀ᵐ z ∂ R, ∀ᵐ x ∂κ z, ((z, x) ∈ T ↔ ∃ A : DirectedPair,
        z.1.graphAt p (dec z.1 x) false A.1 ∧ z.1.graphAt p (dec z.1 x) true A.2 ∧ z.1.crossing A)

set_option synthInstance.maxSize 1000 in
/-- Records78Check `outer_standard`. -/
theorem outer_standard : StandardBorelSpace OuterObservation :=
  Lib.N79_1Std.standard_of_observed
    (fun M : OuterObservation => (M.paths, M.receiverEnds, M.jumps, M.offsets, M.seeds, M.spots))
    (fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2⟩) (fun _ => rfl) (fun _ => rfl)

instance : StandardBorelSpace OuterObservation := outer_standard

set_option synthInstance.maxSize 1000 in
/-- Records78Check `cut_standard`. -/
theorem cut_standard : StandardBorelSpace AnnularCut :=
  Lib.N79_1Std.standard_of_observed
    (fun I : AnnularCut => (I.outer, I.stub, I.time, I.modulus, I.driver, I.force))
    (fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2⟩) (fun _ => rfl) (fun _ => rfl)

instance : StandardBorelSpace AnnularCut := cut_standard

/-- A family of probability measures whose values on every event are a.e. measurable is a.e. measurable. -/
theorem aemeasurable_of_apply {α β : Type*} [MeasurableSpace α] [mβ : MeasurableSpace β]
    [MeasurableSpace.CountablyGenerated β] {R : Measure α} {ν : α → Measure β}
    (hp : ∀ᵐ z ∂ R, IsProbabilityMeasure (ν z))
    (h : ∀ B : Set β, MeasurableSet B → ∃ g : α → ℝ≥0∞, Measurable g ∧ ∀ᵐ z ∂ R, ν z B = g z) :
    AEMeasurable ν R := by
  by_cases hR : R = 0
  · subst hR; exact aemeasurable_zero_measure
  have : (ae R).NeBot := ae_neBot.2 hR
  obtain ⟨z0, hz0⟩ := hp.exists
  let S := generateSetAlgebra (MeasurableSpace.countableGeneratingSet β)
  have hS : S.Countable := countable_generateSetAlgebra MeasurableSpace.countable_countableGeneratingSet
  have hgen : mβ = MeasurableSpace.generateFrom S := by
    rw [generateFrom_generateSetAlgebra_eq, MeasurableSpace.generateFrom_countableGeneratingSet]
  have hmS : ∀ s ∈ S, MeasurableSet s := fun s hs => by
    have := MeasurableSpace.measurableSet_generateFrom hs
    rwa [← hgen] at this
  choose g hg hge using fun s (hs : s ∈ S) => h s (hmS s hs)
  have hall : ∀ᵐ z ∂ R, IsProbabilityMeasure (ν z) ∧ ∀ s (hs : s ∈ S), ν z s = g s hs z :=
    hp.and ((ae_ball_iff hS).2 hge)
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hall)
  classical
  let G : α → Measure β := fun z => if z ∈ N then ν z0 else ν z
  have hgood : ∀ z, z ∉ N → IsProbabilityMeasure (ν z) ∧ ∀ s (hs : s ∈ S), ν z s = g s hs z :=
    fun z hz => by_contra fun hc => hz (hN hc)
  have : ∀ z, IsProbabilityMeasure (G z) := fun z => by
    by_cases hz : z ∈ N
    · simp only [G, if_pos hz]; exact hz0
    · simp only [G, if_neg hz]; exact (hgood z hz).1
  have hG : Measurable G := by
    refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure hgen
      (fun s hs t ht _ => isSetAlgebra_generateSetAlgebra.inter_mem hs ht) fun s hs => ?_
    have e : (fun z => G z s) = fun z => if z ∈ N then ν z0 s else g s hs z := by
      funext z
      by_cases hz : z ∈ N
      · simp only [G, if_pos hz]
      · simp only [G, if_neg hz]; exact (hgood z hz).2 s hs
    rw [e]
    exact Measurable.ite hNm measurable_const (hg s hs)
  refine ⟨G, hG, ?_⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with z hz
  simp only [G, if_neg hz]

/-- The constant curve of `lineOrConst` ends on the base, so it never crosses. -/
theorem ne_const_of_crossing {I : AnnularCut} (hI : I.marked) {A : DirectedPair} (h : I.crossing A) (s : Bool) :
    (if s then A.2 else A.1) ≠ Curve.const (I.start s) := by
  intro e
  have h1 := (h.1.1 s).2.2.1
  have h2 := (h.1.1 s).2.1
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hcf : (Curve.const (I.start s)).finish = I.start s := by
    unfold Curve.const
    have hraw : Curve.ofFun (fun _ : ℝ => I.start s) =
        Curve.ofRaw (ContinuousMap.const unitInterval (I.start s)) :=
      IGBlueprint.Lib.N17_2Chart.ofFun_eq fun _ => rfl
    rw [hraw, IGBlueprint.Lib.N4_3Rep.finish_ofRaw]; rfl
  rw [e, hcf] at h1
  obtain ⟨w, hw, hwe⟩ := h1
  cases s <;>
  · have := OnePoint.coe_injective hwe
    rw [this] at hw
    simp at hw
    linarith

/-- **`growthMeasurable` from the named pieces.** -/
theorem growth_measurable (p : PairParameters) (hN : Nested p) (hU : GraphUnique p) (hD : DrivenLines p)
    (hG : Determined p) (hE : Exists79 p) (hX : CrossNull p)
    (hC : ∀ R : Measure (AnnularCut × ℝ), IsFiniteMeasure R →
      (∀ᵐ z ∂ R, z.1.marked ∧ z.1.separated ∧ z.1.outer.matched p ∧ z.2 ∈ Ioo 0 z.1.modulus) → FieldCode p R) :
    AnnularCut.growthMeasurable p := by
  intro R hR hgood
  obtain ⟨H, _, dec, κ, hκ, hlaw, hgrow, T, hT, hTe⟩ := hC R hR hgood
  constructor
  · -- the growth law
    have hbase : ∀ᵐ z ∂ R, IsProbabilityMeasure (z.1.growthLaw p z.2) ∧
        ∀ B : Set AnnularCut, MeasurableSet B →
          z.1.growthLaw p z.2 B = κ z {x | ∃ J ∈ B, z.1.grownIn p (dec z.1 x) z.2 J} := by
      filter_upwards [hgood, hlaw] with z hz ⟨hdec, hmap⟩
      obtain ⟨hF, hin, -⟩ := (hE z.1 hz.1 hz.2.1).2 z.2 hz.2.2.2
      set F := z.1.unselectedGrowth p z.2 with hFdef
      have hμ : IsProbabilityMeasure (z.1.gaussian p) := by
        rw [← hmap]; infer_instance
      have hlawF : z.1.growthLaw p z.2 = (z.1.gaussian p).map F := rfl
      refine ⟨by rw [hlawF]; infer_instance, fun B hB => ?_⟩
      have huniq : ∀ᵐ h ∂z.1.gaussian p, z.1.grownIn p h z.2 (F h) ∧
          ∀ J, z.1.grownIn p h z.2 J → J = F h := by
        filter_upwards [hin, hN z.1 hz.1 hz.2.1, hD z.1 hz.1 hz.2.1] with h h1 hn hd
        refine ⟨h1, fun J hJ => ?_⟩
        obtain ⟨A, hA, hc⟩ := hJ
        obtain ⟨A', hA', hc'⟩ := h1
        exact hG z.1 J (F h) h z.2 A A' hz.1 hz.2.1 hA hA' (hd A hA) (hd A' hA') (hn A A' hA hA') hc hc'
      rw [← hmap] at huniq hF
      have hx := ae_of_ae_map hdec huniq
      rw [hlawF, Measure.map_apply_of_aemeasurable (hmap ▸ hF) hB, ← hmap,
        Measure.map_apply₀ hdec (hF.nullMeasurable hB)]
      apply measure_congr
      filter_upwards [hx] with x ⟨h1, h2⟩
      refine propext ⟨fun hFB => ⟨_, hFB, h1⟩, fun ⟨J, hJB, hJ⟩ => ?_⟩
      show F (dec z.1 x) ∈ B
      exact h2 J hJ ▸ hJB
    refine aemeasurable_of_apply (hbase.mono fun z h => h.1) fun B hB => ?_
    obtain ⟨S, hS, hSe⟩ := hgrow B hB
    refine ⟨fun z => κ z (Prod.mk z ⁻¹' S), Kernel.measurable_kernel_prodMk_left hS, ?_⟩
    filter_upwards [hbase, hSe] with z h1 h2
    rw [h1.2 B hB]
    apply measure_congr
    filter_upwards [h2] with x hx
    exact propext hx.symm
  · -- the success probability
    refine ⟨fun z => κ z (Prod.mk z ⁻¹' T), Kernel.measurable_kernel_prodMk_left hT, ?_⟩
    filter_upwards [hgood, hlaw, hTe] with z hz ⟨hdec, hmap⟩ h2
    have htwo := (hE z.1 hz.1 hz.2.1).1
    have hiff : ∀ᵐ h ∂z.1.gaussian p, z.1.crossing (z.1.experiment p h) ↔
        ∃ A : DirectedPair, z.1.graphAt p h false A.1 ∧ z.1.graphAt p h true A.2 ∧ z.1.crossing A := by
      filter_upwards [htwo.2, hU z.1 hz.1 hz.2.1] with h hl hu
      constructor
      · intro hc
        refine ⟨_, ?_, ?_, hc⟩
        · exact hl.1.resolve_right fun e => ne_const_of_crossing hz.1 hc false e.1
        · exact hl.2.resolve_right fun e => ne_const_of_crossing hz.1 hc true e.1
      · rintro ⟨A, h0, h1, hc⟩
        have e0 : (z.1.experiment p h).1 = A.1 := by
          rcases hl.1 with g | g
          · exact hu _ _ _ g h0
          · exact absurd h0 (g.2 _)
        have e1 : (z.1.experiment p h).2 = A.2 := by
          rcases hl.2 with g | g
          · exact hu _ _ _ g h1
          · exact absurd h1 (g.2 _)
        rwa [show z.1.experiment p h = A from Prod.ext e0 e1]
    have hnull := hX z.1 hz.1 hz.2.1
    rw [← hmap] at hiff hnull
    have hx := ae_of_ae_map hdec hiff
    show (z.1.gaussian p) {h | z.1.crossing (z.1.experiment p h)} = _
    rw [← hmap, Measure.map_apply₀ hdec hnull]
    apply measure_congr
    filter_upwards [hx, h2] with x h1 h3
    exact propext (h1.trans h3.symm)

end IGBlueprint.QMeas


namespace IGBlueprint.QMeas

open MeasureTheory ProbabilityTheory Set IGBlueprint.Lib
open scoped ENNReal

/-- The cuts that the field code is asked for. -/
def GoodCut (p : PairParameters) (I : AnnularCut) := I.marked ∧ I.separated ∧ I.outer.matched p

/-! The records of block Q are standard Borel, so no null measurability of "marked" is needed: a property of a
random cut that holds almost surely holds almost surely for its law (`N79_1Image.ae_map_of_standard`). -/

instance outerObservation_standard : StandardBorelSpace OuterObservation := by
  have h1 : StandardBorelSpace ((Bool → ℂ) × (Bool → ℂ × ℝ)) := inferInstance
  have h2 : StandardBorelSpace ((Bool → ℤ) × (Bool → ℂ) × (Bool → ℂ × ℝ)) := inferInstance
  have h3 : StandardBorelSpace (Marks × (Bool → ℤ) × (Bool → ℂ) × (Bool → ℂ × ℝ)) := inferInstance
  have h4 : StandardBorelSpace ((Bool → ℝ × ℝ) × Marks × (Bool → ℤ) × (Bool → ℂ) × (Bool → ℂ × ℝ)) :=
    inferInstance
  have h5 : StandardBorelSpace
      (DirectedPair × (Bool → ℝ × ℝ) × Marks × (Bool → ℤ) × (Bool → ℂ) × (Bool → ℂ × ℝ)) := inferInstance
  exact N79_1Std.standard_of_observed
    (fun M : OuterObservation => (M.paths,M.receiverEnds,M.jumps,M.offsets,M.seeds,M.spots))
    (fun x => ⟨x.1,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2⟩) (fun _ => rfl) (fun _ => rfl)

instance annularCut_standard : StandardBorelSpace AnnularCut :=
  N79_1Std.standard_of_observed
    (fun I : AnnularCut => (I.outer,I.stub,I.time,I.modulus,I.driver,I.force))
    (fun x => ⟨x.1,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2⟩) (fun _ => rfl) (fun _ => rfl)

instance planeField_standard : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn ⊤

instance outerTrial_standard : StandardBorelSpace OuterTrial :=
  N79_1Std.standard_of_observed
    (fun T : OuterTrial => (T.observation,T.data,T.auxiliary,T.crossing,T.full,T.field,T.test))
    (fun x => ⟨x.1,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2.1,x.2.2.2.2.2.2⟩)
    (fun _ => rfl) (fun _ => rfl)

/-- The form in which `grows_of`, `restarts_of` and `given_of` of the root of 79.1 use the marked cuts. -/
theorem cut_ae_of_law {α : Type*} [MeasurableSpace α] [StandardBorelSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {F : α → AnnularCut} (hF : AEMeasurable F μ) {P : AnnularCut → Prop}
    (h : ∀ᵐ x ∂μ, P (F x)) : ∀ᵐ J ∂μ.map F, P J :=
  N79_1Image.ae_map_of_standard hF h

/-- PIECE `LawCode`: the field law of a good cut is a probability, and the law of the coordinates of the
field depends measurably on the cut. -/
def LawCode (p : PairParameters) : Prop :=
  ∀ μ : Measure AnnularCut, IsFiniteMeasure μ → (∀ᵐ I ∂μ, GoodCut p I) →
    (∀ᵐ I ∂μ, IsProbabilityMeasure (I.gaussian p)) ∧
    AEMeasurable (fun I : AnnularCut => (I.gaussian p).map (N79_1Field.code I.window)) μ

/-- PIECE `EdgeAngle`: on marked cuts the edge angle has a version measurable in the cut and the height. -/
def EdgeAngleBorel : Prop :=
  ∀ μ : Measure AnnularCut, IsFiniteMeasure μ → (∀ᵐ I ∂μ, I.marked) →
    ∃ θ : AnnularCut × ℝ → ℝ, Measurable θ ∧ ∀ᵐ I ∂μ, ∀ y, θ (I, y) = I.edgeAngle y

/-- PIECE `GraphBorel`: a finished flow line is a measurable condition on the cut, the field and the curve. -/
def GraphBorel (p : PairParameters) : Prop :=
  ∀ μ : Measure AnnularCut, IsFiniteMeasure μ → (∀ᵐ I ∂μ, GoodCut p I) → ∀ s : Bool,
    ∃ T : Set ((AnnularCut × N79_1Field.Code) × Curve), MeasurableSet T ∧
      ∀ᵐ I ∂μ, ∀ᵐ h ∂I.gaussian p, ∀ A,
        (((I, N79_1Field.code I.window h), A) ∈ T ↔ I.graphAt p h s A)

/-- PIECE `GrowNull` (the Borel description of `grownIn`). -/
def GrowNull (p : PairParameters) : Prop :=
  ∀ ν : Measure ((AnnularCut × ℝ) × N79_1Field.Code), IsFiniteMeasure ν → (∀ᵐ y ∂ν, GoodCut p y.1.1) →
    ∀ B : Set AnnularCut, MeasurableSet B → NullMeasurableSet
      {y | ∃ J ∈ B, y.1.1.grownIn p (N79_1Field.decode y.1.1.window y.2) y.1.2 J} ν

theorem measurable_cut : Measurable (fun J : AnnularCut =>
    (J.outer, J.stub, J.time, J.modulus, J.driver, J.force)) := comap_measurable _

theorem measurable_outer_data : Measurable (fun M : OuterObservation =>
    (M.paths, M.receiverEnds, M.jumps, M.offsets, M.seeds, M.spots)) := comap_measurable _

theorem cut_modulus : Measurable (fun J : AnnularCut => J.modulus) := measurable_cut.snd.snd.snd.fst
theorem cut_driver : Measurable (fun J : AnnularCut => J.driver) := measurable_cut.snd.snd.snd.snd.fst
theorem cut_force : Measurable (fun J : AnnularCut => J.force) := measurable_cut.snd.snd.snd.snd.snd
theorem cut_ends : Measurable (fun J : AnnularCut => J.outer.receiverEnds) :=
  measurable_outer_data.snd.fst.comp measurable_cut.fst
theorem cut_offsets : Measurable (fun J : AnnularCut => J.outer.offsets) :=
  measurable_outer_data.snd.snd.snd.fst.comp measurable_cut.fst

/-- The height of the start of a line. -/
def startHeight (I : AnnularCut) (s : Bool) : ℝ := if s then I.force else I.driver

/-- Success, read through a version `θ` of the edge angle. -/
def CrossAt (I : AnnularCut) (θ : ℝ → ℝ) (A : DirectedPair) : Prop :=
  N79_1Cross.Cross I.modulus (fun s => (startHeight I s : ℂ) * Complex.I) I.force θ
    (fun s => fullTurn * I.outer.offsets s) (fun s => (I.outer.receiverEnds s).1)
    (fun s => (I.outer.receiverEnds s).2) A

theorem crossing_iff (I : AnnularCut) (θ : ℝ → ℝ) (hθ : ∀ y, θ y = I.edgeAngle y) (A : DirectedPair) :
    I.crossing A ↔ CrossAt I θ A := by
  obtain rfl : θ = I.edgeAngle := funext hθ
  exact Iff.rfl

theorem nm_crossAt {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {I : X → AnnularCut}
    (hI : Measurable I) {θ : AnnularCut × ℝ → ℝ} (hθ : Measurable θ)
    (ν : Measure (X × DirectedPair)) [IsFiniteMeasure ν] :
    NullMeasurableSet {w | CrossAt (I w.1) (fun y => θ (I w.1, y)) w.2} ν := by
  have hstart : ∀ s, Measurable fun x => startHeight (I x) s := fun s => by
    cases s
    · exact cut_driver.comp hI
    · exact cut_force.comp hI
  have hoff : ∀ s, Measurable fun x => fullTurn * ((I x).outer.offsets s : ℝ) := fun s =>
    (measurable_from_top.comp (((measurable_pi_apply s).comp cut_offsets).comp hI)).const_mul _
  refine N79_1Cross.nm_cross (m := fun x => (I x).modulus) (f := fun x => (I x).force)
    (q := fun x s => (startHeight (I x) s : ℂ) * Complex.I) (θ := fun x y => θ (I x, y))
    (off := fun x s => fullTurn * (I x).outer.offsets s)
    (lo := fun x s => ((I x).outer.receiverEnds s).1)
    (hi := fun x s => ((I x).outer.receiverEnds s).2) (cut_modulus.comp hI) (cut_force.comp hI)
    (fun s => (Complex.measurable_ofReal.comp (hstart s)).mul_const _) (fun x s => by simp)
    (hθ.comp ((hI.comp measurable_fst).prodMk measurable_snd)) hoff
    (fun s => (((measurable_pi_apply s).comp cut_ends).comp hI).fst)
    (fun s => (((measurable_pi_apply s).comp cut_ends).comp hI).snd) ν

theorem ae_map_of_nm {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {f : α → β}
    {P : β → Prop} (hf : AEMeasurable f μ) (hP : NullMeasurableSet {y | P y} (μ.map f))
    (h : ∀ᵐ x ∂μ, P (f x)) : ∀ᵐ y ∂μ.map f, P y := by
  have hc : NullMeasurableSet {y | ¬ P y} (μ.map f) := hP.compl
  obtain ⟨t, hts, ht, hte⟩ := hc.exists_measurable_subset_ae_eq
  have h0 : μ (f ⁻¹' t) = 0 :=
    measure_mono_null (fun x (hx : f x ∈ t) (hPx : P (f x)) => hts hx hPx) (ae_iff.1 h)
  rw [ae_iff, ← measure_congr hte, Measure.map_apply_of_aemeasurable hf ht, h0]

/-- A null measurable set that holds fibrewise holds for the joint law. -/
theorem ae_compProd_of_nm {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    [SFinite μ] {κ : Kernel α β} [IsSFiniteKernel κ] {s : Set (α × β)}
    (hs : NullMeasurableSet s (μ ⊗ₘ κ)) (h : ∀ᵐ a ∂μ, ∀ᵐ b ∂κ a, (a, b) ∈ s) :
    ∀ᵐ x ∂μ ⊗ₘ κ, x ∈ s := by
  have e := hs.toMeasurable_ae_eq
  have h' := Measure.ae_ae_of_ae_compProd e.mem_iff
  have : ∀ᵐ x ∂μ ⊗ₘ κ, x ∈ toMeasurable (μ ⊗ₘ κ) s := by
    refine (Measure.ae_compProd_iff (measurableSet_toMeasurable _ _)).2 ?_
    filter_upwards [h, h'] with a h1 h2
    filter_upwards [h1, h2] with b h3 h4
    exact h4.2 h3
  filter_upwards [this, e.mem_iff] with x h1 h2
  exact h2.1 h1

/-- A null measurable set of the joint law has a measurable set that agrees with it fibrewise. -/
theorem exists_fibre_version {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    [SFinite μ] {κ : Kernel α β} [IsSFiniteKernel κ] {s : Set (α × β)}
    (hs : NullMeasurableSet s (μ ⊗ₘ κ)) :
    ∃ t, MeasurableSet t ∧ ∀ᵐ a ∂μ, ∀ᵐ b ∂κ a, ((a, b) ∈ t ↔ (a, b) ∈ s) :=
  ⟨_, measurableSet_toMeasurable _ _, Measure.ae_ae_of_ae_compProd hs.toMeasurable_ae_eq.mem_iff⟩

/-- The law of the field code, as a Markov kernel, together with the way back to the field. -/
theorem code_kernel (p : PairParameters) (hL : LawCode p)
    (R : Measure (AnnularCut × ℝ)) [IsFiniteMeasure R] (hR : ∀ᵐ z ∂R, GoodCut p z.1) :
    ∃ κ : Kernel (AnnularCut × ℝ) N79_1Field.Code, IsMarkovKernel κ ∧
      (∀ᵐ z ∂R, κ z = (z.1.gaussian p).map (N79_1Field.code z.1.window)) ∧
      ∀ᵐ z ∂R, ∀ {P : Fld z.1.window → N79_1Field.Code → Prop},
        (∀ᵐ h ∂z.1.gaussian p, P h (N79_1Field.code z.1.window h)) →
        ∀ᵐ x ∂κ z, P (N79_1Field.decode z.1.window x) x := by
  classical
  set μ := R.map Prod.fst with hμdef
  have hμ : ∀ᵐ I ∂μ, GoodCut p I :=
    N79_1Image.ae_map_of_standard measurable_fst.aemeasurable hR
  have back : ∀ {P : AnnularCut → Prop}, (∀ᵐ I ∂μ, P I) → ∀ᵐ z ∂R, P z.1 := fun h =>
    ae_of_ae_map measurable_fst.aemeasurable h
  obtain ⟨hprob, hκm⟩ := hL μ inferInstance hμ
  set κ0 := hκm.mk _ with hκ0def
  have hκ0 : Measurable κ0 := hκm.measurable_mk
  have hS : MeasurableSet {I | κ0 I univ = 1} :=
    measurableSet_eq_fun ((Measure.measurable_coe MeasurableSet.univ).comp hκ0) measurable_const
  let κ : Kernel (AnnularCut × ℝ) N79_1Field.Code :=
    ⟨fun z => if κ0 z.1 univ = 1 then κ0 z.1 else Measure.dirac 0,
      Measurable.ite (measurable_fst hS) (hκ0.comp measurable_fst) measurable_const⟩
  have hκ : IsMarkovKernel κ := ⟨fun z => by
    show IsProbabilityMeasure (if κ0 z.1 univ = 1 then κ0 z.1 else Measure.dirac 0)
    split_ifs with h
    · exact ⟨h⟩
    · infer_instance⟩
  have hae : ∀ᵐ z ∂R, κ z = (z.1.gaussian p).map (N79_1Field.code z.1.window) := by
    filter_upwards [back (hκm.ae_eq_mk.and hprob)] with z ⟨h1, h2⟩
    have := h2
    have hp : IsProbabilityMeasure ((z.1.gaussian p).map (N79_1Field.code z.1.window)) :=
      ⟨by rw [Measure.map_apply (N79_1Field.measurable_code _) MeasurableSet.univ, preimage_univ,
        measure_univ]⟩
    have h3 : κ0 z.1 univ = 1 := by
      have e : (z.1.gaussian p).map (N79_1Field.code z.1.window) = κ0 z.1 := h1
      rw [← e]
      exact measure_univ
    show (if κ0 z.1 univ = 1 then κ0 z.1 else Measure.dirac 0) = _
    rw [if_pos h3]
    exact h1.symm
  have read : ∀ᵐ z ∂R, ∀ {P : Fld z.1.window → N79_1Field.Code → Prop},
      (∀ᵐ h ∂z.1.gaussian p, P h (N79_1Field.code z.1.window h)) →
      ∀ᵐ x ∂κ z, P (N79_1Field.decode z.1.window x) x := by
    filter_upwards [hae] with z h1 P h
    rw [h1, (N79_1Field.embedding_code _).ae_map_iff]
    filter_upwards [h] with h hh
    rwa [N79_1Field.decode_code]
  exact ⟨κ, hκ, hae, read⟩

theorem fieldCode (p : PairParameters) (hL : LawCode p) (hA : EdgeAngleBorel)
    (hGr : GraphBorel p) (hN : GrowNull p) (hU : GraphUnique p) (R : Measure (AnnularCut × ℝ))
    [IsFiniteMeasure R] (hR : ∀ᵐ z ∂R, GoodCut p z.1) : FieldCode p R := by
  classical
  set μ := R.map Prod.fst with hμdef
  have hμ : ∀ᵐ I ∂μ, GoodCut p I :=
    N79_1Image.ae_map_of_standard measurable_fst.aemeasurable hR
  have back : ∀ {P : AnnularCut → Prop}, (∀ᵐ I ∂μ, P I) → ∀ᵐ z ∂R, P z.1 := fun h =>
    ae_of_ae_map measurable_fst.aemeasurable h
  obtain ⟨κ, hκ, hae, read⟩ := code_kernel p hL R hR
  refine ⟨N79_1Field.Code, inferInstance, fun I => N79_1Field.decode I.window, κ, hκ, ?_, ?_, ?_⟩
  · filter_upwards [hae] with z h1
    exact ⟨(N79_1Field.measurable_decode _).aemeasurable, by rw [h1]; exact N79_1Field.map_decode _ _⟩
  · intro B hB
    have hg : ∀ᵐ y ∂(R ⊗ₘ κ), GoodCut p y.1.1 := by
      refine ae_of_ae_map (p := fun z : AnnularCut × ℝ => GoodCut p z.1) measurable_fst.aemeasurable ?_
      rw [show (R ⊗ₘ κ).map Prod.fst = R from Measure.fst_compProd R κ]
      exact hR
    obtain ⟨T, hT, hTe⟩ := exists_fibre_version (hN (R ⊗ₘ κ) inferInstance hg B hB)
    exact ⟨T, hT, hTe⟩
  · obtain ⟨θ, hθ, hθe⟩ := hA μ inferInstance (hμ.mono fun I h => h.1)
    obtain ⟨T0, hT0, h0⟩ := hGr μ inferInstance hμ false
    obtain ⟨T1, hT1, h1⟩ := hGr μ inferInstance hμ true
    set G : Set (((AnnularCut × ℝ) × N79_1Field.Code) × DirectedPair) :=
      {w | ((w.1.1.1, w.1.2), w.2.1) ∈ T0 ∧ ((w.1.1.1, w.1.2), w.2.2) ∈ T1} with hGdef
    have hbase : Measurable fun w : ((AnnularCut × ℝ) × N79_1Field.Code) × DirectedPair =>
        (w.1.1.1, w.1.2) :=
      (measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
        (measurable_snd.comp measurable_fst)
    have hG : MeasurableSet G :=
      ((hbase.prodMk (measurable_fst.comp measurable_snd)) hT0).inter
        ((hbase.prodMk (measurable_snd.comp measurable_snd)) hT1)
    have hfib : ∀ᵐ z ∂R, ∀ᵐ x ∂κ z, ∀ A : DirectedPair, (((z, x), A) ∈ G ↔
        z.1.graphAt p (N79_1Field.decode z.1.window x) false A.1 ∧
          z.1.graphAt p (N79_1Field.decode z.1.window x) true A.2) ∧
        ∀ A' : DirectedPair, ((z, x), A) ∈ G → ((z, x), A') ∈ G → A = A' := by
      filter_upwards [read, back h0, back h1, hR] with z hr a0 a1 hz
      refine hr (P := fun h x => ∀ A : DirectedPair, (((z, x), A) ∈ G ↔
        z.1.graphAt p h false A.1 ∧ z.1.graphAt p h true A.2) ∧
        ∀ A' : DirectedPair, ((z, x), A) ∈ G → ((z, x), A') ∈ G → A = A') ?_
      filter_upwards [a0, a1, hU z.1 hz.1 hz.2.1] with h b0 b1 hu A
      have key : ∀ A : DirectedPair, ((z, N79_1Field.code z.1.window h), A) ∈ G ↔
          z.1.graphAt p h false A.1 ∧ z.1.graphAt p h true A.2 := fun A =>
        and_congr (b0 A.1) (b1 A.2)
      refine ⟨key A, fun A' g g' => ?_⟩
      have c := (key A).1 g
      have c' := (key A').1 g'
      exact Prod.ext (hu _ _ _ c.1 c'.1) (hu _ _ _ c.2 c'.2)
    have huniq : ∀ᵐ y ∂(R ⊗ₘ κ), ∀ A A', (y, A) ∈ G → (y, A') ∈ G → A = A' := by
      set U := {y : (AnnularCut × ℝ) × N79_1Field.Code | ∀ A A', (y, A) ∈ G → (y, A') ∈ G → A = A'}
        with hUdef
      have hUn : NullMeasurableSet U (R ⊗ₘ κ) := by
        have hbad : MeasurableSet {w : ((AnnularCut × ℝ) × N79_1Field.Code) × (DirectedPair × DirectedPair) |
            (w.1, w.2.1) ∈ G ∧ (w.1, w.2.2) ∈ G ∧ w.2.1 ≠ w.2.2} :=
          ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)) hG).inter
            (((measurable_fst.prodMk (measurable_snd.comp measurable_snd)) hG).inter
              (measurableSet_eq_fun (measurable_fst.comp measurable_snd)
                (measurable_snd.comp measurable_snd)).compl)
        refine (N79_1Cross.nm_exists (R ⊗ₘ κ) hbad).compl.congr (Filter.Eventually.of_forall fun y => ?_)
        refine propext ⟨fun h A A' g g' => by_contra fun ne => h ⟨(A, A'), g, g', ne⟩,
          fun h ⟨q, g, g', ne⟩ => ne (h _ _ g g')⟩
      refine ae_compProd_of_nm hUn ?_
      filter_upwards [hfib] with z h
      filter_upwards [h] with x hx A A'
      exact (hx A).2 A'
    have hnm : NullMeasurableSet {y | ∃ A, (y, A) ∈ G ∧
        (y, A) ∈ {w : ((AnnularCut × ℝ) × N79_1Field.Code) × DirectedPair |
          CrossAt w.1.1.1 (fun t => θ (w.1.1.1, t)) w.2}} (R ⊗ₘ κ) := by
      refine N79_1Field.nm_exists_unique (R ⊗ₘ κ) hG huniq fun ν hν => ?_
      exact nm_crossAt (I := fun y : (AnnularCut × ℝ) × N79_1Field.Code => y.1.1)
        (measurable_fst.comp measurable_fst) hθ ν
    obtain ⟨T, hT, hTe⟩ := exists_fibre_version hnm
    refine ⟨T, hT, ?_⟩
    filter_upwards [hTe, hfib, back hθe] with z a b c
    filter_upwards [a, b] with x a b
    refine a.trans (exists_congr fun A => ?_)
    show (((z, x), A) ∈ G ∧ CrossAt z.1 (fun t => θ (z.1, t)) A) ↔ _
    rw [(b A).1, ← crossing_iff z.1 _ c A, and_assoc]

/-- `CrossNull`: success is an event up to a null set. -/
theorem cross_null (p : PairParameters) (hA : EdgeAngleBorel)
    (hFL : ∀ I : AnnularCut, I.marked → I.separated → IsFiniteMeasure (I.gaussian p))
    (hE : Exists79 p) : CrossNull p := by
  intro I hm hs
  have := hFL I hm hs
  have hf : AEMeasurable (I.experiment p) (I.gaussian p) := (hE I hm hs).1.1
  obtain ⟨θ, hθ, hθe⟩ := hA (Measure.dirac I) inferInstance (by rw [ae_dirac_eq]; exact hm)
  have hθI : ∀ y, θ (I, y) = I.edgeAngle y := by rw [ae_dirac_eq] at hθe; exact hθe
  set ν := (I.gaussian p).map (I.experiment p) with hν
  have hsucc : NullMeasurableSet {A | I.crossing A} ν := by
    have h := nm_crossAt (X := Unit) (I := fun _ => I) measurable_const hθ
      (ν.map (Prod.mk ()))
    have h' := h.preimage (μa := ν) (f := Prod.mk ())
      ⟨measurable_prodMk_left, Measure.AbsolutelyContinuous.rfl⟩
    refine h'.congr (Filter.Eventually.of_forall fun A => propext ?_)
    exact (crossing_iff I _ hθI A).symm
  have e : (I.experiment p ⁻¹' toMeasurable ν {A | I.crossing A} : Set (Fld I.window)) =ᵐ[I.gaussian p]
      (I.experiment p ⁻¹' {A | I.crossing A} : Set (Fld I.window)) :=
    ae_of_ae_map hf hsucc.toMeasurable_ae_eq
  exact (hf.nullMeasurable (measurableSet_toMeasurable _ _)).congr e

/-- The field law of a cut and the joint law of the grown cut and the field depend measurably on the cut
and the level.  The field of `I` lives in a space that depends on `I`, so it is read through its
coordinates `N79_1Field.code`, which `N79_1Field.decode I.window` inverts. -/
theorem joint_law_measurable (p : PairParameters) (hN : Nested p) (hD : DrivenLines p)
    (hG : Determined p) (hE : Exists79 p) (hL : LawCode p) (hGw : GrowNull p)
    (R : Measure (AnnularCut × ℝ)) [IsFiniteMeasure R]
    (hR : ∀ᵐ z ∂R, GoodCut p z.1 ∧ z.2 ∈ Ioo 0 z.1.modulus) :
    AEMeasurable (fun z : AnnularCut × ℝ => (z.1.gaussian p).map (N79_1Field.code z.1.window)) R ∧
    AEMeasurable (fun z : AnnularCut × ℝ => (z.1.gaussian p).map fun h =>
      (z.1.unselectedGrowth p z.2 h, N79_1Field.code z.1.window h)) R := by
  classical
  by_cases hR0 : R = 0
  · subst hR0
    exact ⟨aemeasurable_zero_measure, aemeasurable_zero_measure⟩
  have : NeZero R := ⟨hR0⟩
  have : Nonempty AnnularCut := (Measure.nonempty_of_neZero R).map Prod.fst
  have hRg : ∀ᵐ z ∂R, GoodCut p z.1 := hR.mono fun _ h => h.1
  obtain ⟨κ, hκ, hae, read⟩ := code_kernel p hL R hRg
  refine ⟨⟨κ, κ.measurable, hae.mono fun z h => h.symm⟩, ?_⟩
  have hg : ∀ᵐ y ∂(R ⊗ₘ κ), GoodCut p y.1.1 := by
    refine ae_of_ae_map (p := fun z : AnnularCut × ℝ => GoodCut p z.1) measurable_fst.aemeasurable ?_
    rw [show (R ⊗ₘ κ).map Prod.fst = R from Measure.fst_compProd R κ]
    exact hRg
  set e := MeasurableSpace.mapNatBool AnnularCut with hedef
  have he : MeasurableEmbedding e := (MeasurableSpace.measurable_mapNatBool AnnularCut).measurableEmbedding
    (MeasurableSpace.injective_mapNatBool AnnularCut)
  set B : ℕ → Set AnnularCut := fun n => e ⁻¹' {f | f n = true} with hBdef
  have hB : ∀ n, MeasurableSet (B n) := fun n =>
    he.measurable (measurableSet_eq_fun (measurable_pi_apply n) measurable_const)
  choose T hT hTe using fun n =>
    exists_fibre_version (hGw (R ⊗ₘ κ) inferInstance hg (B n) (hB n))
  set G : (AnnularCut × ℝ) × N79_1Field.Code → AnnularCut :=
    fun y => he.invFun fun n => decide (y ∈ T n) with hGdef
  have hGm : Measurable G := by
    refine he.measurable_invFun.comp (measurable_pi_iff.2 fun n => measurable_to_bool ?_)
    have : (fun y => decide (y ∈ T n)) ⁻¹' {true} = T n := by ext y; simp
    rw [this]
    exact hT n
  have hk : Measurable fun z => (κ z).map (Prod.mk z) := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp_rw [Measure.map_apply measurable_prodMk_left hs]
    exact Kernel.measurable_kernel_prodMk_left hs
  have hf : Measurable fun y : (AnnularCut × ℝ) × N79_1Field.Code => (G y, y.2) :=
    hGm.prodMk measurable_snd
  refine ⟨fun z => ((κ z).map (Prod.mk z)).map (fun y => (G y, y.2)),
    (Measure.measurable_map _ hf).comp hk, ?_⟩
  filter_upwards [hR, hae, read, ae_all_iff.2 hTe] with z hz h1 hr hTz
  have huniq : ∀ᵐ h ∂z.1.gaussian p,
      z.1.grownIn p h z.2 (z.1.unselectedGrowth p z.2 h) ∧
        ∀ J, z.1.grownIn p h z.2 J → J = z.1.unselectedGrowth p z.2 h := by
    obtain ⟨-, hin, -⟩ := (hE z.1 hz.1.1 hz.1.2.1).2 z.2 hz.2
    filter_upwards [hin, hN z.1 hz.1.1 hz.1.2.1, hD z.1 hz.1.1 hz.1.2.1] with h h1 hn hd
    refine ⟨h1, fun J hJ => ?_⟩
    obtain ⟨A, hA, hc⟩ := hJ
    obtain ⟨A', hA', hc'⟩ := h1
    exact hG z.1 J _ h z.2 A A' hz.1.1 hz.1.2.1 hA hA' (hd A hA) (hd A' hA') (hn A A' hA hA') hc hc'
  have hux := hr (P := fun h _ => z.1.grownIn p h z.2 (z.1.unselectedGrowth p z.2 h) ∧
    ∀ J, z.1.grownIn p h z.2 J → J = z.1.unselectedGrowth p z.2 h) huniq
  have hGF : ∀ᵐ x ∂κ z, G (z, x) = z.1.unselectedGrowth p z.2 (N79_1Field.decode z.1.window x) := by
    filter_upwards [hux, ae_all_iff.2 hTz] with x ⟨hin, huq⟩ hx
    set F := z.1.unselectedGrowth p z.2 (N79_1Field.decode z.1.window x) with hF
    have : (fun n => decide ((z, x) ∈ T n)) = e F := by
      funext n
      have h2 : (z, x) ∈ T n ↔ e F n = true := by
        refine (hx n).trans ⟨?_, fun h => ⟨F, h, hin⟩⟩
        rintro ⟨J, hJB, hJ⟩
        exact huq J hJ ▸ hJB
      rw [Bool.eq_iff_iff, decide_eq_true_iff]
      exact h2
    show he.invFun (fun n => decide ((z, x) ∈ T n)) = F
    rw [this]
    exact he.leftInverse_invFun F
  have hback : ∀ᵐ h ∂z.1.gaussian p,
      G (z, N79_1Field.code z.1.window h) = z.1.unselectedGrowth p z.2 h := by
    rw [h1, (N79_1Field.embedding_code _).ae_map_iff] at hGF
    filter_upwards [hGF] with h hh
    rwa [N79_1Field.decode_code] at hh
  have hcode := N79_1Field.measurable_code z.1.window
  rw [Measure.map_map hf measurable_prodMk_left, h1,
    Measure.map_map (hf.comp measurable_prodMk_left) hcode]
  refine Measure.map_congr (hback.mono fun h hh => ?_)
  exact Prod.ext hh.symm rfl

/-- Lemma `growth-measurable` with the field code supplied. -/
theorem growth_measurable_of_pieces (p : PairParameters) (hN : Nested p) (hU : GraphUnique p)
    (hD : DrivenLines p) (hG : Determined p) (hE : Exists79 p) (hL : LawCode p)
    (hA : EdgeAngleBorel) (hGr : GraphBorel p) (hGw : GrowNull p)
    (hFL : ∀ I : AnnularCut, I.marked → I.separated → IsFiniteMeasure (I.gaussian p)) :
    AnnularCut.growthMeasurable p :=
  growth_measurable p hN hU hD hG hE (cross_null p hA hFL hE) fun R hR hgood =>
    haveI := hR
    fieldCode p hL hA hGr hGw hU R (hgood.mono fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩)

section EdgeAngle
open Filter
open scoped Topology

theorem zero_mem_fill (I : AnnularCut) (hI : I.marked) : pt 0 ∈ I.fill := by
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

/-- PIECE `EdgeAngleBorel`, proved. -/
theorem edgeAngle_borel : EdgeAngleBorel := by
  intro μ _ hμ
  have hp : Measurable (fun I : AnnularCut => I.outer.paths) := measurable_outer_data.fst.comp measurable_cut.fst
  have ha : Measurable (fun I : AnnularCut => I.outer.paths.1) := hp.fst
  have hb : Measurable (fun I : AnnularCut => I.outer.paths.2) := hp.snd
  have hc : Measurable (fun I : AnnularCut => I.stub) := measurable_cut.snd.fst
  obtain ⟨θ, hθ, h⟩ := IGBlueprint.Lib.N79_1RingCode.exists_edge_code ha hb hc cut_modulus
  refine ⟨θ, hθ, hμ.mono fun I hI y => ?_⟩
  obtain ⟨hgood, hfill, hfc, hs, hm, -, -, -, hfits⟩ := id hI
  obtain ⟨h1, -, h0, hD, hre, him, -⟩ := hgood
  have hpole : pole ∈ IGBlueprint.Lib.N79_1Disk.cut (fun I : AnnularCut => I.outer.paths.1)
      (fun I => I.outer.paths.2) I := Or.inl ⟨1, ⟨zero_le_one, le_rfl⟩, h1⟩
  obtain ⟨f, κ, hG, he⟩ := IGBlueprint.Lib.N79_1RingMarked.exists_code (fun I : AnnularCut => I.outer.paths.1)
    (fun I => I.outer.paths.2) (fun I => I.stub) (fun I => I.modulus) I I.outer.diskChart I.map hpole h0 hD
    hre him hs (zero_mem_fill I hI) hfill hfc hm hfits.1 hfits.2.2
  rw [h I f κ hG y, he y]
  rfl

end EdgeAngle

end IGBlueprint.QMeas

#print axioms IGBlueprint.QMeas.fieldCode
#print axioms IGBlueprint.QMeas.cross_null
#print axioms IGBlueprint.QMeas.joint_law_measurable
#print axioms IGBlueprint.QMeas.growth_measurable_of_pieces

#print axioms IGBlueprint.QMeas.edgeAngle_borel
#print axioms IGBlueprint.Lib.N79_1Ring.RingGood.unique
#print axioms IGBlueprint.Lib.N79_1Edge.edge_eq_approx
