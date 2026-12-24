import IGBlueprint.S77OrderedData
import IGBlueprint.Lib.N79_1ImageAe
import IGBlueprint.Lib.N79_1FieldCode
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.CurveMeas
import IGBlueprint.Lib.N5_4PrefixLanding
import IGBlueprint.Lib.N21_2Projective
import IGBlueprint.Lib.N27_1PrefixState
import QuantumZipper.Proofs.Probability.BMExistence
import QuantumZipper.Proofs.Probability.BrownianPathMeas
import IGBlueprint.S76LimitData
import IGBlueprint.S29ConesData
import IGBlueprint.S29BanksData
import IGBlueprint.S30AccessData
import IGBlueprint.S60ShoreData

/-! The part S77OrderedData of BlockQ2 comes from the tree here, because N79_1FieldCode imports it (as in GrowRoot of 79.1). -/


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

section File_S79Gaussian

set_option autoImplicit false
noncomputable section Nc_S79Gaussian

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

theorem n79_1 (p : PairParameters) (I : AnnularCut) (hp : p.good)
    (hI : I.marked) (hs : I.separated) (hm : I.outer.matched p) :
    I.twoGraphs p (I.experiment p) ∧
      (∀ A, I.twoGraphs p A → A =ᵐ[I.gaussian p] I.experiment p) ∧
      0 < I.successProbability p ∧
      I.twoRules p (I.selected p) ∧
      (∀ R, I.twoRules p R → R = I.selected p) ∧
      (∀ R : Measure OuterTrial, OuterTrial.observationKernel p R →
        Given (normalize (R.restrict {x | x.test = true})) OuterTrial.data OuterTrial.crossing
          (fun J => J.selected p)) ∧
      AnnularCut.growthMeasurable p ∧
      ∀ s ∈ Ioo 0 I.modulus, I.grows p s (I.unselectedGrowth p s) ∧ I.restarts p s ∧ I.growsAlong p s := by
  sorry

end IGBlueprint

end Nc_S79Gaussian
end File_S79Gaussian

section File_S80ClockData

set_option autoImplicit false
noncomputable section Nc_S80ClockData

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
def AnnularCut.radius (I : AnnularCut) :=
  ‖deriv (localCoord I.outer.diskChart) 0‖

def logCapacity (K : Set ℂ) (t : ℝ) :=
  ∃ f, reciprocalDisk K t f

def GreenKernel (A : Window) :=
  Classical.epsilon fun G : ℂ → ℂ → ℝ =>
    (∀ z ∈ points A, Harmonic (points A \ {z}) (G z) ∧
      Tendsto (fun w => G z w+Real.log ‖w-z‖) (𝓝[≠] z)
        (𝓝 (Real.log (Classical.epsilon (InteractingSLE.IsConformalRadius (points A) z)))) ∧
      ∀ w ∈ frontier (points A), Tendsto (G z) (𝓝[points A] w) (𝓝 0)) ∧
    ∀ z w, z ∈ points A → w ∈ points A → z ≠ w → G z w = G w z

def greenEnergy (U : Window) (ν : Measure ℂ) :=
  ∫⁻ z, ∫⁻ w, if z = w then ⊤ else ENNReal.ofReal (GreenKernel U z w) ∂ν ∂ν

def annClockLaw (M : OuterObservation) (C : ℝ → AnnularCut) (a b : ℝ) :=
  (∀ t ∈ Icc a b, (C t).marked ∧ (C t).time = t ∧ (C t).outer = M) ∧
  (∀ t u, t ∈ Icc a b → u ∈ Icc a b → t < u → (C t).stub.StrictPrefix (C u).stub) ∧
  ∃ A > 0, ∀ t u, t ∈ Icc a b → u ∈ Icc a b → t < u →
    0 < (C t).modulus-(C u).modulus ∧ (C t).modulus-(C u).modulus ≤ A*(u-t)

def AnnularCut.regularFor (I : AnnularCut) (A B : Curve) :=
  I.separated ∧ markedPrefix I A ∧ I.stub.finish ∉ B.trace

def OuterObservation.diskMean (p : PairParameters) (M : OuterObservation) :=
  Classical.epsilon fun h : ℂ → ℝ =>
    Harmonic D h ∧ (∃ L, ∀ z ∈ D, |h z| ≤ L) ∧
      ∀ y ∈ Ioo 0 fullTurn, y ∉ M.boundary.changes → Tendsto h (𝓝[D] (cis y))
        (𝓝 (M.boundary.value y + AnnularCut.γ p*y))

def AnnularCut.diskField (_p : PairParameters) (I : AnnularCut) (h : Fld I.window) :=
  let F := localCoord I.outer.diskChart
  pullAdd (win (D ∩ (pt ∘ F) ⁻¹' I.region)) F (fun _ => 0) h

def fixedCircle (p : PairParameters) (I : AnnularCut) (a : ℝ) (h : Fld I.window) :=
  fieldCircle (I.diskField p h) 0 a - I.outer.diskMean p 0

def testCircle (I : AnnularCut) (a : ℝ) :=
  I.fill ⊆ I.outer.diskChart '' (pt '' Metric.ball (0 : ℂ) a)

end IGBlueprint

end Nc_S80ClockData
end File_S80ClockData

section File_S80Clock

set_option autoImplicit false
noncomputable section Nc_S80Clock

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
theorem n80_1 (p : PairParameters) (hp : p.good) (M : OuterObservation) (hM : M.good) (hm : M.matched p) :
    (∃ c s₀, 0 < c ∧ ∀ I : AnnularCut, I.marked → I.outer = M → s₀ ≤ I.modulus →
      let K := pt ⁻¹' I.fill
      let U := win (pt ⁻¹' M.region)
      |I.modulus+I.time-Real.log I.radius| ≤ c*Real.exp I.time ∧
      Metric.diam ((localCoord (InverseOn M.diskChart disc)) '' K) ≤ 8*Real.exp (-I.modulus) ∧
      ENNReal.ofReal I.modulus =
        sInf {v | ∃ ν : Measure ℂ, IsProbabilityMeasure ν ∧ ν Kᶜ = 0 ∧ v = greenEnergy U ν}) ∧
    (∀ (C : ℝ → AnnularCut) (a b : ℝ),
      (∀ t ∈ Icc a b, (C t).marked ∧ (C t).time = t ∧ (C t).outer = M) →
      (∀ t u, t ∈ Icc a b → u ∈ Icc a b → t < u → (C t).stub.StrictPrefix (C u).stub) →
      annClockLaw M C a b ∧
        ∀ E ⊆ Icc a b, volume E = 0 → volume ((fun t => (C t).modulus) '' E) = 0) ∧
    ∀ I : AnnularCut, I.marked → I.separated → I.outer = M →
      ∀ᵐ s ∂(volume.restrict (Ioo 0 I.modulus)),
        ∀ᵐ h ∂I.gaussian p,
          let J := I.unselectedGrowth p s h
          J.separated ∧ J.stub.finish ∉ I.fill ∧
            ∀ A, I.lineBefore p h false A → ((A.map (I.logPoint ∘ value)).times J.stub.finish).encard ≤ 1 := by
  sorry

theorem n80_2 (p : PairParameters) (hp : p.good) (M : OuterObservation) (hM : M.good) (hm : M.matched p)
    (a : ℝ) (ha : a ∈ Ioo 0 1) :
    let L := Real.log a⁻¹
    ∃ s₀ > L, ∀ I : AnnularCut, I.marked → I.separated → I.outer = M →
      s₀ ≤ I.modulus → testCircle I a →
      NormalAt ((I.gaussian p).map (fixedCircle p I a))
        (L*I.slope p) (L-L^2/I.modulus) ∧
      (∀ s ∈ Ioo s₀ I.modulus,
        (∀ᵐ J ∂I.growthLaw p s, testCircle J a ∧ J.separated) →
        NormalAt ((I.growthLaw p s).map (fun J => J.slope p-I.slope p)) 0
          (s⁻¹-I.modulus⁻¹)) ∧
      ∀ F : Fld I.window → AnnularCut, AEMeasurable F (I.gaussian p) →
        (∀ᵐ h ∂I.gaussian p, I.grownIn p h (F h).modulus (F h) ∧
          (F h).modulus ∈ Icc (I.modulus-2) I.modulus ∧ testCircle (F h) a) →
        Conditional (I.gaussian p) F id
          (fun J R => HasLawOn R (restrictField J.window) (J.gaussian p)) →
        2 < I.modulus →
        (∫ h, ((F h).slope p-I.slope p)^2 ∂I.gaussian p) ≤
          (I.modulus-2)⁻¹-I.modulus⁻¹ := by
  sorry

theorem n80_3 (p : PairParameters) (hp : p.good) (M : OuterObservation) (hM : M.good) (hm : M.matched p) :
    ∃ s₀, ∀ a b C : ℝ, s₀ ≤ a → a ≤ b → 0 ≤ C →
      ∃ ε > (0 : ℝ≥0∞), ∀ I : AnnularCut,
        I.marked → I.separated → I.outer = M → I.modulus ∈ Icc a b →
        |I.slope p| ≤ C → ε ≤ I.successProbability p := by
  sorry

end IGBlueprint

end Nc_S80Clock
end File_S80Clock

section File_S80EntranceData

set_option autoImplicit false
noncomputable section Nc_S80EntranceData

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
def selectedTransitions (p : PairParameters) (M : OuterObservation)
    (s : ℕ → ℝ) (μ : ℕ → Measure AnnularCut) :=
  StrictMono s ∧ Tendsto s atTop atTop ∧
    (∀ n, IsProbabilityMeasure (μ n) ∧
      ∀ᵐ I ∂μ n, I.marked ∧ I.separated ∧ I.outer = M ∧ I.modulus = s n ∧
        0 < I.successProbability p ∧
        ∀ i < n, ∀ᵐ J ∂I.growthLaw p (s i), J.marked ∧ J.separated) ∧
    ∀ i n, i < n →
      μ i = Measure.bind (μ n) (fun I =>
        (I.growthLaw p (s i)).withDensity
          (fun J => J.successProbability p / I.successProbability p))

def removeSelection (p : PairParameters) (μ : Measure AnnularCut) :=
  μ.withDensity fun I => (I.successProbability p)⁻¹

abbrev markedHistory (M : OuterObservation) := (ℕ → AnnularCut) × Fld (win (pt ⁻¹' (M.region \ {pt 0})))

def gaussianSteps (p : PairParameters) (s : ℕ → ℝ)
    (ζ : Measure ℝ) (R : Measure (ℕ → AnnularCut)) :=
  let C := fun (I : ℕ → AnnularCut) n => (I n).slope p
  let c := fun I => limUnder atTop (C I)
  (∀ᵐ I ∂ R, Tendsto (C I) atTop (𝓝 (c I))) ∧ R.map c = ζ ∧
    ∀ n (f : ℝ × (Fin (n+1) → ℝ) → ℝ≥0∞), Measurable f →
      (∫⁻ I, f (c I,fun i => C I i) ∂ R) =
        ∫⁻ b, ∫⁻ X, f (b,fun i => b+X ((s i)⁻¹.toNNReal))
          ∂Classical.epsilon (fun P : Measure (ℝ≥0 → ℝ) =>
            ∃ (N : Experiment) (B : ℝ≥0 → N.space → ℝ),
              IsBrownianReal B N.law ∧ HasLawOn N.law (fun ω u => B u ω) P) ∂ζ

def unselectedEntrance (p : PairParameters) (M : OuterObservation)
    (s : ℕ → ℝ) (μ : ℕ → Measure AnnularCut) (R : Measure (markedHistory M)) :=
  let I := fun (x : markedHistory M) n => x.1 n
  let h := fun (x : markedHistory M) => x.2
  let ν := fun n => removeSelection p (μ n)
  (∀ n, R.map (fun x => I x n) = ν n ∧
    (∀ C : ℝ, (ν n) {J | |J.slope p| ≤ C} < ⊤) ∧
    Conditional R (fun x => I x n) id
      (fun J Q => HasLawOn Q (fun x => restrictField J.window (h x)) (J.gaussian p))) ∧
  (∀ i n, i < n → Given R (fun x => I x n) (fun x => I x i) (fun J => J.growthLaw p (s i))) ∧
  (∀ᵐ x ∂ R, (∀ n, (I x n).modulus = s n) ∧
    (⋃ n, (I x n).region) = M.region \ {pt 0} ∧
    ∀ i n, i < n → (I x n).stub.StrictPrefix (I x i).stub) ∧
  (∀ n, (R.withDensity (fun x => (I x n).successProbability p)).map (fun x => I x n) = μ n)

def annularLimit (p : PairParameters) (x : ℕ → AnnularCut) :=
  limUnder atTop (fun n => (x n).slope p)

def OuterObservation.regularDisk (p : PairParameters) (M : OuterObservation) (c : ℝ) :=
  gffLaw dWin (fun z => M.diskMean p z+c*Real.log (‖z‖⁻¹))

def OuterObservation.diskFieldAtZero (_p : PairParameters) (M : OuterObservation)
    (h : Fld (win (pt ⁻¹' (M.region \ {pt 0})))) :=
  pullAdd (win (D \ {0})) (localCoord M.diskChart) (fun _ => 0) h

def AnnularCut.geometricRay (I : AnnularCut) :=
  Classical.epsilon fun e : PlaneRay => e.geometricTo I.time ∧ I.stub = e.prefixTo I.time

def durableInitial (p : PairParameters) (M : OuterObservation)
    (c t : ℝ) (P : Measure (markedHistory M)) :=
  let G := fun (x : markedHistory M) => ((x.1 0).geometricRay).prefixTo t
  (∀ᵐ x ∂P, Tendsto (fun n => (x.1 n).slope p) atTop (𝓝 c) ∧
    ∃ e : PlaneRay, e.geometricTo t ∧ e.prefixTo t = G x ∧
      ∀ n, (x.1 n).time ≤ t → (x.1 n).stub = e.prefixTo (x.1 n).time) ∧
  P.map G ≪ (wpLaw p.q p.ρ (-c/Real.sqrt p.q)).map (fun e => e.prefixTo t)

end IGBlueprint

end Nc_S80EntranceData
end File_S80EntranceData

section File_S80Entrance

set_option autoImplicit false
noncomputable section Nc_S80Entrance

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
theorem n80_4 (p : PairParameters) (M : OuterObservation) (hp : p.good) (hM : M.good) (hm : M.matched p) :
    ∃ s₀ : ℝ, ∀ (s : ℕ → ℝ) (μ : ℕ → Measure AnnularCut), s₀ ≤ s 0 →
      selectedTransitions p M s μ →
      ∃ R : Measure (markedHistory M), unselectedEntrance p M s μ R ∧
        ∃! ζ : Measure ℝ, (∀ c : ℝ, ζ (Icc (-c) c) < ⊤) ∧
          gaussianSteps p s ζ (R.map Prod.fst) := by
  sorry

/-- The reference on an initial segment includes its whole past
from minus infinity in physical log-capacity time. -/
theorem n80_5 (p : PairParameters) (M : OuterObservation) (hp : p.good) (hM : M.good) (hm : M.matched p)
    (s : ℕ → ℝ) (μ : ℕ → Measure AnnularCut) (hs : selectedTransitions p M s μ)
    (R : Measure (markedHistory M)) (h : unselectedEntrance p M s μ R)
    (ζ : Measure ℝ) (hζ : gaussianSteps p s ζ (R.map Prod.fst)) :
    let F := fun x : markedHistory M => annularLimit p x.1
    let V := win (D \ {0})
    ∃ L : ℝ → Measure (markedHistory M), R = Measure.bind ζ L ∧
      ∀ᵐ c ∂ζ,
        IsProbabilityMeasure (L c) ∧
        HasLawOn (L c) (fun x => M.diskFieldAtZero p x.2)
          ((M.regularDisk p c).map (restrictField V)) ∧
        (∀ n, Conditional (L c) (fun x => x.1 n) id
          (fun I J => HasLawOn J (fun x => restrictField I.window x.2) (I.gaussian p))) ∧
        ∃ t₀ : ℝ, ∀ t ≤ t₀,
          durableInitial p M c t (L c) ∧
          durableInitial p M c t (normalize ((L c).withDensity
            (fun x => (x.1 0).successProbability p))) ∧
          (∀ᵐ x ∂L c, F x = c) := by
  sorry

end IGBlueprint

end Nc_S80Entrance
end File_S80Entrance

section File_S81EndsData

set_option autoImplicit false
noncomputable section Nc_S81EndsData

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
def Curve.windingEnds (p : PairParameters) (A : Curve) (j₀ j₁ : ℝ) :=
  ∃ θ : ℝ → ℝ, A.argLift θ ∧
    Tendsto (fun r => -(AnnularCut.γ p)*θ (A.firstRadius r)/Real.log r)
      (𝓝[>] 0) (𝓝 j₀) ∧
    Tendsto (fun r => -(AnnularCut.γ p)*θ (A.lastRadius r)/Real.log r)
      atTop (𝓝 j₁)

def windingStats (p : PairParameters) (A : Curve) :=
  Classical.epsilon fun j : ℝ × ℝ => A.windingEnds p j.1 j.2

def canonicalStub (p : PairParameters) (β t : ℝ) :=
  (wpLaw p.q p.ρ (-β/Real.sqrt p.q)).map (fun a => a.prefixTo t)

def integerReference : Measure ℤ :=
  normalize (weight Measure.count (fun j => (1/2 : ℝ)^(j.natAbs+1)))

def stubReference (p : PairParameters) (j : ℝ × ℝ) (s t : ℝ) :=
  (canonicalStub p j.1 s).prod ((canonicalStub p.swap j.2 t).prod integerReference)

def tailStubObservation (n : ℕ) (A : Curve) := retainedPair A (-(n : ℝ)) (-(n : ℝ))

def fixedEnds (p : PairParameters) (j : ℝ × ℝ) (P : Measure DirectedPair) :=
  OrderedResampling p P ∧ ∀ᵐ x ∂P, x.1.windingEnds p j.1 j.2 ∧ x.2.windingEnds p j.1 j.2

def circlePhase (p : PairParameters) (e : PlaneRay) (t : ℝ) :=
  -e.reciprocalCenter p.ρ t

def angleCorrection (p : PairParameters) (e : PlaneRay) (t : ℝ) :=
  p.ρ*e.reciprocalGap t/(p.ρ+2)+e.reciprocalCorrection t

def circleVariance (p : PairParameters) := 4*p.q/(p.ρ+2)^2
def circleDrift (p : PairParameters) (β : ℝ) := -β/AnnularCut.γ p

def driftAcross (m₀ m₁ s t : ℝ) :=
  m₀*(min t 0-min s 0)+m₁*(max t 0-max s 0)

def CircleBrownian (v m₀ m₁ : ℝ) (P : Measure (ℝ → ℝ)) :=
  IsProbabilityMeasure P ∧
    (∃ (N : Experiment) (X : N.space → ℝ → ℝ), (∀ᵐ ω ∂N.law, Continuous (X ω)) ∧ HasLawOn N.law X P) ∧
    (∀ t, HasLawOn P (fun X => cis (X t)) uniformPhase) ∧
    ∀ (n : ℕ) (t : ℕ → ℝ), StrictMono t →
      let Δ := fun i : Fin n => fun X => X (t (i.val+1))-X (t i.val)
      iIndepFun Δ P ∧ IndepFun (fun X => cis (X (t 0))) (fun X i => Δ i X) P ∧
        ∀ i, NormalAt (P.map (Δ i)) (driftAcross m₀ m₁ (t i.val) (t (i.val+1)))
          (v*(t (i.val+1)-t i.val))

def circleTails (n : ℕ) (X : ℝ → ℝ) :=
  (fun t => cis (X (min t (-(n : ℝ)))),
   fun t => cis (-(X (max (-t) n))),
   X n-X (-(n : ℝ)))

def midDisplacement (S : ℝ) (X : ℝ → ℝ) := X S-X (-S)

def recentCircle (S : ℝ) (X : ℝ → ℝ) :=
  (fun t => cis (X (max (-S) (min t S))),midDisplacement S X)

def commonTailValue {Ω : Type} [MeasurableSpace Ω] {X : Type} [MeasurableSpace X]
    (P : Measure Ω) (F : ℕ → Ω → X) (V : Ω → ℝ) :=
  ∃ N, ∀ n ≥ N, Recovers P (F n) V

def stubWithInteger (p : PairParameters) (n : ℕ) (x : (PlaneRay × PlaneRay) × ℤ) :=
  let t := -(n : ℝ)
  let a := x.1.1
  let b := x.1.2
  let Δ := fullTurn*x.2-circlePhase p a t-circlePhase p b t
  let L := Δ-angleCorrection p a t-angleCorrection p b t
  (a.prefixTo t,b.prefixTo t,
    (⌊(L+(a.η t).arg+(b.η t).arg)/fullTurn⌋ : ℤ))

def twoCanonicalEnds (p : PairParameters) (j : ℝ × ℝ) :=
  ((wpLaw p.q p.ρ (-j.1/Real.sqrt p.q)).prod
    (wpLaw p.q p.ρ (-j.2/Real.sqrt p.q))).prod integerReference

end IGBlueprint

end Nc_S81EndsData
end File_S81EndsData

section File_S81Ends

set_option autoImplicit false
noncomputable section Nc_S81Ends

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
theorem n81_1 (p : PairParameters) (hp : p.good) (P : Measure DirectedPair)
    (hP : OrderedResampling p P) :
    (∀ᵐ x ∂P, let j := windingStats p x.1
      x.1.windingEnds p j.1 j.2 ∧ x.2.windingEnds p j.1 j.2 ∧
        windingStats p x.2 = j) ∧
    Recovers P Prod.fst (fun x => windingStats p x.1) ∧
    Recovers P Prod.snd (fun x => windingStats p x.1) ∧
    Conditional P (windingStats p ∘ Prod.fst) id (fun _ J => OrderedResampling p J) ∧
    (∀ β, ∀ᵐ x ∂canonicalPair p β, (windingStats p x.1).1 = β) ∧
    OrderedResampling p.swap (P.map directedReverse) := by
  sorry

theorem n81_2 (p : PairParameters) (hp : p.good) (j : ℝ × ℝ) (P : Measure DirectedPair)
    (hP : fixedEnds p j P) :
    ∃ N : ℕ, ∃ E : ℕ → Set DirectedPair,
      Monotone E ∧ (∀ n, MeasurableSet (E n)) ∧ P (⋃ n, E n)ᶜ = 0 ∧
      ∀ n ≥ N, ∀ m ≥ n,
        ((P.restrict (E n)).map (tailStubObservation m ∘ Prod.fst)) ≪
          stubReference p j (-(m : ℝ)) (-(m : ℝ)) := by
  sorry

theorem n81_3 (p : PairParameters) (hp : p.good) (j : ℝ × ℝ) :
    let R := twoCanonicalEnds p j
    (∀ β t, let P := wpLaw p.q p.ρ (-β/Real.sqrt p.q)
      Recovers P (fun e s => cis (circlePhase p e (min t s)))
        (fun e => (e.prefixTo t,angleCorrection p e t))) ∧
    (∃ P : Measure (ℝ → ℝ),
      CircleBrownian (circleVariance p) (circleDrift p j.1) (circleDrift p j.2) P ∧
      (∀ S > (0 : ℝ), ∃ (K : ℕ → ((ℝ → ℂ) × (ℝ → ℂ) × ℝ) → Measure ((ℝ → ℂ) × ℝ)),
        (∀ n, Given P (circleTails n) (recentCircle S) (K n)) ∧
        ∀ᵐ X ∂P, Tendsto
          (fun n => tv (K n (circleTails n X)) (P.map (recentCircle S))) atTop (𝓝 0)) ∧
      (∀ S > (0 : ℝ), ∀ n : ℕ, S < n →
        Conditional P (circleTails n) (midDisplacement S) (fun z J =>
          NormalAt J (S*z.2.2/n) (2*circleVariance p*S*(1-S/n)))) ∧
      ∃ F : ℕ → ((ℝ → ℂ) × (ℝ → ℂ) × ℝ) → Curve × Curve × ℤ,
        (∀ n, Equivalent ((P.map (circleTails n)).map (F n)) (R.map (stubWithInteger p n))) ∧
        ∀ V, commonTailValue P circleTails V → ∃ c, ∀ᵐ X ∂P, V X = c) ∧
    ∀ Q : Measure ((PlaneRay × PlaneRay) × ℤ), Q ≪ R → IsProbabilityMeasure Q →
      ∀ V, commonTailValue Q (stubWithInteger p) V → ∃ c, ∀ᵐ x ∂Q, V x = c := by
  sorry

/-- The uniqueness statement is on a fiber with both winding
statistics held fixed. Dilation acts on the pair in the same chart. -/
theorem n77_0 (p : PairParameters) (hp : p.good) :
    (∀ j P Q, fixedEnds p j P → fixedEnds p j Q → P = Q) ∧
    (∀ j P, fixedEnds p j P →
      j.1 = j.2 ∧ P = canonicalPair p j.1 ∧
      (∀ a > 0, P.map (fun x => (x.1.map (dilation a),x.2.map (dilation a))) = P) ∧
      ∀ F, commonVariable P F → ∃ c, ∀ᵐ x ∂P, F x = c) ∧
    (∀ β, fixedEnds p (β,β) (canonicalPair p β)) := by
  sorry

end IGBlueprint

end Nc_S81Ends
end File_S81Ends

/-! # Root of node 80.4 (writer x3)

Everything above this line is a copy of `board2/x2/BlockQ2.lean` behind some extra imports. -/

namespace IGBlueprint.Root80_4

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

/-! ## The records are standard Borel (copy of `neon4/lean/IGBlueprint/Lib/N79_1Standard.lean`) -/

theorem standard_of_equiv {α β : Type*} [mα : MeasurableSpace α] [MeasurableSpace β] [StandardBorelSpace β]
    (e : α ≃ᵐ β) : StandardBorelSpace α := by
  obtain ⟨tβ, hbβ, hpβ⟩ := StandardBorelSpace.polish (α := β)
  letI t : TopologicalSpace α := TopologicalSpace.induced e inferInstance
  have h : α ≃ₜ β :=
    { e.toEquiv with
      continuous_toFun := continuous_induced_dom
      continuous_invFun := by
        refine continuous_induced_rng.2 ?_
        have : (e ∘ e.toEquiv.invFun) = id := funext e.toEquiv.right_inv
        rw [this]
        exact continuous_id }
  have : PolishSpace α := h.isClosedEmbedding.polishSpace
  have : BorelSpace α := by
    refine ⟨?_⟩
    exact e.measurableEmbedding.comap_eq.symm.trans
      ((congrArg (MeasurableSpace.comap e) hbβ.measurable_eq).trans borel_comap.symm)
  infer_instance

theorem standard_of_observed {Ω X : Type} [MeasurableSpace X] [StandardBorelSpace X] (F : Ω → X) (G : X → Ω)
    (hG : ∀ ω, G (F ω) = ω) (hF : ∀ x, F (G x) = x) : @StandardBorelSpace Ω (observed F) := by
  letI : MeasurableSpace Ω := observed F
  refine standard_of_equiv
    { toFun := F, invFun := G, left_inv := hG, right_inv := hF,
      measurable_toFun := comap_measurable F, measurable_invFun := ?_ }
  refine measurable_comap_iff.2 ?_
  have : F ∘ G = id := funext hF
  show Measurable (F ∘ G)
  rw [this]
  exact measurable_id

theorem option_standard {α : Type} [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α] :
    StandardBorelSpace (Option α) := by
  classical
  obtain ⟨a₀⟩ := ‹Nonempty α›
  let s : Set (Bool × α) := {x | x.1 = true ∨ x.2 = a₀}
  have hs : MeasurableSet s :=
    (measurable_fst (measurableSet_singleton true)).union (measurable_snd (measurableSet_singleton a₀))
  have := hs.standardBorel
  let f : Option α → s := fun o => o.elim ⟨(false, a₀), Or.inr rfl⟩ fun a => ⟨(true, a), Or.inl rfl⟩
  let g : s → Option α := fun x => if x.1.1 then some x.1.2 else none
  have hsome : Measurable (some : α → Option α) := by
    refine measurable_generateFrom fun B hB => ?_
    rcases hB with rfl | ⟨A, hA, rfl⟩
    · have : (some : α → Option α) ⁻¹' {none} = ∅ := by ext; simp
      rw [this]; exact MeasurableSet.empty
    · rwa [(Option.some_injective α).preimage_image]
  have hk : Measurable (fun o : Option α => (f o).1) := by
    intro B hB
    have e : (fun o => (f o).1) ⁻¹' B =
        some '' ((fun a => ((true, a) : Bool × α)) ⁻¹' B) ∪ ({none} ∩ {_o | (false, a₀) ∈ B}) := by
      ext (_ | a) <;> simp [f]
    rw [e]
    refine (MeasurableSpace.measurableSet_generateFrom
      (Or.inr ⟨_, measurable_prodMk_left hB, rfl⟩)).union ?_
    by_cases h : (false, a₀) ∈ B
    · simp only [h, setOf_true, inter_univ]
      exact MeasurableSpace.measurableSet_generateFrom (Or.inl rfl)
    · simp only [h, setOf_false, inter_empty]; exact MeasurableSet.empty
  have hf : Measurable f := hk.subtype_mk
  refine standard_of_equiv
    { toFun := f, invFun := g, left_inv := ?_, right_inv := ?_, measurable_toFun := hf, measurable_invFun := ?_ }
  · rintro (_ | a) <;> simp [f, g]
  · rintro ⟨⟨b, a⟩, h⟩
    cases b
    · have : a = a₀ := h.resolve_left (by simp)
      subst this
      simp [f, g]
    · simp [f, g]
  · exact Measurable.ite ((measurable_fst.comp measurable_subtype_coe) (measurableSet_singleton true))
      (hsome.comp (measurable_snd.comp measurable_subtype_coe)) measurable_const

theorem list_standard {α : Type} [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α] :
    StandardBorelSpace (List α) := by
  classical
  have : StandardBorelSpace (Option α) := option_standard
  let E : List α → (ℕ → Option α) := fun l i => l[i]?
  let s : Set (ℕ → Option α) := {f | ∃ n, ∀ i, f i = none ↔ n ≤ i}
  have hs : MeasurableSet s := by
    have : s = ⋃ n, ⋂ i, {f : ℕ → Option α | f i = none ↔ n ≤ i} := by
      ext f; simp [s]
    rw [this]
    refine MeasurableSet.iUnion fun n => MeasurableSet.iInter fun i => ?_
    have hnone : MeasurableSet ({none} : Set (Option α)) :=
      MeasurableSpace.measurableSet_generateFrom (Or.inl rfl)
    have h0 : MeasurableSet {f : ℕ → Option α | f i = none} := by
      show MeasurableSet ((fun f : ℕ → Option α => f i) ⁻¹' {none})
      exact measurable_pi_apply i hnone
    by_cases h : n ≤ i
    · simpa only [h, iff_true] using h0
    · simp only [h, iff_false]; exact h0.compl
  have := hs.standardBorel
  have hmem : ∀ l, E l ∈ s := fun l => ⟨l.length, fun i => List.getElem?_eq_none_iff⟩
  choose len hlen using fun f : s => f.2
  have hsome : ∀ (f : s) (i : Fin (len f)), (f.1 i).isSome := fun f i => by
    rw [Option.isSome_iff_ne_none, Ne, hlen f]
    exact not_le.2 i.2
  let D : s → List α := fun f => List.ofFn fun i : Fin (len f) => (f.1 i).get (hsome f i)
  have hED : ∀ f : s, E (D f) = f.1 := by
    intro f
    funext i
    simp only [E, D, List.getElem?_ofFn]
    split_ifs with h
    · simp
    · exact ((hlen f i).2 (not_lt.1 h)).symm
  have hinj : Function.Injective E := fun a b h => List.ext_getElem? fun i => congrFun h i
  refine standard_of_equiv
    { toFun := fun l => ⟨E l, hmem l⟩, invFun := D, left_inv := fun l => hinj (hED _),
      right_inv := fun f => Subtype.ext (hED f),
      measurable_toFun := (comap_measurable E).subtype_mk, measurable_invFun := ?_ }
  refine measurable_comap_iff.2 ?_
  have : E ∘ D = Subtype.val := funext hED
  show Measurable (E ∘ D)
  rw [this]
  exact measurable_subtype_coe

set_option synthInstance.maxSize 1000 in
theorem outer_standard : StandardBorelSpace OuterObservation := by
  have : StandardBorelSpace Marks := list_standard (α := ℝ × ℝ)
  exact standard_of_observed
    (fun M : OuterObservation => (M.paths, M.receiverEnds, M.jumps, M.offsets, M.seeds, M.spots))
    (fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2⟩) (fun _ => rfl) (fun _ => rfl)

set_option synthInstance.maxSize 1000 in
theorem cut_standard : StandardBorelSpace AnnularCut := by
  have : StandardBorelSpace OuterObservation := outer_standard
  exact standard_of_observed
    (fun I : AnnularCut => (I.outer, I.stub, I.time, I.modulus, I.driver, I.force))
    (fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2⟩) (fun _ => rfl) (fun _ => rfl)

theorem cut_tuple : Measurable
    (fun I : AnnularCut => (I.outer, I.stub, I.time, I.modulus, I.driver, I.force)) :=
  comap_measurable _

theorem cut_outer : Measurable (fun I : AnnularCut => I.outer) := measurable_fst.comp cut_tuple
theorem cut_stub : Measurable (fun I : AnnularCut => I.stub) :=
  measurable_fst.comp (measurable_snd.comp cut_tuple)
theorem cut_modulus : Measurable (fun I : AnnularCut => I.modulus) :=
  measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp cut_tuple)))
theorem cut_driver : Measurable (fun I : AnnularCut => I.driver) :=
  measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
    (measurable_snd.comp cut_tuple))))
theorem cut_force : Measurable (fun I : AnnularCut => I.force) :=
  measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
    (measurable_snd.comp cut_tuple))))

/-! ## The strict prefix relation is Borel (proof of `Lib.N42_2.measurable_prefix`, whose module cannot be
imported here) -/

attribute [-instance] IGBlueprint.curveTopology in
theorem measurable_strictPrefix : MeasurableSet {q : Curve × Curve | q.1.StrictPrefix q.2} := by
  have key : ∀ D q : Curve, D.Prefix q ↔ ∀ n : ℕ, ∃ m : ℕ,
      dist D (q.part 0 ((TopologicalSpace.denseSeq unitInterval m : unitInterval) : ℝ)) < 1 / ((n : ℝ) + 1) := by
    intro D q
    have hg : Continuous fun t : unitInterval => q.part 0 (t : ℝ) :=
      (N5_4.continuous_prefix q).comp continuous_subtype_val
    have h1 : D.Prefix q ↔ D ∈ range fun t : unitInterval => q.part 0 (t : ℝ) :=
      ⟨fun ⟨t, ht, e⟩ => ⟨⟨t, ht⟩, e⟩, fun ⟨t, e⟩ => ⟨t, t.2, e⟩⟩
    have h2 : (range fun t : unitInterval => q.part 0 (t : ℝ)) =
        closure (range ((fun t : unitInterval => q.part 0 (t : ℝ)) ∘
          TopologicalSpace.denseSeq unitInterval)) := by
      refine Subset.antisymm ?_
        (closure_minimal (by rintro _ ⟨m, rfl⟩; exact ⟨_, rfl⟩) (isCompact_range hg).isClosed)
      exact hg.range_subset_closure_image_dense (TopologicalSpace.denseRange_denseSeq unitInterval) |>.trans
        (closure_mono (by rw [range_comp]))
    rw [h1, h2, Metric.mem_closure_iff]
    constructor
    · intro h n
      obtain ⟨_, ⟨m, rfl⟩, h3⟩ := h (1 / ((n : ℝ) + 1)) (by positivity)
      exact ⟨m, h3⟩
    · intro h ε hε
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      obtain ⟨m, hm⟩ := h n
      exact ⟨_, ⟨m, rfl⟩, hm.trans hn⟩
  have e : {q : Curve × Curve | q.1.Prefix q.2} = ⋂ n : ℕ, ⋃ m : ℕ,
      {q : Curve × Curve | dist q.1
        (q.2.part 0 ((TopologicalSpace.denseSeq unitInterval m : unitInterval) : ℝ)) < 1 / ((n : ℝ) + 1)} := by
    ext q
    simp only [mem_setOf_eq, mem_iInter, mem_iUnion]
    exact key q.1 q.2
  have hpre : MeasurableSet {q : Curve × Curve | q.1.Prefix q.2} := by
    rw [e]
    have hp : ∀ t : ℝ, Measurable fun c : Curve => c.part 0 t := fun t =>
      CurveMeas.measurable_part.comp (measurable_id.prodMk (measurable_const (a := ((0, t) : ℝ × ℝ))))
    refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun m => ?_
    exact measurableSet_lt (measurable_fst.dist ((hp _).comp measurable_snd)) measurable_const
  exact hpre.inter (isClosed_eq continuous_fst continuous_snd).measurableSet.compl

/-! ## The nodes taken as hypotheses, word for word -/

def N79_1 : Prop :=
  ∀ (p : PairParameters) (I : AnnularCut) (hp : p.good)
    (hI : I.marked) (hs : I.separated) (hm : I.outer.matched p),
    I.twoGraphs p (I.experiment p) ∧
      (∀ A, I.twoGraphs p A → A =ᵐ[I.gaussian p] I.experiment p) ∧
      0 < I.successProbability p ∧
      I.twoRules p (I.selected p) ∧
      (∀ R, I.twoRules p R → R = I.selected p) ∧
      (∀ R : Measure OuterTrial, OuterTrial.observationKernel p R →
        Given (normalize (R.restrict {x | x.test = true})) OuterTrial.data OuterTrial.crossing
          (fun J => J.selected p)) ∧
      AnnularCut.growthMeasurable p ∧
      ∀ s ∈ Ioo 0 I.modulus, I.grows p s (I.unselectedGrowth p s) ∧ I.restarts p s ∧ I.growsAlong p s

def N80_1 : Prop :=
  ∀ (p : PairParameters) (hp : p.good) (M : OuterObservation) (hM : M.good) (hm : M.matched p),
    (∃ c s₀, 0 < c ∧ ∀ I : AnnularCut, I.marked → I.outer = M → s₀ ≤ I.modulus →
      let K := pt ⁻¹' I.fill
      let U := win (pt ⁻¹' M.region)
      |I.modulus+I.time-Real.log I.radius| ≤ c*Real.exp I.time ∧
      Metric.diam ((localCoord (InverseOn M.diskChart disc)) '' K) ≤ 8*Real.exp (-I.modulus) ∧
      ENNReal.ofReal I.modulus =
        sInf {v | ∃ ν : Measure ℂ, IsProbabilityMeasure ν ∧ ν Kᶜ = 0 ∧ v = greenEnergy U ν}) ∧
    (∀ (C : ℝ → AnnularCut) (a b : ℝ),
      (∀ t ∈ Icc a b, (C t).marked ∧ (C t).time = t ∧ (C t).outer = M) →
      (∀ t u, t ∈ Icc a b → u ∈ Icc a b → t < u → (C t).stub.StrictPrefix (C u).stub) →
      annClockLaw M C a b ∧
        ∀ E ⊆ Icc a b, volume E = 0 → volume ((fun t => (C t).modulus) '' E) = 0) ∧
    ∀ I : AnnularCut, I.marked → I.separated → I.outer = M →
      ∀ᵐ s ∂(volume.restrict (Ioo 0 I.modulus)),
        ∀ᵐ h ∂I.gaussian p,
          let J := I.unselectedGrowth p s h
          J.separated ∧ J.stub.finish ∉ I.fill ∧
            ∀ A, I.lineBefore p h false A → ((A.map (I.logPoint ∘ value)).times J.stub.finish).encard ≤ 1

def N80_2 : Prop :=
  ∀ (p : PairParameters) (hp : p.good) (M : OuterObservation) (hM : M.good) (hm : M.matched p)
    (a : ℝ) (ha : a ∈ Ioo 0 1),
    let L := Real.log a⁻¹
    ∃ s₀ > L, ∀ I : AnnularCut, I.marked → I.separated → I.outer = M →
      s₀ ≤ I.modulus → testCircle I a →
      NormalAt ((I.gaussian p).map (fixedCircle p I a))
        (L*I.slope p) (L-L^2/I.modulus) ∧
      (∀ s ∈ Ioo s₀ I.modulus,
        (∀ᵐ J ∂I.growthLaw p s, testCircle J a ∧ J.separated) →
        NormalAt ((I.growthLaw p s).map (fun J => J.slope p-I.slope p)) 0
          (s⁻¹-I.modulus⁻¹)) ∧
      ∀ F : Fld I.window → AnnularCut, AEMeasurable F (I.gaussian p) →
        (∀ᵐ h ∂I.gaussian p, I.grownIn p h (F h).modulus (F h) ∧
          (F h).modulus ∈ Icc (I.modulus-2) I.modulus ∧ testCircle (F h) a) →
        Conditional (I.gaussian p) F id
          (fun J R => HasLawOn R (restrictField J.window) (J.gaussian p)) →
        2 < I.modulus →
        (∫ h, ((F h).slope p-I.slope p)^2 ∂I.gaussian p) ≤
          (I.modulus-2)⁻¹-I.modulus⁻¹

def N80_3 : Prop :=
  ∀ (p : PairParameters) (hp : p.good) (M : OuterObservation) (hM : M.good) (hm : M.matched p),
    ∃ s₀, ∀ a b C : ℝ, s₀ ≤ a → a ≤ b → 0 ≤ C →
      ∃ ε > (0 : ℝ≥0∞), ∀ I : AnnularCut,
        I.marked → I.separated → I.outer = M → I.modulus ∈ Icc a b →
        |I.slope p| ≤ C → ε ≤ I.successProbability p


/-! ## The named pieces -/

/-- PIECE `Entrance` (pure probability, no geometry): an entrance law of Brownian motion seen at the times
`u n ↓ 0`, with a σ-finite base, has a limit and is Brownian motion started from the limit. -/
def Entrance : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (R : Measure Ω) (C : ℕ → Ω → ℝ) (u : ℕ → ℝ),
    (∀ n, 0 < u n) → StrictAnti u → Tendsto u atTop (𝓝 0) → (∀ n, AEMeasurable (C n) R) →
    (∀ c : ℝ, R {x | |C 0 x| ≤ c} < ⊤) →
    (∀ n (f : ℝ × (Fin n → ℝ) → ℝ≥0∞), Measurable f →
      ∫⁻ x, f (C n x, fun i => C i x - C (i+1) x) ∂R =
        ∫⁻ x, ∫⁻ y, f (C n x, y) ∂(Measure.pi fun i : Fin n => gaussianReal 0 (u i - u (i+1)).toNNReal) ∂R) →
    ∃ c : Ω → ℝ, AEMeasurable c R ∧ (∀ᵐ x ∂R, Tendsto (fun n => C n x) atTop (𝓝 (c x))) ∧
      (∀ a : ℝ, R {x | |c x| ≤ a} < ⊤) ∧
      ∀ P : Measure (ℝ≥0 → ℝ),
        (∃ (N : Experiment) (B : ℝ≥0 → N.space → ℝ),
          IsBrownianReal B N.law ∧ HasLawOn N.law (fun ω t => B t ω) P) →
        ∀ n (f : ℝ × (Fin (n+1) → ℝ) → ℝ≥0∞), Measurable f →
          ∫⁻ x, f (c x, fun i => C i x) ∂R = ∫⁻ x, ∫⁻ X, f (c x, fun i => c x + X (u i).toNNReal) ∂P ∂R

/-- PIECE `FieldExtension`: a chain of cuts with the growth transitions carries one field on the punctured
domain whose restriction to the window of each cut has the law of that cut. -/
def FieldExtension (p : PairParameters) : Prop :=
  N79_1 → ∀ M : OuterObservation, M.good → M.matched p → ∀ s : ℕ → ℝ, (∀ n, 0 < s n) → StrictMono s →
    Tendsto s atTop atTop → ∀ Q : Measure (ℕ → AnnularCut), SigmaFinite Q →
    (∀ n, SigmaFinite (Q.map fun I => I n)) →
    (∀ᵐ I ∂Q, (∀ n, (I n).marked ∧ (I n).separated ∧ (I n).outer = M ∧ (I n).modulus = s n) ∧
      (⋃ n, (I n).region) = M.region \ {pt 0} ∧ ∀ i n, i < n → (I n).stub.StrictPrefix (I i).stub) →
    (∀ i n, i < n → Given Q (fun I => I n) (fun I => I i) (fun J => J.growthLaw p (s i))) →
    (∀ i (f : (ℕ → AnnularCut) × AnnularCut → ℝ≥0∞), Measurable f →
      ∫⁻ I, f (fun k => I (i+1+k), I i) ∂Q =
        ∫⁻ I, ∫⁻ J, f (fun k => I (i+1+k), J) ∂(I (i+1)).growthLaw p (s i) ∂Q) →
    ∃ R : Measure (markedHistory M), R.map Prod.fst = Q ∧
      ∀ n, Conditional R (fun x => x.1 n) id
        (fun J P => HasLawOn P (fun x => restrictField J.window x.2) (J.gaussian p))

def GoodCut (p : PairParameters) (I : AnnularCut) := I.marked ∧ I.separated ∧ I.outer.matched p

/-- `LawCode` of 79.1 (c3; group L proves it): the law of the field of a cut, read in the code, is measurable in the cut. -/
def LawCode (p : PairParameters) : Prop :=
  ∀ μ : Measure AnnularCut, IsFiniteMeasure μ → (∀ᵐ I ∂μ, GoodCut p I) →
    (∀ᵐ I ∂μ, IsProbabilityMeasure (I.gaussian p)) ∧
    AEMeasurable (fun I : AnnularCut => (I.gaussian p).map (IGBlueprint.Lib.N79_1Field.code I.window)) μ

/-! The piece (ig-general, 23 December 2026). Not a word of the statement changes. Further hypotheses of the theorem are
allowed only as named pieces with a supplier (see ASSIGN.md). -/

/-- `GrowthCode` (wording: Penn writer p1; it follows from `joint_law_measurable` of 79.1, c3): the joint law of the field
code and of the grown cut depends measurably on the cut and the level. -/
def GrowthCode (p : PairParameters) : Prop :=
  ∀ μ : Measure (AnnularCut × ℝ), IsFiniteMeasure μ →
    (∀ᵐ z ∂μ, GoodCut p z.1 ∧ z.2 ∈ Ioo 0 z.1.modulus) →
    AEMeasurable (fun z : AnnularCut × ℝ => (z.1.gaussian p).map
      (fun h => (IGBlueprint.Lib.N79_1Field.code z.1.window h, z.1.unselectedGrowth p z.2 h))) μ

/-! ## The proof of `GrowthCode` -/

attribute [local instance] cut_standard

def Driven (I : AnnularCut) (A : Curve) : Prop :=
  ∃ e : PlaneRay, e.generated ∧ I.stub = e.prefixTo I.time ∧
    ∃ t > I.time, I.stub.join (A.map (I.logPoint ∘ value)) = e.prefixTo t

/-- PIECE N (c1, `lineBefore_nested`). -/
def Nested (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, I.marked → I.separated → ∀ᵐ h ∂I.gaussian p,
    ∀ A A', I.lineBefore p h false A → I.lineBefore p h false A' → A.Prefix A' ∨ A'.Prefix A

/-- PIECE D (s4, the lines). -/
def DrivenLines (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, I.marked → I.separated → ∀ᵐ h ∂I.gaussian p,
    ∀ A, I.lineBefore p h false A → Driven I A

/-- PIECE G (`growth_det`, tasks/79.1/GrowthDetRoot; its three open pieces are s2's). -/
def Determined (p : PairParameters) : Prop :=
  ∀ (I J J' : AnnularCut) (h : Fld I.window) (u : ℝ) (A A' : Curve), I.marked → I.separated →
    I.lineBefore p h false A → I.lineBefore p h false A' → Driven I A → Driven I A' →
    (A.Prefix A' ∨ A'.Prefix A) → I.growthCut A u J → I.growthCut A' u J' → J = J'

/-- PIECE `GrowNull` (the Borel description of `grownIn`), under the law of the field. -/
def GrowNull (p : PairParameters) : Prop :=
  ∀ (R : Measure (AnnularCut × ℝ)) [IsFiniteMeasure R]
    (κ : Kernel (AnnularCut × ℝ) N79_1Field.Code) [IsFiniteKernel κ],
    (∀ᵐ z ∂ R, GoodCut p z.1 ∧ κ z = (z.1.gaussian p).map (N79_1Field.code z.1.window)) →
    ∀ B : Set AnnularCut, MeasurableSet B →
      ∃ T : Set ((AnnularCut × ℝ) × N79_1Field.Code), MeasurableSet T ∧
        ∀ᵐ z ∂ R, ∀ᵐ x ∂κ z, ((z, x) ∈ T ↔
          ∃ J ∈ B, z.1.grownIn p (N79_1Field.decode z.1.window x) z.2 J)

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

/-- `GrowthCode`: the joint law of the field code and of the grown cut depends measurably on the cut and the
level (the argument of `joint_law_measurable` of node 79.1, with the pair in the other order). -/
theorem growthCode (p : PairParameters) (hp : p.good) (h79 : N79_1) (hN : Nested p) (hD : DrivenLines p)
    (hG : Determined p) (hL : LawCode p) (hGw : GrowNull p) : GrowthCode p := by
  intro R hfin hR
  classical
  have := cut_standard
  by_cases hR0 : R = 0
  · subst hR0
    exact aemeasurable_zero_measure
  have : NeZero R := ⟨hR0⟩
  have : Nonempty AnnularCut := (Measure.nonempty_of_neZero R).map Prod.fst
  have hRg : ∀ᵐ z ∂R, GoodCut p z.1 := hR.mono fun _ h => h.1
  obtain ⟨κ, hκ, hae, read⟩ := code_kernel p hL R hRg
  set e := MeasurableSpace.mapNatBool AnnularCut with hedef
  have he : MeasurableEmbedding e := (MeasurableSpace.measurable_mapNatBool AnnularCut).measurableEmbedding
    (MeasurableSpace.injective_mapNatBool AnnularCut)
  set B : ℕ → Set AnnularCut := fun n => e ⁻¹' {f | f n = true} with hBdef
  have hB : ∀ n, MeasurableSet (B n) := fun n =>
    he.measurable (measurableSet_eq_fun (measurable_pi_apply n) measurable_const)
  have := hκ
  choose T hT hTe using fun n => hGw R κ (hRg.and hae) (B n) (hB n)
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
  have hf : Measurable fun y : (AnnularCut × ℝ) × N79_1Field.Code => (y.2, G y) :=
    measurable_snd.prodMk hGm
  refine ⟨fun z => ((κ z).map (Prod.mk z)).map (fun y : (AnnularCut × ℝ) × N79_1Field.Code => (y.2, G y)),
    (Measure.measurable_map _ hf).comp hk, ?_⟩
  filter_upwards [hR, hae, read, ae_all_iff.2 hTe] with z hz h1 hr hTz
  have huniq : ∀ᵐ h ∂z.1.gaussian p,
      z.1.grownIn p h z.2 (z.1.unselectedGrowth p z.2 h) ∧
        ∀ J, z.1.grownIn p h z.2 J → J = z.1.unselectedGrowth p z.2 h := by
    obtain ⟨⟨-, hin, -⟩, -⟩ := (h79 p z.1 hp hz.1.1 hz.1.2.1 hz.1.2.2).2.2.2.2.2.2.2 z.2 hz.2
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
  exact Prod.ext rfl hh.symm

end IGBlueprint.Root80_4

#print axioms IGBlueprint.Root80_4.growthCode
