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
import IGBlueprint.Lib.N79_1Falls
import IGBlueprint.Lib.N26_1GeometricRead
import IGBlueprint.Lib.N15_3G1Cut
import IGBlueprint.Lib.N30_1PrefixParts
import IGBlueprint.Lib.N42_1JoinGeometry
import IGBlueprint.Lib.N4_5B
import IGBlueprint.Lib.N31_6
import IGBlueprint.Lib.N15_1Simple
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N27_4_MapArc
import IGBlueprint.Lib.N8_2ArcTwist
import IGBlueprint.Lib.N27_4LocalRecMeas
import IGBlueprint.Lib.N15_3Up
import IGBlueprint.Lib.N15_6R
import IGBlueprint.Lib.N1_1LiftMeas
import IGBlueprint.Lib.N17_2Window
import IGBlueprint.Lib.N1_1Join
import IGBlueprint.Lib.N1_1Pass
import LQGMetric.Field.StandardBorelDistOn
import InteractingSLE.Foundations.Measure.AnalyticUniversal
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

section File_S77OrderedData

set_option autoImplicit false
noncomputable section Nc_S77OrderedData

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
    a.lifts A ∧ (a.pos (sInf {s | 0 ≤ (a.pos s).re})).im ∈ Ico 0 fullTurn

def relativeLift (a : Passage) (B : Curve) : Passage :=
  Classical.epsilon fun b : Passage =>
    b.lifts B ∧ orderedLifts a b (a.packedLine.map expPacked,B)

def pairComponents (p : PairParameters) (A : Curve) (M : Measure Curve) :=
  let a := heldLift A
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

def directedReverse (x : DirectedPair) : DirectedPair :=
  (invertedReverse x.1,invertedReverse x.2)

def PlaneRay.capTime (e : PlaneRay) (A : Curve) (s : ℝ) :=
  sInf {t ∈ unitInterval | A.part 0 t = e.prefixTo s}

def coordinateRay (A : Curve) : PlaneRay :=
  Classical.epsilon fun e : PlaneRay => e.generated ∧ Tendsto e.η atTop (Bornology.cobounded ℂ) ∧ e.path = A ∧
    ∀ s, A.times (pt (e.η s)) = {e.capTime A s} → e.banksAt s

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
  AcrossLenses M i (fun l B => l.traversal (b B).packedLine) ∧
  ∀ᵐ B ∂M, ∃ t ∈ unitInterval,
    (B.part t 1).trace ⊆ closure (e.domain s) ∧
    (B.part t 1).start = (e.outerArc s .left).start

def commonVariable (P : Measure DirectedPair) (F : DirectedPair → ℝ) :=
  Recovers P Prod.fst F ∧ Recovers P Prod.snd F ∧ ∃ M, ∀ᵐ x ∂P, |F x| ≤ M

def middleTurns (A : Curve) (t u : ℝ) : ℤ :=
  let θ := Classical.epsilon A.argLift
  ⌊(θ u-θ t-(value (A.run u)).arg+(value (A.run t)).arg)/fullTurn⌋

/-- Time on `A` of the tip of the outer stub. -/
def outerTime (A : Curve) (t : ℝ) :=
  A.firstTime {invert (pt ((coordinateRay (invertedReverse A)).η t))}

def retainedPair (A : Curve) (s t : ℝ) :=
  let B := invertedReverse A
  (orderedPrefix A s,orderedPrefix B t,
    middleTurns A ((coordinateRay A).capTime A s) (outerTime A t))

def singleEnds (A : Curve) (s t : ℝ) :=
  singleTip A s ∧ singleTip (invertedReverse A) t ∧ (coordinateRay A).capTime A s < outerTime A t

end IGBlueprint

end Nc_S77OrderedData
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

/-! # Root of node 80.5 (writer x3)

Everything above this line is a copy of `board2/x2/BlockQ2.lean` behind some extra imports. -/

namespace IGBlueprint.Root80_5

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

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

/-- PIECE `EdgeAngle`, the words of the root of 79.1: on marked cuts the edge angle has a version measurable
in the cut and the height. -/
def EdgeAngleBorel : Prop :=
  ∀ μ : Measure AnnularCut, IsFiniteMeasure μ → (∀ᵐ I ∂μ, I.marked) →
    ∃ θ : AnnularCut × ℝ → ℝ, Measurable θ ∧ ∀ᵐ I ∂μ, ∀ y, θ (I, y) = I.edgeAngle y

theorem markov_version {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Nonempty Y] (ν : Measure X)
    (K : X → Measure Y) (hK : AEMeasurable K ν) (hp : ∀ᵐ x ∂ν, IsProbabilityMeasure (K x)) :
    ∃ κ : Kernel X Y, IsMarkovKernel κ ∧ ∀ᵐ x ∂ν, κ x = K x := by
  have hm := hK.measurable_mk
  have hs : MeasurableSet {x | hK.mk K x univ = 1} :=
    ((Measure.measurable_coe MeasurableSet.univ).comp hm) (measurableSet_singleton 1)
  let κ : Kernel X Y :=
    ⟨fun x => if hK.mk K x univ = 1 then hK.mk K x else Measure.dirac (Classical.arbitrary Y),
      Measurable.ite hs hm measurable_const⟩
  have hκ : ∀ x, κ x = if hK.mk K x univ = 1 then hK.mk K x else Measure.dirac (Classical.arbitrary Y) :=
    fun _ => rfl
  refine ⟨κ, ⟨fun x => ⟨?_⟩⟩, ?_⟩
  · rw [hκ]
    split_ifs with h
    · exact h
    · exact measure_univ
  · filter_upwards [hK.ae_eq_mk, hp] with x hx hpx
    rw [hκ, ← hx, if_pos hpx.measure_univ]

theorem setLintegral_law {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] (P : Measure Ω) (F : Ω → X)
    (hF : AEMeasurable F P) (g : X → ℝ≥0∞) (hg : AEMeasurable g (P.map F)) (A : Set X) (hA : MeasurableSet A) :
    ∫⁻ x in A, g x ∂P.map F = ∫⁻ ω in F ⁻¹' A, g (F ω) ∂P := by
  have h1 : (P.map F).restrict A = (P.restrict (F ⁻¹' A)).map F :=
    Measure.restrict_map_of_aemeasurable hF hA
  have h2 : AEMeasurable g ((P.restrict (F ⁻¹' A)).map F) := h1 ▸ hg.restrict
  rw [h1, lintegral_map' h2 hF.restrict]

theorem ae_of_bind {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (m : Measure X) (K : X → Measure Y)
    (hK : AEMeasurable K m) {P : Y → Prop} (h : ∀ᵐ y ∂m.bind K, P y) : ∀ᵐ x ∂m, ∀ᵐ y ∂K x, P y := by
  obtain ⟨N, hsub, hN, h0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  rw [Measure.bind_apply hN hK,
    lintegral_eq_zero_iff' (by exact (Measure.measurable_coe hN).comp_aemeasurable hK)] at h0
  filter_upwards [h0] with x hx
  exact ae_iff.2 (measure_mono_null hsub hx)

theorem measurable_stepSum (l : List (ℝ × ℝ)) :
    Measurable (fun x : ℝ => (l.map fun m => if m.1 ≤ x then m.2 else 0).sum) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (Measurable.ite measurableSet_Ici measurable_const measurable_const).add ih

theorem slope_aemeasurable (hEdge : EdgeAngleBorel) (p : PairParameters) (M : OuterObservation)
    (lam' : Measure AnnularCut) [IsFiniteMeasure lam'] (h : ∀ᵐ I ∂lam', I.marked ∧ I.outer = M) :
    AEMeasurable (fun I : AnnularCut => I.slope p) lam' := by
  obtain ⟨θ, hθm, hθ⟩ := hEdge lam' inferInstance (h.mono fun I hI => hI.1)
  have hfl : Measurable (fun a : AnnularCut × ℝ => ((⌊a.2/fullTurn⌋ : ℤ) : ℝ)) :=
    (measurable_from_top (f := fun n : ℤ => (n : ℝ))).comp
      (Int.measurable_floor.comp (measurable_snd.div_const _))
  have hy' : Measurable (fun a : AnnularCut × ℝ => a.2 - fullTurn*((⌊a.2/fullTurn⌋ : ℤ) : ℝ)) :=
    measurable_snd.sub (measurable_const.mul hfl)
  let gR : AnnularCut × ℝ → ℝ := fun a =>
    (if a.2 - fullTurn*((⌊a.2/fullTurn⌋ : ℤ) : ℝ) ∈ Ioo 0 fullTurn then
      (M.boundary).value (θ (a.1, a.2 - fullTurn*((⌊a.2/fullTurn⌋ : ℤ) : ℝ))) else 0)
      - ((⌊a.2/fullTurn⌋ : ℤ) : ℝ)*p.r + AnnularCut.γ p*a.2
  have hgR : Measurable gR := by
    refine ((Measurable.ite (hy' measurableSet_Ioo) ?_ measurable_const).sub
      (hfl.mul_const _)).add (measurable_const.mul measurable_snd)
    exact (measurable_stepSum M.jumps).comp (hθm.comp (measurable_fst.prodMk hy'))
  have hfl2 : Measurable (fun a : AnnularCut × ℝ => ((⌊(a.2-a.1.driver)/fullTurn⌋ : ℤ) : ℝ)) :=
    (measurable_from_top (f := fun n : ℤ => (n : ℝ))).comp (Int.measurable_floor.comp
      ((measurable_snd.sub (cut_driver.comp measurable_fst)).div_const _))
  let gL : AnnularCut × ℝ → ℝ := fun a =>
    (-π*chi p.q/2) + (if a.2 - fullTurn*((⌊(a.2-a.1.driver)/fullTurn⌋ : ℤ) : ℝ) < a.1.force
      then -lam p.q else lam p.q-p.r) - ((⌊(a.2-a.1.driver)/fullTurn⌋ : ℤ) : ℝ)*p.r + AnnularCut.γ p*a.2
  have hgL : Measurable gL := by
    refine ((measurable_const.add (Measurable.ite ?_ measurable_const measurable_const)).sub
      (hfl2.mul_const _)).add (measurable_const.mul measurable_snd)
    exact measurableSet_lt (measurable_snd.sub (measurable_const.mul hfl2))
      (cut_force.comp measurable_fst)
  have hint : ∀ g : AnnularCut × ℝ → ℝ, Measurable g →
      Measurable (fun I : AnnularCut => AnnularCut.bankMean (fun y => g (I, y))) := by
    intro g hg
    have h2 : (0:ℝ) ≤ fullTurn := by
      unfold fullTurn; positivity
    simp only [AnnularCut.bankMean, intervalIntegral.integral_of_le h2]
    exact (hg.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Ioc (0:ℝ) fullTurn))).measurable.div_const _
  refine ⟨fun I => (AnnularCut.bankMean (fun y => gL (I, y)) - AnnularCut.bankMean (fun y => gR (I, y)))/I.modulus,
    ((hint gL hgL).sub (hint gR hgR)).div cut_modulus, ?_⟩
  filter_upwards [h, hθ] with I hI hIθ
  have eL : (fun y => AnnularCut.leftHeight p I y+AnnularCut.γ p*y) = fun y => gL (I, y) := rfl
  have eR : (fun y => AnnularCut.rightHeight p I y+AnnularCut.γ p*y) = fun y => gR (I, y) := by
    funext y
    simp only [AnnularCut.rightHeight, AnnularCut.rightBank, gR, hIθ, hI.2]
  unfold AnnularCut.slope
  rw [eL, eR]



/-! ## The named pieces -/

/-- PIECE `DriftRead`: the limit slope is read from the cut at any one level. -/
def DriftRead (p : PairParameters) : Prop :=
  ∀ M : OuterObservation, M.good → M.matched p → ∀ (s : ℕ → ℝ) (μ : ℕ → Measure AnnularCut),
    selectedTransitions p M s μ → ∀ R : Measure (markedHistory M), unselectedEntrance p M s μ R →
    ∀ ζ : Measure ℝ, gaussianSteps p s ζ (R.map Prod.fst) →
    ∀ n, ∃ g : AnnularCut → ℝ, Measurable g ∧ ∀ᵐ x ∂R, annularLimit p x.1 = g (x.1 n)

/-! The piece (ig-general, 23 December 2026). The statement `DriftRead` is unchanged. -/

end IGBlueprint.Root80_5

noncomputable section

namespace IGBlueprint.Piece

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

/-- Node 79.1, word for word the statement of the block. -/
def N79_1 : Prop :=
  ∀ (p : PairParameters) (I : AnnularCut), p.good → I.marked → I.separated → I.outer.matched p →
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

/-- `J` is grown from `I` along some simple line of the strip of `I`, at its own level. -/
def Grown (I J : AnnularCut) : Prop :=
  ∃ A : Curve, (A.Simple ∧ A.start = I.start false ∧ A.finish ∈ I.strip ∧ A.trace ⊆ I.strip ∪ I.base) ∧
    I.growthCut A J.modulus J

/-- PIECE `GrowthRelNull`: the growth relation is measurable for every finite joint law. -/
def GrowthRelNull : Prop :=
  ∀ lam : Measure (AnnularCut × AnnularCut), IsFiniteMeasure lam →
    ∀ M : OuterObservation, (∀ᵐ z ∂lam, z.1.marked ∧ z.1.outer = M) →
      NullMeasurableSet {z : AnnularCut × AnnularCut | Grown z.1 z.2} lam

/-- PIECE `BackDet`: the grown cut and the earlier level fix the stub and the driver of the earlier cut. -/
def BackDet : Prop :=
  ∀ I I' J : AnnularCut, I.marked → I'.marked → I.outer = I'.outer → I.modulus = I'.modulus →
    Grown I J → Grown I' J → I.stub = I'.stub ∧ I.driver = I'.driver

/-- A property of `f x` that holds almost surely holds almost surely for the law of `f`, between standard
Borel spaces, with no measurability of the property: the image of a conull Borel set is analytic. -/
theorem ae_map_of_standard {α β : Type*} [MeasurableSpace α] [StandardBorelSpace α] [MeasurableSpace β]
    [StandardBorelSpace β] {μ : Measure α} [IsFiniteMeasure μ] {f : α → β} (hf : AEMeasurable f μ)
    {P : β → Prop} (h : ∀ᵐ x ∂μ, P (f x)) : ∀ᵐ y ∂μ.map f, P y := by
  set g := hf.mk f with hg
  have hgm : Measurable g := hf.measurable_mk
  have h' : ∀ᵐ x ∂μ, P (g x) := by
    filter_upwards [h, hf.ae_eq_mk] with x hx e
    rwa [hg, ← e]
  set s := (toMeasurable μ {x | ¬ P (g x)})ᶜ with hs
  have hsm : MeasurableSet s := (measurableSet_toMeasurable _ _).compl
  have hs0 : μ sᶜ = 0 := by
    rw [hs, compl_compl, measure_toMeasurable]
    exact ae_iff.1 h'
  have hsub : ∀ y ∈ g '' s, P y := by
    rintro _ ⟨x, hx, rfl⟩
    exact not_not.1 fun hn => hx (subset_toMeasurable _ _ hn)
  have hnull : NullMeasurableSet (g '' s) (μ.map g) := by
    obtain ⟨tα, hbα, hpα⟩ := StandardBorelSpace.polish (α := α)
    obtain ⟨tβ, hbβ, hpβ⟩ := StandardBorelSpace.polish (α := β)
    letI := tα
    letI := tβ
    exact InteractingSLE.analyticSet_nullMeasurableSet (hsm.analyticSet_image hgm) _
  have h0 : μ.map g (g '' s)ᶜ = 0 := by
    rw [Measure.map_apply₀ hgm.aemeasurable hnull.compl]
    exact measure_mono_null (fun x (hx : g x ∉ g '' s) hxs => hx ⟨x, hxs, rfl⟩) hs0
  rw [Measure.map_congr hf.ae_eq_mk, ← hg]
  exact ae_iff.2 (measure_mono_null (fun y (hy : ¬ P y) hmem => hy (hsub y hmem)) h0)

/-- Two cuts with the same outer lines, stub, level and driver have slopes that differ by a bounded amount
divided by the level: only the force mark is left, and it moves one step of the left height. -/
theorem slope_close (p : PairParameters) (I I' : AnnularCut) (ho : I.outer = I'.outer)
    (hs : I.stub = I'.stub) (hm : I.modulus = I'.modulus) (hd : I.driver = I'.driver) (hpos : 0 < I.modulus) :
    |I.slope p - I'.slope p| ≤ |2 * lam p.q - p.r| / I.modulus := by
  obtain ⟨o, st, t, md, d, f⟩ := I
  obtain ⟨o', st', t', md', d', f'⟩ := I'
  dsimp only at ho hs hm hd hpos
  subst ho hs hm hd
  set I : AnnularCut := ⟨o, st, t, md, d, f⟩ with hI
  set I' : AnnularCut := ⟨o, st, t', md, d, f'⟩ with hI'
  have hR : (fun y => AnnularCut.rightHeight p I y + AnnularCut.γ p * y)
      = fun y => AnnularCut.rightHeight p I' y + AnnularCut.γ p * y := rfl
  have h2 : (0:ℝ) < fullTurn := by unfold fullTurn; positivity
  have hL : |AnnularCut.bankMean (fun y => AnnularCut.leftHeight p I y + AnnularCut.γ p * y) -
      AnnularCut.bankMean (fun y => AnnularCut.leftHeight p I' y + AnnularCut.γ p * y)|
        ≤ |2 * lam p.q - p.r| := by
    set g := fun y => AnnularCut.leftHeight p I y + AnnularCut.γ p * y with hg
    set g' := fun y => AnnularCut.leftHeight p I' y + AnnularCut.γ p * y with hg'
    set e := fun y => g y - g' y with he
    have hfl : Measurable (fun y : ℝ => ((⌊(y - d) / fullTurn⌋ : ℤ) : ℝ)) :=
      (measurable_from_top (f := fun n : ℤ => (n : ℝ))).comp
        (Int.measurable_floor.comp ((measurable_id.sub_const d).div_const _))
    have hem : Measurable e := by
      have : e = fun y =>
          (if y - fullTurn * ((⌊(y - d) / fullTurn⌋ : ℤ) : ℝ) < f then -lam p.q else lam p.q - p.r) -
          (if y - fullTurn * ((⌊(y - d) / fullTurn⌋ : ℤ) : ℝ) < f' then -lam p.q else lam p.q - p.r) := by
        funext y
        simp only [he, hg, hg', AnnularCut.leftHeight, hI, hI']
        ring
      rw [this]
      have hw : Measurable (fun y : ℝ => y - fullTurn * ((⌊(y - d) / fullTurn⌋ : ℤ) : ℝ)) :=
        measurable_id.sub (measurable_const.mul hfl)
      exact (Measurable.ite (measurableSet_lt hw measurable_const) measurable_const measurable_const).sub
        (Measurable.ite (measurableSet_lt hw measurable_const) measurable_const measurable_const)
    have heb : ∀ y, ‖e y‖ ≤ |2 * lam p.q - p.r| := by
      intro y
      have : e y =
          (if y - fullTurn * ((⌊(y - d) / fullTurn⌋ : ℤ) : ℝ) < f then -lam p.q else lam p.q - p.r) -
          (if y - fullTurn * ((⌊(y - d) / fullTurn⌋ : ℤ) : ℝ) < f' then -lam p.q else lam p.q - p.r) := by
        simp only [he, hg, hg', AnnularCut.leftHeight, hI, hI']
        ring
      rw [this, Real.norm_eq_abs]
      split_ifs
      · rw [sub_self, abs_zero]; exact abs_nonneg _
      · rw [show -lam p.q - (lam p.q - p.r) = -(2 * lam p.q - p.r) by ring, abs_neg]
      · rw [show lam p.q - p.r - -lam p.q = 2 * lam p.q - p.r by ring]
      · rw [sub_self, abs_zero]; exact abs_nonneg _
    have hei : IntervalIntegrable e volume 0 fullTurn := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h2.le]
      exact Integrable.of_bound hem.aestronglyMeasurable _ (ae_of_all _ heb)
    have hint : |(∫ y in (0:ℝ)..fullTurn, g y) - ∫ y in (0:ℝ)..fullTurn, g' y|
        ≤ |2 * lam p.q - p.r| * fullTurn := by
      have hg'e : g' = fun y => g y - e y := by funext y; simp [he]
      have hge : g = fun y => g' y + e y := by funext y; simp [he]
      by_cases hgi : IntervalIntegrable g volume 0 fullTurn
      · have hgi' : IntervalIntegrable g' volume 0 fullTurn := by rw [hg'e]; exact hgi.sub hei
        rw [← intervalIntegral.integral_sub hgi hgi']
        have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := fullTurn)
          (f := e) (C := |2 * lam p.q - p.r|) (fun y _ => heb y)
        rwa [sub_zero, abs_of_pos h2, Real.norm_eq_abs] at this
      · have hgi' : ¬ IntervalIntegrable g' volume 0 fullTurn := fun h => hgi (by
          rw [hge]; exact h.add hei)
        rw [intervalIntegral.integral_undef hgi, intervalIntegral.integral_undef hgi', sub_self, abs_zero]
        positivity
    unfold AnnularCut.bankMean
    rw [div_sub_div_same, abs_div, abs_of_pos h2, div_le_iff₀ h2]
    exact hint
  have hmd : I'.modulus = I.modulus := rfl
  unfold AnnularCut.slope
  rw [hR, hmd, div_sub_div_same, abs_div, abs_of_pos (show 0 < I.modulus from hpos)]
  refine div_le_div_of_nonneg_right ?_ hpos.le
  rw [sub_sub_sub_cancel_right]
  exact hL

/-- One level: the slope at the shorter cut `x m` is read from the cut `x n` grown from it, up to a bounded
amount divided by the level of `x m`. -/
theorem driftLevel (p : PairParameters) (hp : p.good) (h79 : N79_1) (hE : Root80_5.EdgeAngleBorel)
    (hN : GrowthRelNull) (hB : BackDet) (M : OuterObservation) (hmatch : M.matched p) (s : ℕ → ℝ)
    (μ : ℕ → Measure AnnularCut) (hsel : selectedTransitions p M s μ) (R : Measure (markedHistory M))
    (hR : unselectedEntrance p M s μ R) (n m : ℕ) (hnm : n < m) :
    ∃ φ : AnnularCut → ℝ, Measurable φ ∧
      ∀ᵐ x ∂R, |(x.1 m).slope p - φ (x.1 n)| ≤ |2 * lam p.q - p.r| / s m := by
  haveI : StandardBorelSpace AnnularCut := Root80_5.cut_standard
  obtain ⟨hmono, -, hμ, -⟩ := hsel
  obtain ⟨h1, h2, -, h4⟩ := hR
  set ν : Measure AnnularCut := removeSelection p (μ m) with hν
  have hxm : Measurable (fun x : markedHistory M => x.1 m) := (measurable_pi_apply m).comp measurable_fst
  have hxn : Measurable (fun x : markedHistory M => x.1 n) := (measurable_pi_apply n) |>.comp measurable_fst
  have hlawm : R.map (fun x => x.1 m) = ν := (h1 m).1
  have hμm : (R.withDensity (fun x => (x.1 m).successProbability p)).map (fun x => x.1 m) = μ m := h4 m
  haveI : IsProbabilityMeasure (μ m) := (hμ m).1
  haveI : IsProbabilityMeasure (μ n) := (hμ n).1
  have hνμ : ν ≪ μ m := withDensity_absolutelyContinuous _ _
  have hμν : μ m ≪ ν := by
    refine Measure.AbsolutelyContinuous.mk fun N hNm hN0 => ?_
    rw [← hlawm, Measure.map_apply hxm hNm] at hN0
    rw [← hμm, Measure.map_apply hxm hNm]
    exact withDensity_absolutelyContinuous _ _ hN0
  have hsn : 0 < s n := by
    obtain ⟨I, hI⟩ := (hμ n).2.exists
    rw [← hI.2.2.2.1]
    exact hI.1.2.2.2.1
  have hsm : 0 < s m := hsn.trans (hmono hnm)
  have hGiven : Given R (fun x => x.1 m) (fun x => x.1 n) (fun J => J.growthLaw p (s n)) := h2 n m hnm
  obtain ⟨-, -, hKm, hKp, hrect⟩ := hGiven
  rw [hlawm] at hKm hKp
  have hKm' : AEMeasurable (fun I : AnnularCut => I.growthLaw p (s n)) (μ m) := hKm.mono_ac hμν
  haveI : Nonempty AnnularCut := (μ m).nonempty_of_neZero
  set L := hKm'.mk _ with hL
  have hLm : Measurable L := hKm'.measurable_mk
  have hSm : MeasurableSet {I | L I univ = 1} :=
    (Measure.measurable_coe MeasurableSet.univ).comp hLm (measurableSet_singleton 1)
  set κ : Kernel AnnularCut AnnularCut :=
    ⟨fun I => if L I univ = 1 then L I else Measure.dirac I,
      Measurable.ite hSm hLm Measure.measurable_dirac⟩ with hκ
  haveI : IsMarkovKernel κ := ⟨fun I => by
    by_cases h : L I univ = 1
    · exact ⟨show (if L I univ = 1 then L I else Measure.dirac I) univ = 1 by rw [if_pos h]; exact h⟩
    · refine ⟨show (if L I univ = 1 then L I else Measure.dirac I) univ = 1 by rw [if_neg h]; simp⟩⟩
  have hκK : ∀ᵐ I ∂μ m, κ I = I.growthLaw p (s n) := by
    filter_upwards [hKm'.ae_eq_mk, hμν.ae_le hKp] with I hI hP
    have hLI : L I = I.growthLaw p (s n) := hI.symm
    have : L I univ = 1 := by rw [hLI]; exact measure_univ
    show (if L I univ = 1 then L I else Measure.dirac I) = _
    rw [if_pos this, hLI]
  -- the fibres lie in the growth relation
  have hfib : ∀ᵐ I ∂μ m, ∀ᵐ J ∂κ I, Grown I J ∧ J.modulus = s n := by
    filter_upwards [hκK, (hμ m).2, hμν.ae_le hKp] with I hI hg hP
    have houter : I.outer.matched p := hg.2.2.1 ▸ hmatch
    have hn : s n ∈ Ioo 0 I.modulus := ⟨hsn, hg.2.2.2.1.symm ▸ hmono hnm⟩
    obtain ⟨-, -, -, -, -, -, -, hgrow⟩ := h79 p I hp hg.1 hg.2.1 houter
    obtain ⟨hF, hae, -⟩ := (hgrow (s n) hn).1
    haveI : StandardBorelSpace (Fld I.window) := LQGMetric.standardBorelSpace_distOn I.window
    have hfin : IsFiniteMeasure (I.gaussian p) := by
      refine ⟨?_⟩
      have h1' : (I.gaussian p).map (I.unselectedGrowth p (s n)) univ = 1 := hP.measure_univ
      rw [Measure.map_apply_of_aemeasurable hF MeasurableSet.univ, preimage_univ] at h1'
      rw [h1']
      exact ENNReal.one_lt_top
    rw [hI]
    refine ae_map_of_standard hF (P := fun J => Grown I J ∧ J.modulus = s n) (hae.mono fun h hh => ?_)
    obtain ⟨A, hA, hc⟩ := hh
    have hmod : (I.unselectedGrowth p (s n) h).modulus = s n := hc.2.2.1
    exact ⟨⟨A, ⟨hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1⟩, hmod.symm ▸ hc⟩, hmod⟩
  set lam' : Measure (AnnularCut × AnnularCut) := μ m ⊗ₘ κ with hlam'
  have hfst : lam'.map Prod.fst = μ m := Measure.fst_compProd (μ m) κ
  have up : ∀ {P : AnnularCut → Prop}, (∀ᵐ I ∂μ m, P I) → ∀ᵐ z ∂lam', P z.1 := fun h =>
    ae_of_ae_map measurable_fst.aemeasurable (by rw [hfst]; exact h)
  have h1good : ∀ᵐ z ∂lam', z.1.marked ∧ z.1.outer = M :=
    up (P := fun I => I.marked ∧ I.outer = M) ((hμ m).2.mono fun I h => ⟨h.1, h.2.2.1⟩)
  have hnull := hN lam' inferInstance M h1good
  have hrel : ∀ᵐ z ∂lam', Grown z.1 z.2 := by
    obtain ⟨T, hTsub, hTm, hTae⟩ := hnull.compl.exists_measurable_subset_ae_eq
    have hT0 : lam' T = 0 := by
      rw [hlam', Measure.compProd_apply hTm]
      refine lintegral_eq_zero_of_ae_eq_zero (hfib.mono fun I hI => ?_)
      exact measure_mono_null (t := {J | ¬ (Grown I J ∧ J.modulus = s n)})
        (fun J (hJ : (I, J) ∈ T) (hG : Grown I J ∧ J.modulus = s n) => hTsub hJ hG.1) (ae_iff.1 hI)
    exact ae_iff.2 ((measure_congr hTae).symm.trans hT0)
  obtain ⟨sl, hslm, hsl⟩ := Root80_5.slope_aemeasurable hE p M (μ m)
    ((hμ m).2.mono fun I h => ⟨h.1, h.2.2.1⟩)
  have hmodm : ∀ᵐ I ∂μ m, I.modulus = s m := (hμ m).2.mono fun I h => h.2.2.2.1
  set C : ℝ := |2 * lam p.q - p.r| / s m with hC
  set Good : Set (AnnularCut × AnnularCut) :=
    {z | Grown z.1 z.2 ∧ z.1.marked ∧ z.1.outer = M ∧ z.1.modulus = s m ∧ z.1.slope p = sl z.1} with hGood
  have hGoodae : ∀ᵐ z ∂lam', z ∈ Good := by
    filter_upwards [hrel, h1good, up (P := fun I => I.modulus = s m) hmodm,
      up (P := fun I => I.slope p = sl I) hsl] with z a b c d
    exact ⟨a, b.1, b.2, c, d⟩
  obtain ⟨G0, hG0sub, hG0m, hG0ae⟩ : ∃ G0 ⊆ Good, MeasurableSet G0 ∧ ∀ᵐ z ∂lam', z ∈ G0 := by
    refine ⟨(toMeasurable lam' Goodᶜ)ᶜ, ?_, (measurableSet_toMeasurable _ _).compl, ?_⟩
    · intro z hz
      by_contra h
      exact hz (subset_toMeasurable _ _ h)
    · refine ae_iff.2 ?_
      have : {z | ¬ z ∈ (toMeasurable lam' Goodᶜ)ᶜ} = toMeasurable lam' Goodᶜ := by
        ext z; simp
      rw [this, measure_toMeasurable]
      exact ae_iff.1 hGoodae
  have hclose : ∀ z ∈ G0, ∀ z' ∈ G0, z'.2 = z.2 → |sl z'.1 - sl z.1| ≤ C := by
    intro z hz z' hz' e
    obtain ⟨a, b, c, d, f⟩ := hG0sub hz
    obtain ⟨a', b', c', d', f'⟩ := hG0sub hz'
    have hdet := hB z'.1 z.1 z.2 b' b (c'.trans c.symm) (d'.trans d.symm) (e ▸ a') a
    rw [← f, ← f']
    have := slope_close p z'.1 z.1 (c'.trans c.symm) hdet.1 (d'.trans d.symm) hdet.2 (d'.symm ▸ hsm)
    rwa [d'] at this
  set κb := condDistrib (Prod.fst : AnnularCut × AnnularCut → AnnularCut) Prod.snd lam' with hκb
  set φ : AnnularCut → ℝ := fun J => ∫ I, sl I ∂κb J with hφ
  have hφm : Measurable φ := (hslm.stronglyMeasurable.integral_kernel (κ := κb)).measurable
  have hdis : (lam'.map Prod.snd) ⊗ₘ κb = lam'.map (fun z => (z.2, z.1)) :=
    compProd_map_condDistrib measurable_snd.aemeasurable measurable_fst.aemeasurable
  have hsw : Measurable (fun z : AnnularCut × AnnularCut => (z.2, z.1)) :=
    measurable_snd.prodMk measurable_fst
  have hfull : ∀ᵐ J ∂lam'.map Prod.snd, ∀ᵐ I ∂κb J, (I, J) ∈ G0 := by
    have hm : MeasurableSet {w : AnnularCut × AnnularCut | (w.2, w.1) ∈ G0} := hsw hG0m
    have : ∀ᵐ w ∂(lam'.map Prod.snd) ⊗ₘ κb, (w.2, w.1) ∈ G0 := by
      rw [hdis]
      exact (ae_map_iff hsw.aemeasurable hm).2 hG0ae
    exact Measure.ae_ae_of_ae_compProd this
  set Q : Set (AnnularCut × AnnularCut) := {z | |sl z.1 - φ z.2| ≤ C} with hQ
  have hQm : MeasurableSet Q :=
    measurableSet_le (((hslm.comp measurable_fst).sub (hφm.comp measurable_snd)).abs) measurable_const
  have hQae : ∀ᵐ z ∂lam', z ∈ Q := by
    filter_upwards [hG0ae, ae_of_ae_map measurable_snd.aemeasurable hfull] with z hz hfz
    have hint : ∀ᵐ I ∂κb z.2, ‖sl I - sl z.1‖ ≤ C := hfz.mono fun I hI => by
      rw [Real.norm_eq_abs]
      exact hclose z hz (I, z.2) hI rfl
    have hi : Integrable (fun I => sl I - sl z.1) (κb z.2) :=
      Integrable.of_bound (hslm.sub_const _).aestronglyMeasurable C hint
    have hi' : Integrable sl (κb z.2) := by
      have := hi.add (integrable_const (sl z.1))
      refine this.congr (ae_of_all _ fun I => ?_)
      simp
    have := norm_integral_le_of_norm_le_const hint
    rw [integral_sub hi' (integrable_const _), integral_const, probReal_univ, one_smul, mul_one,
      Real.norm_eq_abs, abs_sub_comm] at this
    exact this
  -- back to the history
  have hQ0 : ∀ᵐ I ∂μ m, κ I (Prod.mk I ⁻¹' Qᶜ) = 0 := by
    have : ∀ᵐ z ∂μ m ⊗ₘ κ, z ∈ Q := hQae
    exact (Measure.ae_ae_of_ae_compProd this).mono fun I hI => ae_iff.1 hI
  have hpair : Measurable (fun x : markedHistory M => (x.1 m, x.1 n)) := hxm.prodMk hxn
  have hslν : ∀ᵐ I ∂ν, I.slope p = sl I := hνμ.ae_le hsl
  set A : ℕ → Set AnnularCut := fun k => {I | |sl I| ≤ k} with hA
  have hAm : ∀ k, MeasurableSet (A k) := fun k => measurableSet_le hslm.abs measurable_const
  have hAfin : ∀ k : ℕ, ν (A k) < ⊤ := by
    intro k
    have : ν (A k) = ν {J | |J.slope p| ≤ (k:ℝ)} := by
      refine measure_congr (hslν.mono fun I hI => ?_)
      change (|sl I| ≤ (k:ℝ)) = (|I.slope p| ≤ (k:ℝ))
      rw [hI]
    rw [this]
    exact (h1 m).2.1 k
  have hback : ∀ k : ℕ, R ((fun x => (x.1 m, x.1 n)) ⁻¹' Qᶜ ∩ (fun x => x.1 m) ⁻¹' A k) = 0 := by
    intro k
    have hfinR : IsFiniteMeasure (R.restrict ((fun x : markedHistory M => x.1 m) ⁻¹' A k)) := by
      refine ⟨?_⟩
      rw [Measure.restrict_apply_univ, ← Measure.map_apply hxm (hAm k), hlawm]
      exact hAfin k
    haveI : IsFiniteMeasure (ν.restrict (A k)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hAfin k⟩
    have heq : (R.restrict ((fun x : markedHistory M => x.1 m) ⁻¹' A k)).map (fun x => (x.1 m, x.1 n))
        = ν.restrict (A k) ⊗ₘ κ := by
      refine (Measure.ext_prod fun {S T} hS hT => ?_)
      rw [Measure.map_apply hpair (hS.prod hT), Measure.restrict_apply (hpair (hS.prod hT)),
        Measure.compProd_apply_prod hS hT, Measure.restrict_restrict hS]
      have e : (fun x : markedHistory M => (x.1 m, x.1 n)) ⁻¹' S ×ˢ T ∩ (fun x => x.1 m) ⁻¹' A k
          = {x | x.1 m ∈ S ∩ A k ∧ x.1 n ∈ T} := by
        ext x
        simp only [mem_inter_iff, mem_preimage, mem_prod, mem_setOf_eq]
        tauto
      rw [e, hrect (S ∩ A k) T (hS.inter (hAm k)) hT]
      have hae : (fun I : AnnularCut => I.growthLaw p (s n) T) =ᵐ[ν] fun I => κ I T :=
        Filter.Eventually.mono (hνμ.ae_le hκK) fun I hI => by simp only [hI]
      have hae' : (fun x : markedHistory M => (x.1 m).growthLaw p (s n) T) =ᵐ[R] fun x => κ (x.1 m) T :=
        ae_of_ae_map hxm.aemeasurable (p := fun I => I.growthLaw p (s n) T = κ I T)
          (by rw [hlawm]; exact hae)
      rw [lintegral_congr_ae (ae_restrict_of_ae hae'), ← hlawm,
        setLIntegral_map (hS.inter (hAm k)) (κ.measurable_coe hT) hxm]
    have h0 : (ν.restrict (A k) ⊗ₘ κ) Qᶜ = 0 := by
      rw [Measure.compProd_apply hQm.compl]
      exact lintegral_eq_zero_of_ae_eq_zero (ae_restrict_of_ae (hνμ.ae_le hQ0))
    rw [← heq, Measure.map_apply hpair hQm.compl, Measure.restrict_apply (hpair hQm.compl)] at h0
    exact h0
  have hQR : ∀ᵐ x ∂R, (x.1 m, x.1 n) ∈ Q := by
    refine ae_iff.2 (measure_mono_null (t := ⋃ k : ℕ, (fun x => (x.1 m, x.1 n)) ⁻¹' Qᶜ ∩
      (fun x => x.1 m) ⁻¹' A k) (fun x hx => ?_) (measure_iUnion_null hback))
    obtain ⟨k, hk⟩ := exists_nat_ge |sl (x.1 m)|
    exact mem_iUnion.2 ⟨k, hx, hk⟩
  have hslR : ∀ᵐ x ∂R, (x.1 m).slope p = sl (x.1 m) :=
    ae_of_ae_map hxm.aemeasurable (p := fun I => I.slope p = sl I) (by rw [hlawm]; exact hslν)
  refine ⟨φ, hφm, ?_⟩
  filter_upwards [hQR, hslR] with x hx e
  rw [e]
  exact hx

end IGBlueprint.Piece

/-! ## The geometry of a marked cut (lemmas of the 79.1 edge file, copied) -/

namespace IGBlueprint.CutGeo

set_option autoImplicit false

open MeasureTheory Set Filter Topology
open scoped Real ENNReal Classical

open IGBlueprint

theorem isCompact_trace' (c : Curve) : IsCompact c.trace :=
  isCompact_Icc.image (IGBlueprint.Lib.N17_2Window.continuous_run c)

/-- what `lineBefore` says of the curve alone -/
def LineData (I : AnnularCut) (A : Curve) : Prop :=
  A.Simple ∧ A.start = I.start false ∧ A.finish ∈ I.strip ∧ A.trace ⊆ I.strip ∪ I.base

/-- the cut after the piece `B` has the stub of `I` continued by `B` -/
def stubAfter (I : AnnularCut) (B : Curve) : Curve := I.stub.join (B.map (I.logPoint ∘ value))


open Metric Complex IGBlueprint.Lib.N79_1RingEdge

/-- The trace of the stub of a marked cut. -/
theorem stub_facts (I : AnnularCut) (hI : I.marked) : ∃ S : Set ℂ, I.stub.trace = pt '' S ∧ (0 : ℂ) ∈ S := by
  obtain ⟨e, hg, he, -⟩ := hI.2.2.2.2.2.2.2.1
  have hgeo := hg I.time
  refine ⟨e.trace I.time, ?_, mem_insert _ _⟩
  rw [he, IGBlueprint.Lib.N26_1.prefixTo_eq_ofRaw_of_geometricTo hgeo, IGBlueprint.Lib.N15_3G1Cut.trace_ofRaw,
    IGBlueprint.Lib.N30_1PrefixParts.range_prefixRaw]
  rfl

theorem pole_notin_outer (I : AnnularCut) (hI : I.marked) : pole ∉ I.outer.region := by
  intro h
  have h1 := connectedComponentIn_subset _ _ h
  apply h1
  left
  have hf := hI.1.1
  exact ⟨1, ⟨zero_le_one, le_rfl⟩, hf⟩

/-- The disk chart of the outer region in coordinates. -/
theorem chart_facts (I : AnnularCut) (hI : I.marked) :
    DifferentiableOn ℂ (localCoord I.outer.diskChart) (ball 0 1) ∧ InjOn (localCoord I.outer.diskChart) (ball 0 1) ∧
      localCoord I.outer.diskChart 0 = 0 ∧
      (∀ z ∈ ball (0 : ℂ) 1, I.outer.diskChart (pt z) = pt (localCoord I.outer.diskChart z)) ∧
      pt '' (localCoord I.outer.diskChart '' ball 0 1) = I.outer.region ∧
      (∀ s ⊆ ball (0 : ℂ) 1, IsOpen s → IsOpen (localCoord I.outer.diskChart '' s)) := by
  have hg := hI.1
  have hu : IsUniformization I.outer.diskChart disc I.outer.region := hg.2.2.2.1.1
  have h0 : I.outer.diskChart (pt 0) = pt 0 := hg.2.2.1
  have hd : ∀ z ∈ ball (0 : ℂ) 1, pt z ∈ disc := fun z hz => ⟨z, hz, rfl⟩
  have hm : ∀ z ∈ ball (0 : ℂ) 1, I.outer.diskChart (pt z) ≠ pole := fun z hz h =>
    pole_notin_outer I hI (h ▸ hu.2.2.1.mapsTo (hd z hz))
  have hv : ∀ z ∈ ball (0 : ℂ) 1, I.outer.diskChart (pt z) = pt (localCoord I.outer.diskChart z) := by
    intro z hz
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 (hm z hz)
    show _ = pt (value (I.outer.diskChart (pt z)))
    rw [← hw]
    rfl
  have hdiff : DifferentiableOn ℂ (localCoord I.outer.diskChart) (ball 0 1) := fun z hz =>
    (hu.2.2.2.2 z (hd z hz) (hm z hz)).differentiableWithinAt
  have hinj : InjOn (localCoord I.outer.diskChart) (ball 0 1) := by
    intro a ha b hb e
    have h1 : I.outer.diskChart (pt a) = I.outer.diskChart (pt b) := by rw [hv a ha, hv b hb, e]
    exact OnePoint.coe_injective (hu.2.2.1.injOn (hd a ha) (hd b hb) h1)
  have himg : pt '' (localCoord I.outer.diskChart '' ball 0 1) = I.outer.region := by
    rw [image_image, ← hu.2.2.1.image_eq]
    show _ = I.outer.diskChart '' (pt '' ball 0 1)
    rw [image_image]
    exact image_congr fun z hz => (hv z hz).symm
  refine ⟨hdiff, hinj, ?_, hv, himg, ?_⟩
  · show value (I.outer.diskChart (pt 0)) = 0
    rw [h0]
    rfl
  · intro s hs hso
    have han : AnalyticOnNhd ℂ (localCoord I.outer.diskChart) (ball 0 1) := hdiff.analyticOnNhd isOpen_ball
    rcases han.is_constant_or_isOpen (convex_ball (0 : ℂ) 1).isPreconnected with ⟨c, hc⟩ | h
    · exfalso
      have a : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
      have b : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
      exact absurd (hinj a b ((hc 0 a).trans (hc _ b).symm)) (by norm_num)
    · exact h s hs hso

/-- The hole of a marked cut. -/
theorem hole_facts (I : AnnularCut) (hI : I.marked) :
    IsCompact (pt ⁻¹' I.fill) ∧ pt ⁻¹' I.fill ⊆ localCoord I.outer.diskChart '' ball 0 1 ∧ (pt ⁻¹' I.fill).Nonempty ∧
      pt '' (localCoord I.outer.diskChart '' ball 0 1 \ pt ⁻¹' I.fill) = I.region := by
  obtain ⟨-, -, -, -, himg, -⟩ := chart_facts I hI
  have hfill := hI.2.1
  have hfc := hI.2.2.1
  have hpole : pole ∉ I.fill := fun h => pole_notin_outer I hI (hfill h)
  obtain ⟨S, hS, h0S⟩ := stub_facts I hI
  have hsub : I.stub.trace ⊆ I.fill := fun p hp h => connectedComponentIn_subset _ _ h hp
  refine ⟨?_, ?_, ⟨0, hsub (hS ▸ mem_image_of_mem _ h0S)⟩, ?_⟩
  · refine OnePoint.isOpenEmbedding_coe.isInducing.isCompact_preimage' hfc fun p hp => ?_
    exact OnePoint.ne_infty_iff_exists.1 fun h => hpole ((show p = pole from h) ▸ hp)
  · intro z hz
    have := hfill hz
    rw [← himg] at this
    obtain ⟨w, hw, e⟩ := this
    exact OnePoint.coe_injective e ▸ hw
  · show _ = I.outer.region \ I.fill
    rw [← himg]
    ext p
    constructor
    · rintro ⟨z, ⟨h1, h2⟩, rfl⟩
      exact ⟨mem_image_of_mem _ h1, h2⟩
    · rintro ⟨⟨z, hz, rfl⟩, h2⟩
      exact ⟨z, ⟨hz, h2⟩, rfl⟩

/-- A point of the fill in the closure of the region lies on the stub. -/
theorem fill_closure (I : AnnularCut) (hI : I.marked) {x : ℂ} (hx : pt x ∈ I.fill)
    (hc : x ∈ closure (pt ⁻¹' I.region)) : pt x ∈ I.stub.trace := by
  by_contra h
  have hcl : IsClosed (pt ⁻¹' I.stub.trace) := ((isCompact_trace' I.stub).isClosed).preimage OnePoint.continuous_coe
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl x h
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.1 hc ε hε
  have hyb : y ∈ ball x ε := by rwa [mem_ball, dist_comm]
  have hy2 : pt y ∈ connectedComponentIn I.stub.traceᶜ pole := by
    by_contra h'
    exact hy.2 h'
  have hsub : pt '' ball x ε ⊆ I.stub.traceᶜ := by
    rintro _ ⟨w, hw, rfl⟩
    exact hb hw
  have h1 : pt '' ball x ε ⊆ connectedComponentIn I.stub.traceᶜ (pt y) :=
    (((convex_ball x ε).isPreconnected).image _ OnePoint.continuous_coe.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem _ hyb) hsub
  rw [← connectedComponentIn_eq hy2] at h1
  exact hx (h1 (mem_image_of_mem _ (mem_ball_self hε)))

/-- The map of the strip coordinate of a marked cut. -/
structure StripFacts (I : AnnularCut) : Prop where
  cont : ContinuousOn I.logPoint {w : ℂ | w.re ∈ Icc 0 I.modulus}
  mem : ∀ w ∈ strip I.modulus, I.logPoint w ∈ I.region
  edge : ∀ w : ℂ, w.re = 0 → I.logPoint w ∈ I.stub.trace
  fin : ∀ w : ℂ, w.re ∈ Ico 0 I.modulus → I.logPoint w ≠ pole
  diff : DifferentiableOn ℂ (fun w => value (I.logPoint w)) (strip I.modulus)
  inj : ∀ w ∈ strip I.modulus, ∀ w' ∈ strip I.modulus,
    (value (I.logPoint w) = value (I.logPoint w') ↔ ∃ n : ℤ, w' = w + n * τ)
  per : ∀ (w : ℂ) (n : ℤ), I.logPoint (w + n * τ) = I.logPoint w
  surj : ∀ p ∈ I.region, ∃ w ∈ strip I.modulus, I.logPoint w = p
theorem strip_facts (I : AnnularCut) (hI : I.marked) : StripFacts I := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hext : Extended I.map (pt '' AnnularCut.ring I.modulus) I.region := hI.2.2.2.2.1
  have hfit := hI.2.2.2.2.2.2.2.2
  obtain ⟨hDd, hDi, hD0, hDv, hDimg, hDo⟩ := chart_facts I hI
  obtain ⟨hKc, hKs, hKn, hKimg⟩ := hole_facts I hI
  set m := I.modulus with hmdef
  set g : ℂ → Sph := fun z => I.map (pt z) with hgdef
  have hring : AnnularCut.ring m = IGBlueprint.Lib.N79_1RingEdge.ring m := rfl
  have hrm : ∀ z ∈ IGBlueprint.Lib.N79_1RingEdge.ring m, pt z ∈ pt '' AnnularCut.ring m := fun z hz => ⟨z, hz, rfl⟩
  have hreg : ∀ z ∈ IGBlueprint.Lib.N79_1RingEdge.ring m, g z ∈ I.region := fun z hz => hext.1.2.2.1.mapsTo (hrm z hz)
  have hnp : ∀ z ∈ IGBlueprint.Lib.N79_1RingEdge.ring m, g z ≠ pole := fun z hz h =>
    pole_notin_outer I hI (h ▸ (hreg z hz).1)
  have hgc : ContinuousOn g (closure (IGBlueprint.Lib.N79_1RingEdge.ring m)) := by
    refine hext.2.comp OnePoint.continuous_coe.continuousOn fun z hz => ?_
    exact image_closure_subset_closure_image OnePoint.continuous_coe (mem_image_of_mem _ hz)
  have hgi : InjOn g (IGBlueprint.Lib.N79_1RingEdge.ring m) := by
    intro a ha b hb e
    exact OnePoint.coe_injective (hext.1.2.2.1.injOn (hrm a ha) (hrm b hb) e)
  have hgim : g '' IGBlueprint.Lib.N79_1RingEdge.ring m
      = pt '' (localCoord I.outer.diskChart '' ball 0 1 \ pt ⁻¹' I.fill) := by
    rw [hKimg, ← hext.1.2.2.1.image_eq, hring, image_image]
  set G : ℂ → ℂ := fun z => value (g z) with hGdef
  have hgG : ∀ z ∈ IGBlueprint.Lib.N79_1RingEdge.ring m, g z = pt (G z) := by
    intro z hz
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 (hnp z hz)
    show g z = pt (value (g z))
    rw [← hw]
    rfl
  have hro : IsOpen (IGBlueprint.Lib.N79_1RingEdge.ring m) :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hGd : DifferentiableOn ℂ G (IGBlueprint.Lib.N79_1RingEdge.ring m) := fun z hz =>
    (hext.1.2.2.2.2 z (hrm z hz) (hnp z hz)).differentiableWithinAt
  have hrne : ∃ a ∈ IGBlueprint.Lib.N79_1RingEdge.ring m, ∃ b ∈ IGBlueprint.Lib.N79_1RingEdge.ring m, a ≠ b := by
    set r : ℝ := Real.exp (-(m / 2)) with hr
    have h1 : Real.exp (-m) < r := Real.exp_lt_exp.2 (by linarith)
    have h2 : r < 1 := Real.exp_lt_one_iff.2 (by linarith)
    have h0 : 0 < r := Real.exp_pos _
    have hn : ‖(r : ℂ)‖ = r := by rw [norm_real, Real.norm_of_nonneg h0.le]
    refine ⟨r, ⟨by rw [hn]; exact h1, by rw [hn]; exact h2⟩, -r,
      ⟨by rw [norm_neg, hn]; exact h1, by rw [norm_neg, hn]; exact h2⟩, fun e => ?_⟩
    have := congrArg re e
    simp at this
    linarith
  have hgo : ∀ s ⊆ IGBlueprint.Lib.N79_1RingEdge.ring m, IsOpen s → IsOpen (g '' s) := by
    intro s hs hso
    have e : g '' s = pt '' (G '' s) := by
      rw [image_image]; exact image_congr fun z hz => hgG z (hs hz)
    rw [e]
    refine OnePoint.isOpenEmbedding_coe.isOpenMap _ ?_
    have han : AnalyticOnNhd ℂ G (IGBlueprint.Lib.N79_1RingEdge.ring m) := hGd.analyticOnNhd hro
    rcases han.is_constant_or_isOpen (isPreconnected_annulus (Real.exp_pos _).le) with ⟨c, hc⟩ | h
    · obtain ⟨a, ha, b, hb, hab⟩ := hrne
      exact absurd (hgi ha hb (by rw [hgG a ha, hgG b hb, hc a ha, hc b hb])) hab
    · exact h s hs hso
  -- the outer edge
  have hcl : ∀ w : ℂ, w.re ∈ Icc 0 m → w ∈ closure (strip m) := by
    intro w hw
    have e : strip m = re ⁻¹' Ioo 0 m := rfl
    rw [e, Complex.closure_preimage_re, closure_Ioo hm.ne]
    exact hw
  have hexp : ∀ w ∈ strip m, exp (w - m) ∈ IGBlueprint.Lib.N79_1RingEdge.ring m := by
    intro w hw
    refine ⟨?_, ?_⟩
    · rw [norm_exp]; apply Real.exp_lt_exp.2; simp; linarith [hw.1]
    · rw [norm_exp]; apply Real.exp_lt_one_iff.2; simp; linarith [hw.2]
  have hexpc : ∀ w : ℂ, w.re ∈ Icc 0 m → exp (w - m) ∈ closure (IGBlueprint.Lib.N79_1RingEdge.ring m) := by
    intro w hw
    have hc : Continuous fun w : ℂ => exp (w - m) := continuous_exp.comp (continuous_id.sub continuous_const)
    have h1 := image_closure_subset_closure_image hc (mem_image_of_mem (fun w : ℂ => exp (w - m)) (hcl w hw))
    exact closure_mono (by rintro _ ⟨w, hw, rfl⟩; exact hexp w hw) h1
  have hout : ∀ ρ < (1 : ℝ), ∀ r < (1 : ℝ), ∃ z ∈ IGBlueprint.Lib.N79_1RingEdge.ring m, r < ‖z‖ ∧
      g z ∈ pt '' (localCoord I.outer.diskChart '' {ζ : ℂ | ρ < ‖ζ‖ ∧ ‖ζ‖ < 1}) := by
    intro ρ hρ r hr
    have hne : (𝓝[strip m] (m : ℂ)).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot]
      exact hcl _ (by simp [hm.le])
    have h1 : ∀ᶠ w in 𝓝[strip m] (m : ℂ), ρ < ‖I.diskLog w‖ :=
      (hfit.1.norm).eventually (lt_mem_nhds (by rwa [norm_one]))
    have h2 : ∀ᶠ w in 𝓝[strip m] (m : ℂ), r < ‖exp (w - m)‖ := by
      have hc : Continuous fun w : ℂ => ‖exp (w - m)‖ :=
        (continuous_exp.comp (continuous_id.sub continuous_const)).norm
      refine nhdsWithin_le_nhds (hc.continuousAt.eventually (lt_mem_nhds ?_))
      simpa using hr
    obtain ⟨w, ⟨a, b⟩, hw⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
    have hz := hexp w hw
    refine ⟨_, hz, b, ?_⟩
    have hp : g (exp (w - m)) ∈ I.outer.region := (hreg _ hz).1
    rw [← hDimg] at hp
    obtain ⟨_, ⟨ζ, hζ, rfl⟩, e⟩ := hp
    have hch : I.outer.diskChart (pt ζ) = g (exp (w - m)) := (hDv ζ hζ).trans e
    have hinv : InverseOn I.outer.diskChart disc (g (exp (w - m))) = pt ζ := by
      have hex : ∃ x, x ∈ disc ∧ I.outer.diskChart x = g (exp (w - m)) := ⟨pt ζ, ⟨ζ, hζ, rfl⟩, hch⟩
      have h3 := Classical.epsilon_spec hex
      exact (hI.1.2.2.2.1.1.2.2.1).injOn h3.1 ⟨ζ, hζ, rfl⟩ (h3.2.trans hch.symm)
    have hlog : I.diskLog w = ζ := by
      have e1 : pt (value (I.logPoint w)) = g (exp (w - m)) := (hgG _ hz).symm
      show value (InverseOn I.outer.diskChart disc (pt (value (I.logPoint w)))) = ζ
      rw [e1, hinv]
      rfl
    rw [hlog] at a
    exact ⟨_, ⟨ζ, ⟨a, by simpa using hζ⟩, rfl⟩, e⟩
  have hinner : ∀ z : ℂ, ‖z‖ = Real.exp (-m) → g z ∈ I.stub.trace := by
    intro z hz
    obtain ⟨x, hx, e, hc⟩ := inner_to_hole hm (g := g) (D := localCoord I.outer.diskChart) (K := pt ⁻¹' I.fill)
      hDd.continuousOn hDi hDo hKc hKs hKn hgc hgi hgim hgo hout hz
    rw [e]
    refine fill_closure I hI hx (closure_mono ?_ hc)
    intro y hy
    show pt y ∈ I.region
    rw [← hKimg]
    exact mem_image_of_mem _ hy
  have hlp : ∀ w, I.logPoint w = g (exp (w - m)) := fun w => rfl
  have hedge : ∀ w : ℂ, w.re = 0 → I.logPoint w ∈ I.stub.trace := by
    intro w hw
    rw [hlp]
    refine hinner _ ?_
    rw [norm_exp]
    simp [hw]
  have hfin : ∀ w : ℂ, w.re ∈ Ico 0 m → I.logPoint w ≠ pole := by
    intro w hw h
    rcases hw.1.lt_or_eq with h0 | h0
    · exact hnp _ (hexp w ⟨h0, hw.2⟩) h
    · obtain ⟨S, hS, -⟩ := stub_facts I hI
      have := hedge w h0.symm
      rw [h, hS] at this
      obtain ⟨z, -, e⟩ := this
      exact OnePoint.coe_ne_infty z e
  have htau : ∀ n : ℤ, exp ((n : ℂ) * τ) = 1 := fun n => by
    rw [show (τ : ℂ) = 2 * π * Complex.I from rfl]; exact exp_int_mul_two_pi_mul_I n
  have hper : ∀ (w : ℂ) (n : ℤ), I.logPoint (w + n * τ) = I.logPoint w := by
    intro w n
    rw [hlp, hlp, show w + n * τ - m = (w - m) + n * τ by ring, exp_add, htau, mul_one]
  refine ⟨?_, fun w hw => hreg _ (hexp w hw), hedge, hfin, ?_, ?_, hper, ?_⟩
  · have hc : Continuous fun w : ℂ => exp (w - m) := continuous_exp.comp (continuous_id.sub continuous_const)
    exact hgc.comp hc.continuousOn hexpc
  · have hc : Differentiable ℂ fun w : ℂ => exp (w - m) := (differentiable_id.sub_const _).cexp
    exact hGd.comp hc.differentiableOn hexp
  · intro w hw w' hw'
    constructor
    · intro e
      have h1 : g (exp (w - m)) = g (exp (w' - m)) := by
        rw [hgG _ (hexp w hw), hgG _ (hexp w' hw')]
        exact congrArg pt e
      have h2 := hgi (hexp w hw) (hexp w' hw') h1
      obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h2.symm
      refine ⟨n, ?_⟩
      rw [show (τ : ℂ) = 2 * π * Complex.I from rfl]
      linear_combination hn
    · rintro ⟨n, rfl⟩
      rw [hper]
  · intro p hp
    have : p ∈ g '' IGBlueprint.Lib.N79_1RingEdge.ring m := by
      rw [hgim, hKimg]; exact hp
    obtain ⟨z, hz, rfl⟩ := this
    have hz0 : z ≠ 0 := norm_pos_iff.1 ((Real.exp_pos _).trans hz.1)
    refine ⟨log z + m, ⟨?_, ?_⟩, ?_⟩
    · rw [add_re, log_re, ofReal_re]
      have := Real.log_lt_log (Real.exp_pos _) hz.1
      rw [Real.log_exp] at this
      linarith
    · rw [add_re, log_re, ofReal_re]
      have := Real.log_neg ((Real.exp_pos _).trans hz.1) hz.2
      linarith
    · rw [hlp, add_sub_cancel_right, exp_log hz0]
theorem trace_map' (c : Curve) (g : Sph → Sph) (hg : ContinuousOn g c.trace) : (c.map g).trace = g '' c.trace := by
  rw [IGBlueprint.Lib.N17_2Chart.map_eq (isCompact_trace' c) subset_rfl hg, IGBlueprint.Lib.N15_3G1Cut.trace_ofRaw]
  refine Eq.trans ?_ (congrArg (g '' ·) (IGBlueprint.Lib.N15_3G1Cut.trace_eq_range c).symm)
  exact range_comp g c.rep

/-- The arc of the line in the strip, and the data common to the two readings. -/
theorem line_facts (I J : AnnularCut) (A : Curve) (T : ℝ) (hI : I.marked) (hA : LineData I A)
    (hT : T ∈ Ioo (0 : ℝ) 1) (hs : J.stub = stubAfter I (A.part 0 T)) :
    ContinuousOn (fun u => value ((A.part 0 T).run u)) (Icc 0 1) ∧
      InjOn (fun u => value ((A.part 0 T).run u)) (Icc 0 1) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, (A.part 0 T).run u = pt (value ((A.part 0 T).run u))) ∧
      value ((A.part 0 T).run 0) = I.driver * Complex.I ∧
      (∀ u ∈ Icc (0 : ℝ) 1, (value ((A.part 0 T).run u)).re ∈ Ico 0 I.modulus) ∧
      value ((A.part 0 T).run 1) = value (A.part 0 T).finish ∧
      (A.part 0 T).start = pt (I.driver * Complex.I) ∧
      J.stub.trace = I.stub.trace ∪ (fun u => I.logPoint (value ((A.part 0 T).run u))) '' Icc 0 1 ∧
      ContinuousOn (I.logPoint ∘ value) (A.part 0 T).trace ∧
      I.stub.finish = ((A.part 0 T).map (I.logPoint ∘ value)).start := by
  set B := A.part 0 T with hB
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hBs : B.Simple := IGBlueprint.Lib.N4_5B.simple_part hA.1 le_rfl hT.1 hT.2.le
  have hBstart : B.start = pt (I.driver * Complex.I) := by
    rw [hB, IGBlueprint.Lib.N31_6.start_part]
    exact hA.2.1.trans (by rfl)
  have hBt : B.trace = A.run '' Icc 0 T := IGBlueprint.Lib.N15_1.trace_part A le_rfl hT.1.le hT.2.le
  have hstr : ∀ p ∈ B.trace, ∃ z : ℂ, p = pt z ∧ z.re ∈ Ico 0 I.modulus := by
    intro p hp
    rw [hBt] at hp
    obtain ⟨u, hu, rfl⟩ := hp
    have : A.run u ∈ A.trace := ⟨u, ⟨hu.1, hu.2.trans hT.2.le⟩, rfl⟩
    rcases hA.2.2.2 this with ⟨z, hz, e⟩ | ⟨z, hz, e⟩
    · exact ⟨z, e.symm, hz.1.le, hz.2⟩
    · exact ⟨z, e.symm, by rw [hz]; exact ⟨le_rfl, hm⟩⟩
  have hrun : ∀ u ∈ Icc (0 : ℝ) 1, ∃ z : ℂ, B.run u = pt z ∧ z.re ∈ Ico 0 I.modulus := fun u hu =>
    hstr _ ⟨u, hu, rfl⟩
  have hpt : ∀ u ∈ Icc (0 : ℝ) 1, B.run u = pt (value (B.run u)) := by
    intro u hu
    obtain ⟨z, e, -⟩ := hrun u hu
    rw [e]; rfl
  have hfin1 : value (B.run 1) = value B.finish := rfl
  have sI := strip_facts I hI
  have hK : IsCompact B.trace := (isCompact_trace' B)
  have hfc : ContinuousOn (I.logPoint ∘ value) B.trace := by
    refine sI.cont.comp (fun p hp => ?_) (fun p hp => ?_)
    · obtain ⟨z, rfl, -⟩ := hstr p hp
      exact (OnePoint.continuousAt_coe.2 (by exact continuousAt_id)).continuousWithinAt
    · obtain ⟨z, rfl, hz⟩ := hstr p hp
      exact Ico_subset_Icc_self hz
  have hjoin : I.stub.finish = (B.map (I.logPoint ∘ value)).start := by
    rw [IGBlueprint.Lib.N27_4.start_map_eq hK subset_rfl hfc, hBstart]
    exact hI.2.2.2.2.2.1.symm
  refine ⟨?_, ?_, hpt, ?_, ?_, hfin1, hBstart, ?_, hfc, hjoin⟩
  · have h1 : ContinuousOn (fun u => B.run u) (Icc 0 1) := (IGBlueprint.Lib.N17_2Window.continuous_run B).continuousOn
    intro u hu
    have h2 : ContinuousAt value (B.run u) := by
      rw [hpt u hu]
      exact OnePoint.continuousAt_coe.2 (by exact continuousAt_id)
    exact h2.comp_continuousWithinAt (h1 u hu)
  · intro a ha b hb e
    refine hBs ha hb ?_
    rw [hpt a ha, hpt b hb]
    exact congrArg pt e
  · show value B.start = _
    rw [hBstart]; rfl
  · intro u hu
    obtain ⟨z, e, hz⟩ := hrun u hu
    rw [e]; exact hz
  · rw [hs, stubAfter, IGBlueprint.Lib.N42_1JoinGeometry.trace_join hjoin, trace_map' B _ hfc]
    congr 1
    rw [Curve.trace, image_image]
    rfl

theorem cut_ringMap (I : AnnularCut) (hI : I.marked) : ∃ F : ℂ → ℂ, IGBlueprint.Lib.RingGrowth.RingMap
    (Function.invFunOn (localCoord I.outer.diskChart) (ball 0 1) '' (pt ⁻¹' I.fill)) I.modulus F ∧
    Function.invFunOn (localCoord I.outer.diskChart) (ball 0 1) '' (pt ⁻¹' I.fill) ⊆ ball 0 1 := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hext : Extended I.map (pt '' AnnularCut.ring I.modulus) I.region := hI.2.2.2.2.1
  obtain ⟨hDd, hDi, hD0, hDv, hDimg, hDo⟩ := chart_facts I hI
  obtain ⟨hKc, hKs, hKn, hKimg⟩ := hole_facts I hI
  have sI := strip_facts I hI
  set m := I.modulus with hmdef
  set D := localCoord I.outer.diskChart with hD
  set E := Function.invFunOn D (ball 0 1) with hE
  set X := pt ⁻¹' I.fill with hX
  set R : Set ℂ := IGBlueprint.Lib.N30_1FinKoebe.Ann (Real.exp (-m)) 1 with hR
  have hDb : BijOn D (ball 0 1) (D '' ball 0 1) := hDi.bijOn_image
  have hDo' : IsOpen (D '' ball 0 1) := hDo _ subset_rfl isOpen_ball
  have hEd : DifferentiableOn ℂ E (D '' ball 0 1) := IGBlueprint.Lib.RingGrowth.differentiableOn_inv isOpen_ball hDd hDb
  have hEm : MapsTo E (D '' ball 0 1) (ball 0 1) := hDb.surjOn.mapsTo_invFunOn
  have hDE : ∀ x ∈ D '' ball 0 1, D (E x) = x := fun x hx => hDb.surjOn.rightInvOn_invFunOn hx
  have hEi : InjOn E (D '' ball 0 1) := fun x hx y hy e => by rw [← hDE x hx, ← hDE y hy, e]
  have hEimg : E '' (D '' ball 0 1) = ball 0 1 := by
    apply Subset.antisymm (image_subset_iff.2 hEm)
    intro z hz
    exact ⟨D z, mem_image_of_mem _ hz, hDb.injOn.leftInvOn_invFunOn hz⟩
  have hKball : E '' X ⊆ ball 0 1 := image_subset_iff.2 fun x hx => hEm (hKs hx)
  set g : ℂ → Sph := fun z => I.map (pt z) with hg
  set G : ℂ → ℂ := fun z => value (g z) with hG
  have hrm : ∀ z ∈ R, pt z ∈ pt '' AnnularCut.ring m := fun z hz => ⟨z, hz, rfl⟩
  have hnp : ∀ z ∈ R, g z ≠ pole := fun z hz h =>
    pole_notin_outer I hI (h ▸ (hext.1.2.2.1.mapsTo (hrm z hz)).1)
  have hgG : ∀ z ∈ R, g z = pt (G z) := by
    intro z hz
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 (hnp z hz)
    show g z = pt (value (g z))
    rw [← hw]
    rfl
  have hgim : g '' R = pt '' (D '' ball 0 1 \ X) := by
    rw [hKimg, ← hext.1.2.2.1.image_eq, image_image]
    rfl
  have hGim : G '' R = D '' ball 0 1 \ X := by
    apply OnePoint.coe_injective.image_injective
    change _ = pt '' (D '' ball 0 1 \ X)
    rw [← hgim]
    change pt '' (G '' R) = g '' R
    rw [image_image]
    exact image_congr fun z hz => (hgG z hz).symm
  have hGi : InjOn G R := by
    intro a ha b hb e
    have h1 : g a = g b := by rw [hgG a ha, hgG b hb, e]
    exact OnePoint.coe_injective (hext.1.2.2.1.injOn (hrm a ha) (hrm b hb) h1)
  have hGd : DifferentiableOn ℂ G R := fun z hz =>
    (hext.1.2.2.2.2 z (hrm z hz) (hnp z hz)).differentiableWithinAt
  have hGm : MapsTo G R (D '' ball 0 1) := fun z hz => (hGim ▸ mem_image_of_mem G hz : G z ∈ D '' ball 0 1 \ X).1
  have hFimg : (E ∘ G) '' R = ball 0 1 \ (E '' X) := by
    rw [image_comp, hGim, hEi.image_sdiff_subset hKs, hEimg]
  have hb : BijOn (E ∘ G) R (ball 0 1 \ (E '' X)) := by
    rw [← hFimg]
    exact InjOn.bijOn_image fun a ha b hb e => hGi ha hb (hEi (hGm ha) (hGm hb) e)
  have hXc : IsCompact (E '' X) := hKc.image_of_continuousOn (hEd.continuousOn.mono hKs)
  refine ⟨E ∘ G, ringMap_of hm hXc hKball (hEd.comp hGd hGm) hb fun z hz => ?_, hKball⟩
  have hz0 : z ≠ 0 := norm_pos_iff.1 (hz ▸ Real.exp_pos _)
  have hw0 : (log z + m).re = 0 := by
    rw [add_re, log_re, ofReal_re, hz, Real.log_exp]
    ring
  have hfill : g z ∈ I.stub.trace := by
    have := sI.edge _ hw0
    show I.map (pt z) ∈ I.stub.trace
    rwa [AnnularCut.logPoint, ← hmdef, add_sub_cancel_right, exp_log hz0] at this
  have hsub : I.stub.trace ⊆ I.fill := fun p hp h => connectedComponentIn_subset _ _ h hp
  have hzc : z ∈ closure R := by
    have hw : log z + m ∈ closure (strip m) := by
      have e : strip m = re ⁻¹' Ioo 0 m := rfl
      rw [e, Complex.closure_preimage_re, closure_Ioo hm.ne]
      show (log z + m).re ∈ Icc 0 m
      rw [hw0]
      exact ⟨le_rfl, hm.le⟩
    have hc : Continuous fun w : ℂ => exp (w - m) := continuous_exp.comp (continuous_id.sub continuous_const)
    have h1 := image_closure_subset_closure_image hc (mem_image_of_mem (fun w : ℂ => exp (w - m)) hw)
    rw [add_sub_cancel_right, exp_log hz0] at h1
    refine closure_mono (image_subset_iff.2 fun w hw => ?_) h1
    refine ⟨?_, ?_⟩
    · rw [norm_exp]; apply Real.exp_lt_exp.2; simp; linarith [hw.1]
    · rw [norm_exp]; apply Real.exp_lt_one_iff.2; simp; linarith [hw.2]
  have hgc : ContinuousOn g (closure R) := by
    refine hext.2.comp OnePoint.continuous_coe.continuousOn fun z hz => ?_
    exact image_closure_subset_closure_image OnePoint.continuous_coe (mem_image_of_mem _ hz)
  obtain ⟨x, hx⟩ := OnePoint.ne_infty_iff_exists.1 (show g z ≠ pole from fun h =>
    pole_notin_outer I hI (hI.2.1 (h ▸ hsub hfill)))
  have hxX : x ∈ X := by
    show pt x ∈ I.fill
    rw [show pt x = g z from hx]
    exact hsub hfill
  have h1 : Tendsto g (𝓝[R] z) (𝓝 (pt x)) := by
    rw [show pt x = g z from hx]
    exact (hgc z hzc).mono subset_closure
  have h2 : Tendsto G (𝓝[R] z) (𝓝 x) := by
    have h3 : ContinuousAt value (pt x) := OnePoint.continuousAt_coe.2 (by exact continuousAt_id)
    exact h3.tendsto.comp h1
  refine ⟨E x, mem_image_of_mem _ hxX, ?_⟩
  exact ((hEd.continuousOn.continuousAt (hDo'.mem_nhds (hKs hxX))).tendsto).comp h2

theorem time_det (e e' : PlaneRay) (s s' : ℝ) (hg : e.generated) (hg' : e'.generated)
    (heq : e.prefixTo s = e'.prefixTo s') : s = s' := by
  have htr : e.trace s = e'.trace s' := by
    rw [← IGBlueprint.Lib.N26_1.prefixTo_finiteTrace_eq (hg s), ← IGBlueprint.Lib.N26_1.prefixTo_finiteTrace_eq (hg' s'), heq]
  exact IGBlueprint.Lib.N26_1.reciprocalDisk_time_unique (mem_insert 0 _) ((hg s).2.2.2 s le_rfl).2.1.1
    (htr ▸ ((hg' s').2.2.2 s' le_rfl).2.1.1)

/-- The reading of the new strip in the old one is fixed by its limit at the outer edge. -/
theorem phi_unique (I J : AnnularCut) (hI : I.marked) (hJm : 0 < J.modulus) (Φ Φ' : ℂ → ℂ)
    (hc : ContinuousOn Φ J.openStrip) (hc' : ContinuousOn Φ' J.openStrip)
    (hv : ∀ w ∈ J.openStrip, Φ w ∈ I.openStrip ∧ I.logPoint (Φ w) = J.logPoint w)
    (hv' : ∀ w ∈ J.openStrip, Φ' w ∈ I.openStrip ∧ I.logPoint (Φ' w) = J.logPoint w)
    (hm : Tendsto Φ (𝓝[J.openStrip] (J.modulus : ℂ)) (𝓝 (I.modulus : ℂ)))
    (hm' : Tendsto Φ' (𝓝[J.openStrip] (J.modulus : ℂ)) (𝓝 (I.modulus : ℂ))) : EqOn Φ Φ' J.openStrip := by
  have hS : IsPreconnected J.openStrip :=
    ((convex_Ioo (0 : ℝ) J.modulus).linear_preimage Complex.reLm).isPreconnected
  have hne : (𝓝[J.openStrip] (J.modulus : ℂ)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot]
    have : J.openStrip = Complex.re ⁻¹' Ioo 0 J.modulus := rfl
    rw [this, Complex.closure_preimage_re, closure_Ioo hJm.ne]
    exact ⟨hJm.le, le_rfl⟩
  have hring : ∀ z ∈ I.openStrip, pt (Complex.exp (z - I.modulus)) ∈ pt '' AnnularCut.ring I.modulus := by
    intro z hz
    have h0 : z.re ∈ Ioo 0 I.modulus := hz
    refine ⟨_, ⟨?_, ?_⟩, rfl⟩
    · rw [Complex.norm_exp]
      apply Real.exp_lt_exp.2
      simp; linarith [h0.1]
    · rw [Complex.norm_exp, Real.exp_lt_one_iff]
      simp; linarith [h0.2]
  have hg : ∀ w ∈ J.openStrip, ∃ n : ℤ, (Φ w - Φ' w).im / (2 * π) = n ∧ Φ w - Φ' w = n * (2 * π * Complex.I) := by
    intro w hw
    have h := (hv w hw).2.trans (hv' w hw).2.symm
    have h1 := hI.2.2.2.2.1.1.2.2.1.injOn (hring _ (hv w hw).1) (hring _ (hv' w hw).1) h
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (OnePoint.coe_injective h1)
    have e : Φ w - Φ' w = n * (2 * π * Complex.I) := by linear_combination hn
    refine ⟨n, ?_, e⟩
    rw [e]
    simp [Real.pi_ne_zero]
  have hgc : ContinuousOn (fun w => (Φ w - Φ' w).im / (2 * π)) J.openStrip :=
    (Complex.continuous_im.comp_continuousOn (hc.sub hc')).div_const _
  have key : ∀ a ∈ J.openStrip, ∀ b ∈ J.openStrip, ¬ (Φ a - Φ' a).im / (2 * π) < (Φ b - Φ' b).im / (2 * π) := by
    intro a ha b hb hlt
    obtain ⟨na, ea, -⟩ := hg a ha
    obtain ⟨nb, eb, -⟩ := hg b hb
    have hn : na < nb := by rw [ea, eb] at hlt; exact_mod_cast hlt
    have h1 : (na : ℝ) + 1 / 2 ∈ Icc ((Φ a - Φ' a).im / (2 * π)) ((Φ b - Φ' b).im / (2 * π)) := by
      rw [ea, eb]
      have : (na : ℝ) + 1 ≤ nb := by exact_mod_cast hn
      constructor <;> linarith
    obtain ⟨c, hc1, e⟩ := hS.intermediate_value ha hb hgc h1
    obtain ⟨n, en, -⟩ := hg c hc1
    simp only at e
    rw [en] at e
    have : (2 : ℤ) * n = 2 * na + 1 := by
      have : (2 : ℝ) * n = 2 * na + 1 := by rw [e]; ring
      exact_mod_cast this
    omega
  intro w hw
  obtain ⟨n, en, hn⟩ := hg w hw
  have hlim : Tendsto (fun z => Φ z - Φ' z) (𝓝[J.openStrip] (J.modulus : ℂ)) (𝓝 0) := by
    simpa using hm.sub hm'
  have hev : (fun z => Φ z - Φ' z) =ᶠ[𝓝[J.openStrip] (J.modulus : ℂ)] fun _ => Φ w - Φ' w := by
    refine eventually_nhdsWithin_of_forall fun z hz => ?_
    obtain ⟨m, em, hzm⟩ := hg z hz
    have : m = n := by
      have : (Φ z - Φ' z).im / (2 * π) = (Φ w - Φ' w).im / (2 * π) :=
        le_antisymm (not_lt.1 (key w hw z hz)) (not_lt.1 (key z hz w hw))
      rw [em, en] at this
      exact_mod_cast this
    show Φ z - Φ' z = Φ w - Φ' w
    rw [hzm, hn, this]
  exact sub_eq_zero.1 (tendsto_nhds_unique (hlim.congr' hev) tendsto_const_nhds).symm


/-! ## `BackDet`: the stub and the driver of the old cut are read from the grown cut -/

theorem unit_compl_point (z : ℂ) : IsPreconnected ({pt z}ᶜ : Set Sph) := by
  have h1 : IsPreconnected ({z}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (by simp [Complex.rank_real_complex]) z).isPreconnected
  have h2 : IsPreconnected (pt '' ({z}ᶜ : Set ℂ)) := h1.image _ OnePoint.continuous_coe.continuousOn
  have hd : Dense ({z}ᶜ : Set ℂ) := dense_compl_singleton z
  refine h2.subset_closure ?_ ?_
  · rintro _ ⟨w, hw, rfl⟩ h
    exact hw (OnePoint.coe_injective h)
  · intro p hp
    have h3 : DenseRange ((↑) : ℂ → Sph) := OnePoint.denseRange_coe
    have h4 : Dense (pt '' ({z}ᶜ : Set ℂ)) :=
      h3.dense_image (show Continuous (pt : ℂ → Sph) from OnePoint.continuous_coe) hd
    exact h4 p

/-- A prefix of a prefix of a generated ray is a prefix of the ray. -/
theorem part_prefixTo {e : PlaneRay} (hg : e.generated) (t : ℝ) (u : unitInterval) (hu : 0 < (u : ℝ))
    (hne : ∃ x ∈ Icc (0 : ℝ) 1, (e.prefixTo t).run x ≠ (e.prefixTo t).run 0) :
    ∃ U : ℝ, 0 < U ∧ (e.prefixTo t).part 0 u = e.prefixTo (t + Real.log U) ∧ (U = 1 → (u : ℝ) = 1) := by
  set F : ℝ → Sph := fun x => if x ≤ 0 then pt 0 else pt (e.η (t + Real.log x)) with hFdef
  have hF : ContinuousOn F unitInterval := IGBlueprint.Lib.N27_1.PrefixState.continuousOn_prefixFun hg t
  have hc : e.prefixTo t = Curve.ofFun F := rfl
  set p : RawCurve := IGBlueprint.Lib.N5_2.rawOf F with hpdef
  have hp : ∀ u : unitInterval, p u = F u := fun u => IGBlueprint.Lib.N1_2.ofFun_spec hF u
  have hcr : Curve.ofFun F = Curve.ofRaw p := rfl
  have hex : ∃ U : unitInterval, p U ≠ p 0 := by
    by_contra h
    push Not at h
    obtain ⟨x, hx, hxne⟩ := hne
    apply hxne
    have htr : (e.prefixTo t).trace = range p := by
      rw [hc, hcr, IGBlueprint.Lib.N15_3G1Cut.trace_ofRaw]
    have hmem : ∀ y ∈ Icc (0 : ℝ) 1, (e.prefixTo t).run y = p 0 := by
      intro y hy
      have : (e.prefixTo t).run y ∈ range p := htr ▸ mem_image_of_mem _ hy
      obtain ⟨v, hv⟩ := this
      rw [← hv, h v]
    rw [hmem x hx, hmem 0 ⟨le_rfl, zero_le_one⟩]
  obtain ⟨V, hV⟩ := hex
  have hL : 0 < Curve.clock p 1 := IGBlueprint.Lib.N5_2.clock_pos_of_ne p hV
  obtain ⟨U, hUu⟩ := IGBlueprint.Lib.N4_3Rep.Phi_surj p hL u
  have hU0 : 0 < (U : ℝ) := by
    rcases U.2.1.eq_or_lt with h | h
    · have hU : U = 0 := Subtype.ext h.symm
      rw [hU, IGBlueprint.Lib.N4_3Rep.Phi_zero p hL] at hUu
      rw [← hUu] at hu
      exact absurd hu (lt_irrefl 0)
    · exact h
  have hΦ : 0 < (IGBlueprint.Lib.N4_3Rep.Phi p U : ℝ) := by rw [hUu]; exact hu
  refine ⟨U, hU0, ?_, fun h1 => ?_⟩
  · rw [hc, ← hUu, IGBlueprint.Lib.N1_1J.part0_Phi hF hL U hΦ]
    show Curve.ofFun (fun x => F (U * x)) =
      Curve.ofFun fun x => if x ≤ 0 then pt 0 else pt (e.η (t + Real.log U + Real.log x))
    congr 1
    funext x
    by_cases hx : x ≤ 0
    · have hUx : (U : ℝ) * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hU0.le hx
      rw [if_pos hx]
      exact if_pos hUx
    · have hx' : 0 < x := lt_of_not_ge hx
      have hUx : ¬ (U : ℝ) * x ≤ 0 := not_le.2 (mul_pos hU0 hx')
      rw [if_neg hx]
      show F _ = _
      rw [hFdef]
      simp only
      rw [if_neg hUx, Real.log_mul hU0.ne' hx'.ne', add_assoc]
  · have hU : U = 1 := Subtype.ext h1
    rw [hU, IGBlueprint.Lib.N4_3Rep.Phi_one p hL] at hUu
    rw [← hUu]
    rfl

theorem stub_eq_of_part (I I' : AnnularCut) (hI : I.marked) (hI' : I'.marked) (ho : I.outer = I'.outer)
    (hm : I.modulus = I'.modulus) (u : ℝ) (hu : u ∈ unitInterval) (hpart : I'.stub.part 0 u = I.stub) :
    I.stub = I'.stub := by
  have htr : I.stub.trace ⊆ I'.stub.trace := by
    rw [← hpart, IGBlueprint.Lib.N15_1.trace_part I'.stub le_rfl hu.1 hu.2]
    exact image_mono (Icc_subset_Icc_right hu.2)
  have hfill : I.fill ⊆ I'.fill :=
    compl_subset_compl.2 (connectedComponentIn_mono pole (compl_subset_compl.2 htr))
  have hfill' : I'.fill ⊆ I.fill := by
    obtain ⟨F, hF, -⟩ := cut_ringMap I hI
    obtain ⟨F', hF', hsub'⟩ := cut_ringMap I' hI'
    rw [ho] at hF
    obtain ⟨-, hDi, -⟩ := chart_facts I' hI'
    obtain ⟨-, hKs, -⟩ := hole_facts I' hI'
    have hXX : pt ⁻¹' I.fill ⊆ pt ⁻¹' I'.fill := preimage_mono hfill
    set D := localCoord I'.outer.diskChart with hD
    set E := Function.invFunOn D (ball 0 1) with hE
    have hEX : E '' (pt ⁻¹' I'.fill) ⊆ E '' (pt ⁻¹' I.fill) := by
      by_contra hne
      have := smaller_modulus hF hF' (image_mono hXX) hne hsub'
      exact absurd this (by rw [hm]; exact lt_irrefl _)
    intro q hq
    have hqp : q ≠ pole := fun h => pole_notin_outer I' hI' (hI'.2.1 (h ▸ hq))
    obtain ⟨x, hx⟩ := OnePoint.ne_infty_iff_exists.1 hqp
    subst hx
    have hxK : x ∈ pt ⁻¹' I'.fill := hq
    obtain ⟨y, hy, hxy⟩ := hEX (mem_image_of_mem E hxK)
    have hDE : ∀ z ∈ D '' ball 0 1, D (E z) = z := fun z hz =>
      (hDi.bijOn_image).surjOn.rightInvOn_invFunOn hz
    have hyx : y = x := by
      rw [← hDE y (hKs (hXX hy)), ← hDE x (hKs hxK), hxy]
    exact hyx ▸ hy
  have hfe : I.fill = I'.fill := Subset.antisymm hfill hfill'
  obtain ⟨e, hg, he, -⟩ := hI.2.2.2.2.2.2.2.1
  obtain ⟨e', hg', he', -⟩ := hI'.2.2.2.2.2.2.2.1
  have hst : ∀ (J : AnnularCut) (f : PlaneRay), f.generated → J.stub = f.prefixTo J.time →
      J.stub.trace = pt '' f.trace J.time := by
    intro J f hf h
    rw [h, IGBlueprint.Lib.N26_1.prefixTo_eq_ofRaw_of_geometricTo (hf J.time),
      IGBlueprint.Lib.N15_3G1Cut.trace_ofRaw, IGBlueprint.Lib.N30_1PrefixParts.range_prefixRaw]
    rfl
  have hunb : unboundedComp (e.trace I.time) = unboundedComp (e'.trace I'.time) := by
    unfold unboundedComp
    rw [← hst I e hg he, ← hst I' e' hg' he']
    exact compl_injective hfe
  have htime : I.time = I'.time := by
    have h1 := ((hg I.time).2.2.2 I.time le_rfl).2.1.1
    have h2 := ((hg' I'.time).2.2.2 I'.time le_rfl).2.1.1
    have h3 : ∃ f, reciprocalDisk (e.trace I.time) I'.time f := by
      refine ⟨(e'.inv I'.time), ?_⟩
      unfold reciprocalDisk at h2 ⊢
      rw [hunb]
      exact h2
    obtain ⟨f, h3⟩ := h3
    exact IGBlueprint.Lib.N26_1.reciprocalDisk_time_unique (mem_insert 0 _) h1 h3
  by_cases hcon : ∀ x ∈ Icc (0 : ℝ) 1, I'.stub.run x = I'.stub.run 0
  · rw [← hpart]
    have : I'.stub.part 0 u = I'.stub.part 0 1 := by
      unfold Curve.part
      refine IGBlueprint.Lib.N1_2.ofFun_congr fun s hs => ?_
      refine (hcon _ ?_).trans (hcon _ ?_).symm
      all_goals
        have h1 := mul_nonneg hu.1 hs.1
        have h2 : u * s ≤ 1 := mul_le_one₀ hu.2 hs.1 hs.2
        exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rw [this, IGBlueprint.Lib.N1_1.part_zero_one]
  push Not at hcon
  have hne' : ∃ x ∈ Icc (0 : ℝ) 1, (e'.prefixTo I'.time).run x ≠ (e'.prefixTo I'.time).run 0 := he' ▸ hcon
  rcases hu.1.eq_or_lt with h0 | h0
  · exfalso
    have hx0 : I.stub.trace ⊆ {I'.stub.run 0} := by
      rw [← hpart, IGBlueprint.Lib.N15_1.trace_part I'.stub le_rfl hu.1 hu.2, ← h0, Icc_self, image_singleton]
    have hx : I'.stub.run 0 ∈ I'.fill := by
      intro h
      exact connectedComponentIn_subset _ _ h ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    have hxp : I'.stub.run 0 ≠ pole := fun h => pole_notin_outer I' hI' (hI'.2.1 (h ▸ hx))
    obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 hxp
    have hfz : I.fill ⊆ {pt z} := by
      have h1 : ({pt z}ᶜ : Set Sph) ⊆ connectedComponentIn I.stub.traceᶜ pole := by
        refine (unit_compl_point z).subset_connectedComponentIn (by
          simp only [mem_compl_iff, mem_singleton_iff]
          exact (OnePoint.infty_ne_coe z)) (compl_subset_compl.2 ?_)
        rw [show pt z = I'.stub.run 0 from hz]
        exact hx0
      have h2 := compl_subset_compl.2 h1
      rwa [compl_compl] at h2
    obtain ⟨x, hxm, hxne⟩ := hcon
    apply hxne
    have hin : ∀ y ∈ Icc (0 : ℝ) 1, I'.stub.run y = pt z := by
      intro y hy
      refine hfz (hfill' fun h => ?_)
      exact connectedComponentIn_subset _ _ h ⟨y, hy, rfl⟩
    rw [hin x hxm, hin 0 ⟨le_rfl, zero_le_one⟩]
  · obtain ⟨U, hU0, hUp, hU1⟩ := part_prefixTo hg' I'.time ⟨u, hu⟩ h0 hne'
    have heq : e.prefixTo I.time = e'.prefixTo (I'.time + Real.log U) := by
      rw [← he, ← hpart, he']
      exact hUp
    have ht := time_det e e' _ _ hg hg' heq
    have hlog : Real.log U = 0 := by rw [htime] at ht; linarith
    have hU : U = 1 := by
      have := Real.exp_log hU0
      rw [hlog, Real.exp_zero] at this
      exact this.symm
    have hu1 : u = 1 := hU1 hU
    rw [← hpart, hu1, IGBlueprint.Lib.N1_1.part_zero_one]

theorem stub_eq (I I' J : AnnularCut) (hI : I.marked) (hI' : I'.marked) (ho : I.outer = I'.outer)
    (hm : I.modulus = I'.modulus) (h : I.stub.Prefix J.stub) (h' : I'.stub.Prefix J.stub) : I.stub = I'.stub := by
  obtain ⟨a, ha, ea⟩ := h
  obtain ⟨b, hb, eb⟩ := h'
  have key : ∀ (K K' : AnnularCut), K.marked → K'.marked → K.outer = K'.outer → K.modulus = K'.modulus →
      ∀ s t : ℝ, s ∈ unitInterval → t ∈ unitInterval → s ≤ t → J.stub.part 0 s = K.stub →
      J.stub.part 0 t = K'.stub → K.stub = K'.stub := by
    intro K K' hK hK' hoK hmK s t hs ht hst es et
    have hu : ∃ u ∈ unitInterval, K'.stub.part 0 u = K.stub := by
      rcases ht.1.eq_or_lt with h0 | h0
      · have hs0 : s = 0 := le_antisymm (hst.trans h0.symm.le) hs.1
        refine ⟨0, unitInterval.zero_mem, ?_⟩
        rw [← et, IGBlueprint.Lib.N1_1.part_part J.stub ht unitInterval.zero_mem, mul_zero, ← es, hs0]
      · have hu : s / t ∈ unitInterval := ⟨div_nonneg hs.1 h0.le, (div_le_one h0).2 hst⟩
        refine ⟨s / t, hu, ?_⟩
        rw [← et, IGBlueprint.Lib.N1_1.part_part J.stub ht hu, mul_div_cancel₀ _ h0.ne', es]
    obtain ⟨u, hu, e⟩ := hu
    exact stub_eq_of_part K K' hK hK' hoK hmK u hu e
  rcases le_total a b with hab | hab
  · exact key I I' hI hI' ho hm a b ha hb hab ea eb
  · exact (key I' I hI' hI ho.symm hm.symm b a hb ha hab eb ea).symm

/-! ### The driver -/

theorem close_eq (I : AnnularCut) (sI : StripFacts I) {z z' : ℂ} (hz : z ∈ strip I.modulus)
    (hz' : z' ∈ strip I.modulus) (h : value (I.logPoint z) = value (I.logPoint z'))
    (hd : ‖z' - z‖ < 2 * π) : z' = z := by
  obtain ⟨n, hn⟩ := (sI.inj z hz z' hz').1 h
  have h1 : ‖z' - z‖ = |(n : ℝ)| * (2 * π) := by
    rw [hn, add_sub_cancel_left, norm_mul, show (τ : ℂ) = 2 * π * Complex.I from rfl]
    simp [abs_of_pos Real.pi_pos]
  have h2 : |(n : ℝ)| < 1 := by
    have := h1 ▸ hd
    nlinarith [Real.pi_pos]
  have h3 : n = 0 := by
    have : |n| < 1 := by exact_mod_cast h2
    exact Int.abs_lt_one_iff.1 this
  rw [hn, h3]
  simp

/-- A simple piece in the half-open strip is not sent to one point on any interval. -/
theorem not_const (I : AnnularCut) (hI : I.marked) (b : unitInterval → ℂ) (hbc : Continuous b)
    (hbi : Function.Injective b) (hre : ∀ s, (b s).re ∈ Ico 0 I.modulus) {s1 s2 : unitInterval} (h12 : s1 < s2)
    (hc : ∀ s ∈ Icc s1 s2, I.logPoint (b s) = I.logPoint (b s1)) : False := by
  have sI := strip_facts I hI
  have hm : 0 < I.modulus := hI.2.2.2.1
  by_cases hcase : ∃ s ∈ Ioo s1 s2, 0 < (b s).re
  · obtain ⟨s, hs, hpos⟩ := hcase
    have hbs : b s ∈ strip I.modulus := ⟨hpos, (hre s).2⟩
    have hne : (𝓝[>] s).NeBot := nhdsGT_neBot_of_exists_gt ⟨s2, hs.2⟩
    have h1 : ∀ᶠ x in 𝓝[>] s, x ∈ Ioo s1 s2 := nhdsWithin_le_nhds (Ioo_mem_nhds hs.1 hs.2)
    have h2 : ∀ᶠ x in 𝓝[>] s, b x ∈ strip I.modulus :=
      nhdsWithin_le_nhds (hbc.continuousAt.preimage_mem_nhds ((isOpen_strip _).mem_nhds hbs))
    have h3 : ∀ᶠ x in 𝓝[>] s, ‖b x - b s‖ < 2 * π := by
      have : Tendsto (fun x => ‖b x - b s‖) (𝓝 s) (𝓝 0) := by
        have := ((hbc.tendsto s).sub_const (b s)).norm
        simpa using this
      exact nhdsWithin_le_nhds (this.eventually (gt_mem_nhds (by positivity)))
    obtain ⟨x, ⟨⟨hx1, hx2⟩, hx3⟩, hx4⟩ := (((h1.and h2).and h3).and self_mem_nhdsWithin).exists
    have e1 : I.logPoint (b x) = I.logPoint (b s) :=
      (hc x (Ioo_subset_Icc_self hx1)).trans (hc s (Ioo_subset_Icc_self hs)).symm
    have := close_eq I sI hbs hx2 (congrArg value e1).symm hx3
    exact (ne_of_gt (show s < x from hx4)) (hbi this)
  · push Not at hcase
    have hz : ∀ s ∈ Ioo s1 s2, (b s).re = 0 := fun s hs => le_antisymm (hcase s hs) (hre s).1
    obtain ⟨p, hp1, hp2⟩ := exists_between h12
    obtain ⟨q, hq1, hq2⟩ := exists_between hp2
    have hsub : uIcc p q ⊆ Ioo s1 s2 := by
      rw [uIcc_of_le hq1.le]
      exact fun x hx => ⟨hp1.trans_le hx.1, hx.2.trans_lt hq2⟩
    have hpm : p ∈ Ioo s1 s2 := hsub left_mem_uIcc
    have hqm : q ∈ Ioo s1 s2 := hsub right_mem_uIcc
    set c := (b p).im with hcdef
    set d := (b q).im with hddef
    have hcd : c ≠ d := by
      intro h
      have : b p = b q := Complex.ext (by rw [hz p hpm, hz q hqm]) h
      exact hq1.ne (hbi this)
    set y0 := (c + d) / 2 with hy0
    set δ := min (|c - d| / 4) (I.modulus / 2) with hδdef
    have hδ : 0 < δ := lt_min (by
      have : 0 < |c - d| := abs_pos.2 (sub_ne_zero.2 hcd)
      positivity) (by positivity)
    have hδm : δ < I.modulus := (min_le_right _ _).trans_lt (by linarith)
    have hedge : ∀ y ∈ Icc (y0 - δ) (y0 + δ), I.logPoint (y * Complex.I) = I.logPoint (b s1) := by
      intro y hy
      have h4 : δ ≤ |c - d| / 4 := min_le_left _ _
      have hy' : y ∈ uIcc c d := by
        rcases le_total c d with h | h
        · rw [uIcc_of_le h]
          rw [abs_of_nonpos (sub_nonpos.2 h)] at h4
          exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
        · rw [uIcc_of_ge h]
          rw [abs_of_nonneg (sub_nonneg.2 h)] at h4
          exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have hcont : ContinuousOn (fun x => (b x).im) (uIcc p q) :=
        (Complex.continuous_im.comp hbc).continuousOn
      obtain ⟨x, hx, hxy⟩ := intermediate_value_uIcc hcont hy'
      have hbx : b x = y * Complex.I :=
        Complex.ext (by simp [hz x (hsub hx)]) (by simpa using hxy)
      rw [← hbx]
      exact hc x (Ioo_subset_Icc_self (hsub hx))
    set Q : ℂ → ℂ := fun w => value (I.logPoint w) with hQ
    set U : Set ℂ := Ioo 0 δ ×ℂ Ioo (y0 - δ) (y0 + δ) with hU
    set Kc : Set ℂ := Icc 0 δ ×ℂ Icc (y0 - δ) (y0 + δ) with hKc
    have hUK : U ⊆ Kc := fun w hw => ⟨Ioo_subset_Icc_self hw.1, Ioo_subset_Icc_self hw.2⟩
    have hUS : U ⊆ strip I.modulus := fun w hw => ⟨hw.1.1, hw.1.2.trans hδm⟩
    have hKQ : ContinuousOn Q Kc := by
      intro w hw
      have hw' : w.re ∈ Ico 0 I.modulus := ⟨hw.1.1, hw.1.2.trans_lt hδm⟩
      have h1 : ContinuousWithinAt I.logPoint Kc w :=
        (sI.cont.mono fun z hz => ⟨hz.1.1, hz.1.2.trans hδm.le⟩) w hw
      have h2 : ContinuousAt value (I.logPoint w) := by
        obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 (sI.fin w hw')
        rw [← hz]
        exact OnePoint.continuousAt_coe.2 (by exact continuousAt_id)
      exact h2.comp_continuousWithinAt h1
    obtain ⟨M, hM⟩ := (isCompact_Icc.reProdIm isCompact_Icc).exists_bound_of_continuousOn hKQ
    have hlim : ∀ y ∈ Ioo (y0 - δ) (y0 + δ), Tendsto Q (𝓝[U] (y * Complex.I)) (𝓝 (value (I.logPoint (b s1)))) := by
      intro y hy
      have hmem : (y * Complex.I : ℂ) ∈ Kc := by
        refine ⟨?_, ?_⟩
        · show (y * Complex.I : ℂ).re ∈ Icc 0 δ
          simp [hδ.le]
        · show (y * Complex.I : ℂ).im ∈ Icc (y0 - δ) (y0 + δ)
          simpa using Ioo_subset_Icc_self hy
      have h1 := ((hKQ _ hmem).mono hUK).tendsto
      have h2 : Q (y * Complex.I) = value (I.logPoint (b s1)) :=
        congrArg value (hedge y (Ioo_subset_Icc_self hy))
      rwa [h2] at h1
    obtain ⟨w0, hw0, hev⟩ := const_of_edge (Φ := Q) (a := value (I.logPoint (b s1))) (y0 := y0) (δ0 := δ) (M := M) hδ
      (sI.diff.mono hUS) (fun w hw => hM w (hUK hw)) hlim
    have hUo : IsOpen U := isOpen_Ioo.reProdIm isOpen_Ioo
    have hne : (𝓝[≠] w0).NeBot := inferInstance
    have h1 : ∀ᶠ w in 𝓝[≠] w0, w ∈ U := nhdsWithin_le_nhds (hUo.mem_nhds hw0)
    have h2 : ∀ᶠ w in 𝓝[≠] w0, Q w = value (I.logPoint (b s1)) := nhdsWithin_le_nhds hev
    have h3 : ∀ᶠ w in 𝓝[≠] w0, ‖w - w0‖ < 2 * π := by
      have : Tendsto (fun w => ‖w - w0‖) (𝓝 w0) (𝓝 0) := by
        have := ((continuous_id.tendsto w0).sub_const w0).norm
        simpa using this
      exact nhdsWithin_le_nhds (this.eventually (gt_mem_nhds (by positivity)))
    obtain ⟨w, ⟨⟨hw1, hw2⟩, hw3⟩, hw4⟩ := (((h1.and h2).and h3).and self_mem_nhdsWithin).exists
    have e0 : Q w0 = value (I.logPoint (b s1)) := hev.self_of_nhds
    exact hw4 (close_eq I sI (hUS hw0) (hUS hw1) (e0.trans hw2.symm) hw3)

theorem conc_low {p q : RawCurve} (h : p 1 = q 0) (t : unitInterval) (ht : (t : ℝ) ≤ 1 / 2) :
    IGBlueprint.Lib.N1_1J.conc (p, q) t = p (projIcc 0 1 zero_le_one (2 * (t : ℝ))) := by
  unfold IGBlueprint.Lib.N1_1J.conc
  rw [dif_pos h]
  change IGBlueprint.Lib.N1_1J.concF p q t = _
  unfold IGBlueprint.Lib.N1_1J.concF
  rw [if_pos ht]

theorem conc_high {p q : RawCurve} (h : p 1 = q 0) (t : unitInterval) (ht : 1 / 2 ≤ (t : ℝ)) :
    IGBlueprint.Lib.N1_1J.conc (p, q) t = q (projIcc 0 1 zero_le_one (2 * (t : ℝ) - 1)) := by
  unfold IGBlueprint.Lib.N1_1J.conc
  rw [dif_pos h]
  change IGBlueprint.Lib.N1_1J.concF p q t = _
  unfold IGBlueprint.Lib.N1_1J.concF
  split_ifs with h'
  · have e : (t : ℝ) = 1 / 2 := le_antisymm h' ht
    rw [e, show (2 : ℝ) * (1 / 2) = 1 by norm_num, sub_self, IGBlueprint.Lib.N1_1J.proj_one,
      IGBlueprint.Lib.N1_1J.proj_zero]
    exact h
  · rfl

def half (s : unitInterval) : unitInterval :=
  ⟨(1 + (s : ℝ)) / 2, by linarith [s.2.1], by linarith [s.2.2]⟩

theorem half_mono {s t : unitInterval} (h : s ≤ t) : half s ≤ half t := by
  have h' : (s : ℝ) ≤ t := h
  show (1 + (s : ℝ)) / 2 ≤ (1 + (t : ℝ)) / 2
  linarith

theorem conc_half {r g : RawCurve} (h : r 1 = g 0) (s : unitInterval) :
    IGBlueprint.Lib.N1_1J.conc (r, g) (half s) = g s := by
  rw [conc_high h (half s) (by show 1 / 2 ≤ (1 + (s : ℝ)) / 2; linarith [s.2.1])]
  have e : 2 * ((half s : unitInterval) : ℝ) - 1 = s := by
    show 2 * ((1 + (s : ℝ)) / 2) - 1 = s
    ring
  rw [e, projIcc_val]

theorem conc_image {r g : RawCurve} (h : r 1 = g 0) (s : unitInterval) :
    IGBlueprint.Lib.N1_1J.conc (r, g) '' Iic (half s) = range r ∪ g '' Iic s := by
  apply Subset.antisymm
  · rintro _ ⟨u, hu, rfl⟩
    rcases le_total (u : ℝ) (1 / 2) with h' | h'
    · exact Or.inl ⟨_, (conc_low h u h').symm⟩
    · refine Or.inr ⟨_, ?_, (conc_high h u h').symm⟩
      have h2 : (u : ℝ) ≤ (1 + (s : ℝ)) / 2 := hu
      have h3 : 2 * (u : ℝ) - 1 ∈ unitInterval := ⟨by linarith, by linarith [u.2.2]⟩
      rw [projIcc_of_mem zero_le_one h3]
      show 2 * (u : ℝ) - 1 ≤ s
      linarith
  · rintro _ (⟨v, rfl⟩ | ⟨v, hv, rfl⟩)
    · have hv2 : (v : ℝ) / 2 ∈ unitInterval := ⟨by linarith [v.2.1], by linarith [v.2.2]⟩
      refine ⟨⟨_, hv2⟩, ?_, ?_⟩
      · show (v : ℝ) / 2 ≤ (1 + (s : ℝ)) / 2
        linarith [v.2.2, s.2.1]
      · rw [conc_low h _ (by show (v : ℝ) / 2 ≤ 1 / 2; linarith [v.2.2])]
        have e : 2 * ((v : ℝ) / 2) = v := by ring
        show r (projIcc 0 1 zero_le_one (2 * ((v : ℝ) / 2))) = r v
        rw [e, projIcc_val]
    · exact ⟨half v, half_mono hv, conc_half h v⟩

/-- The joined curve adds something to its trace at every later time of the drawn piece. -/
theorem grows_strictly (I : AnnularCut) (hI : I.marked) (b : unitInterval → ℂ) (hbc : Continuous b)
    (hbi : Function.Injective b) (hre : ∀ s, (b s).re ∈ Ico 0 I.modulus) (r g : RawCurve)
    (hg : ∀ s, g s = I.logPoint (b s)) (h : r 1 = g 0) {e : PlaneRay} (heg : e.generated) {t : ℝ}
    (hj : Curve.ofRaw (IGBlueprint.Lib.N1_1J.conc (r, g)) = e.prefixTo t) {s1 s2 : unitInterval} (h12 : s1 ≤ s2)
    (hsub : g '' Iic s2 ⊆ range r ∪ g '' Iic s1) : s1 = s2 := by
  rcases h12.eq_or_lt with h' | h'
  · exact h'
  exfalso
  refine not_const I hI b hbc hbi hre h' fun s hs => ?_
  have himg : IGBlueprint.Lib.N1_1J.conc (r, g) '' Iic (half s)
      = IGBlueprint.Lib.N1_1J.conc (r, g) '' Iic (half s1) := by
    rw [conc_image h, conc_image h]
    apply Subset.antisymm
    · refine union_subset subset_union_left ?_
      exact (image_mono (Iic_subset_Iic.2 hs.2)).trans hsub
    · exact union_subset_union_right _ (image_mono (Iic_subset_Iic.2 hs.1))
  have := IGBlueprint.Lib.N79_1RingEdge.no_retrace heg hj himg
  rw [conc_half h, conc_half h, hg, hg] at this
  exact this.symm

/-- The raw curve of the drawn piece in the sphere, joined to the old stub. -/
theorem piece_data (I J : AnnularCut) (A : Curve) (T : ℝ) (hI : I.marked) (hA : LineData I A)
    (hT : T ∈ Ioo (0 : ℝ) 1) (hs : J.stub = stubAfter I (A.part 0 T)) :
    ∃ (b : unitInterval → ℂ) (g : RawCurve), Continuous b ∧ Function.Injective b ∧
      (∀ s, (b s).re ∈ Ico 0 I.modulus) ∧ b 0 = I.driver * Complex.I ∧ b 1 = value (A.part 0 T).finish ∧
      (∀ s, g s = I.logPoint (b s)) ∧ I.stub.rep 1 = g 0 ∧
      J.stub = Curve.ofRaw (IGBlueprint.Lib.N1_1J.conc (I.stub.rep, g)) := by
  obtain ⟨αc, αi, hpt, h0, hre, h1, hst, -, hfc, hjoin⟩ := line_facts I J A T hI hA hT hs
  set B := A.part 0 T with hB
  set b : unitInterval → ℂ := fun s => value (B.run s) with hb
  have hbc : Continuous b := by
    have := continuousOn_iff_continuous_restrict.1 αc
    exact this
  have hmem : ∀ s : unitInterval, B.run s ∈ B.trace := fun s => mem_image_of_mem _ s.2
  have hgc : Continuous fun s : unitInterval => (I.logPoint ∘ value) (B.run s) :=
    hfc.comp_continuous ((IGBlueprint.Lib.N17_2Window.continuous_run B).comp continuous_subtype_val) hmem
  set g : RawCurve := ⟨fun s : unitInterval => I.logPoint (b s), hgc⟩ with hg
  have hjn : I.stub.rep 1 = g 0 := by
    have h2 : I.stub.finish = I.logPoint (I.driver * Complex.I) := hI.2.2.2.2.2.1.symm
    have h3 : b 0 = I.driver * Complex.I := h0
    show I.stub.rep 1 = I.logPoint (b 0)
    rw [h3, ← h2]
    exact (IGBlueprint.Lib.N17_2Chart.run_coe I.stub 1).symm
  have hmap : B.map (I.logPoint ∘ value) = Curve.ofRaw g := by
    rw [IGBlueprint.Lib.N17_2Chart.map_eq (isCompact_trace' B) subset_rfl hfc]
    congr 1
    refine ContinuousMap.ext fun s => ?_
    rw [IGBlueprint.Lib.N17_2Chart.comp_apply]
    show I.logPoint (value (B.rep s)) = I.logPoint (value (B.run s))
    rw [IGBlueprint.Lib.N17_2Chart.run_coe]
  refine ⟨b, g, hbc, fun x y e => Subtype.ext (αi x.2 y.2 e), fun s => hre _ s.2, h0, h1, fun s => rfl, hjn, ?_⟩
  rw [hs, stubAfter, hmap, ← IGBlueprint.Lib.N8_2Arc.join_ofRaw _ _ hjn, IGBlueprint.Lib.CurveMeas.ofRaw_rep]

theorem driver_eq (I I' J : AnnularCut) (A A' : Curve) (T T' : ℝ) (hI : I.marked) (hI' : I'.marked)
    (hJ : J.marked) (ho : I.outer = I'.outer) (hm : I.modulus = I'.modulus) (hstub : I.stub = I'.stub)
    (hA : LineData I A) (hA' : LineData I' A') (hT : T ∈ Ioo (0 : ℝ) 1) (hT' : T' ∈ Ioo (0 : ℝ) 1)
    (hs : J.stub = stubAfter I (A.part 0 T)) (hs' : J.stub = stubAfter I' (A'.part 0 T'))
    (hg : I.grownAlong (A.part 0 T) J) (hg' : I'.grownAlong (A'.part 0 T') J) : I.driver = I'.driver := by
  have hmap : I.map = I'.map := by
    unfold AnnularCut.map AnnularCut.openStrip AnnularCut.region AnnularCut.fill
    rw [ho, hstub, hm]
  have hlp : ∀ w, I'.logPoint w = I.logPoint w := fun w => by
    unfold AnnularCut.logPoint
    rw [hmap, hm]
  have hopen : I'.openStrip = I.openStrip := by
    unfold AnnularCut.openStrip
    rw [hm]
  have hJm : 0 < J.modulus := hJ.2.2.2.1
  -- the far ends agree
  obtain ⟨Φ, hΦc, hΦv, hΦm, hΦd, -⟩ := hg
  obtain ⟨Φ', hΦc', hΦv', hΦm', hΦd', -⟩ := hg'
  have hΦv'' : ∀ w ∈ J.openStrip, Φ' w ∈ I.openStrip ∧ I.logPoint (Φ' w) = J.logPoint w := fun w hw => by
    have h := hΦv' w hw
    rw [hopen, hlp] at h
    exact h
  have heq := phi_unique I J hI hJm Φ Φ' hΦc hΦc' hΦv hΦv'' hΦm (hm ▸ hΦm')
  have hend : value (A.part 0 T).finish = value (A'.part 0 T').finish := by
    have hne : (𝓝[J.openStrip] (J.driver * Complex.I)).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot]
      have : J.openStrip = Complex.re ⁻¹' Ioo 0 J.modulus := rfl
      rw [this, Complex.closure_preimage_re, closure_Ioo hJm.ne]
      show (J.driver * Complex.I : ℂ).re ∈ Icc 0 J.modulus
      simp [hJm.le]
    exact tendsto_nhds_unique (hΦd.congr' (eventually_nhdsWithin_of_forall heq)) hΦd'
  obtain ⟨b, g, hbc, hbi, hre, hb0, hb1, hgv, hjn, hJs⟩ := piece_data I J A T hI hA hT hs
  obtain ⟨b', g', hbc', hbi', hre', hb0', hb1', hgv', hjn', hJs'⟩ := piece_data I' J A' T' hI' hA' hT' hs'
  have hre'' : ∀ s, (b' s).re ∈ Ico 0 I.modulus := fun s => hm ▸ hre' s
  have hgv'' : ∀ s, g' s = I.logPoint (b' s) := fun s => (hgv' s).trans (hlp _)
  rw [← hstub] at hjn' hJs'
  set r : RawCurve := I.stub.rep with hr
  set C := IGBlueprint.Lib.N1_1J.conc (r, g) with hC
  set C' := IGBlueprint.Lib.N1_1J.conc (r, g') with hC'
  obtain ⟨e, heg, he, -⟩ := hJ.2.2.2.2.2.2.2.1
  have hj : Curve.ofRaw C = e.prefixTo J.time := hJs.symm.trans he
  have hj' : Curve.ofRaw C' = e.prefixTo J.time := hJs'.symm.trans he
  have hmc : matchCost C C' = 0 :=
    IGBlueprint.Lib.matchCost_eq_zero_of_ofRaw_eq (hJs.symm.trans hJs')
  have hmc' : matchCost C' C = 0 :=
    IGBlueprint.Lib.matchCost_eq_zero_of_ofRaw_eq (hJs'.symm.trans hJs)
  have hstr : ∀ s1 s2 : unitInterval, s1 ≤ s2 → g '' Iic s2 ⊆ range r ∪ g '' Iic s1 → s1 = s2 :=
    fun s1 s2 h h' => grows_strictly I hI b hbc hbi hre r g hgv hjn heg hj h h'
  have hstr' : ∀ s1 s2 : unitInterval, s1 ≤ s2 → g' '' Iic s2 ⊆ range r ∪ g' '' Iic s1 → s1 = s2 :=
    fun s1 s2 h h' => grows_strictly I hI b' hbc' hbi' hre'' r g' hgv'' hjn' heg hj' h h'
  have h00 : g 0 = g' 0 := hjn.symm.trans hjn'
  have key : ∀ (g g' : RawCurve) (hjn : r 1 = g 0) (hjn' : r 1 = g' 0),
      matchCost (IGBlueprint.Lib.N1_1J.conc (r, g)) (IGBlueprint.Lib.N1_1J.conc (r, g')) = 0 →
      (∀ s1 s2 : unitInterval, s1 ≤ s2 → g '' Iic s2 ⊆ range r ∪ g '' Iic s1 → s1 = s2) →
      ∀ s, ∃ s', g' s' = g s ∧ range r ∪ g' '' Iic s' = range r ∪ g '' Iic s := by
    intro g g' hjn hjn' hmc hstr s
    rcases (unitInterval.nonneg s).eq_or_lt with h0 | h0
    · have h00 : g' 0 = g 0 := hjn'.symm.trans hjn
      have hs0 : s = 0 := Subtype.ext h0.symm
      subst hs0
      refine ⟨0, h00, ?_⟩
      have e1 : ∀ f : RawCurve, f '' Iic (0 : unitInterval) = {f 0} := fun f => by
        have : Iic (0 : unitInterval) = {0} :=
          Set.ext fun x => ⟨fun h => le_antisymm h (unitInterval.nonneg x), fun h => le_of_eq h⟩
        rw [this, image_singleton]
      rw [e1, e1, h00]
    · obtain ⟨u, hu1, hu2⟩ := IGBlueprint.Lib.N26_1.exists_match_prefix_image hmc (half s)
      rw [conc_half hjn] at hu1
      rw [conc_image hjn] at hu2
      have hu : 1 / 2 < (u : ℝ) := by
        by_contra hle
        push Not at hle
        have hT : IGBlueprint.Lib.N1_1J.conc (r, g') '' Iic u ⊆ range r := by
          rintro _ ⟨v, hv, rfl⟩
          have hv' : (v : ℝ) ≤ u := hv
          exact ⟨_, (conc_low hjn' v (hv'.trans hle)).symm⟩
        have h2 : g '' Iic s ⊆ range r ∪ g '' Iic 0 :=
          (subset_union_right.trans (hu2.le.trans hT)).trans subset_union_left
        have := hstr 0 s (unitInterval.nonneg s) h2
        exact h0.ne (congrArg Subtype.val this)
      have hmem : 2 * (u : ℝ) - 1 ∈ unitInterval := ⟨by linarith, by linarith [u.2.2]⟩
      set s' : unitInterval := ⟨_, hmem⟩ with hs'
      have hus : u = half s' := by
        apply Subtype.ext
        show (u : ℝ) = (1 + (2 * (u : ℝ) - 1)) / 2
        ring
      refine ⟨s', ?_, ?_⟩
      · rw [hu1, hus, conc_half hjn']
      · rw [hu2, hus, conc_image hjn']
  have k1 := key g g' hjn hjn' hmc hstr
  have k2 := key g' g hjn' hjn hmc' hstr'
  choose σ hσg hσS using k1
  have hmono : StrictMono σ := by
    intro s1 s2 h
    by_contra hle
    push Not at hle
    have h2 : g '' Iic s2 ⊆ range r ∪ g '' Iic s1 := by
      refine (subset_union_right : g '' Iic s2 ⊆ range r ∪ g '' Iic s2).trans ?_
      rw [← hσS s2, ← hσS s1]
      exact union_subset_union_right _ (image_mono (Iic_subset_Iic.2 hle))
    exact h.ne (hstr s1 s2 h.le h2)
  have hsurj : Function.Surjective σ := by
    intro t
    obtain ⟨s, -, hS⟩ := k2 t
    refine ⟨s, ?_⟩
    have hS' : range r ∪ g' '' Iic (σ s) = range r ∪ g' '' Iic t := (hσS s).trans hS
    rcases le_total (σ s) t with h | h
    · exact hstr' (σ s) t h (subset_union_right.trans hS'.ge)
    · exact (hstr' t (σ s) h (subset_union_right.trans hS'.le)).symm
  have hσc : Continuous σ := hmono.monotone.continuous_of_surjective hsurj
  have hσ0 : σ 0 = 0 := by
    obtain ⟨s, hs⟩ := hsurj 0
    have h1 := hmono.monotone (show (0 : unitInterval) ≤ s from unitInterval.nonneg s)
    rw [hs] at h1
    exact le_antisymm h1 (unitInterval.nonneg _)
  have hσ1 : σ 1 = 1 := by
    obtain ⟨s, hs⟩ := hsurj 1
    have h1 := hmono.monotone (show s ≤ (1 : unitInterval) from unitInterval.le_one s)
    rw [hs] at h1
    exact le_antisymm (unitInterval.le_one _) h1
  set D : unitInterval → ℂ := fun s => b' (σ s) - b s with hD
  have hDc : Continuous D := (hbc'.comp hσc).sub hbc
  have sI := strip_facts I hI
  set P : Set unitInterval := {x | 0 < (b x).re} with hP
  have hPd : Dense P := by
    rw [dense_iff_inter_open]
    intro V hV hVne
    by_contra hemp
    obtain ⟨p, q, hpq, hsubV⟩ := hV.exists_Ioo_subset hVne
    obtain ⟨s1, hs1a, hs1b⟩ := exists_between hpq
    obtain ⟨s2, hs2a, hs2b⟩ := exists_between hs1b
    have hbase : ∀ x ∈ Ioc s1 s2, g x ∈ range r := by
      intro x hx
      have hxV : x ∈ V := hsubV ⟨hs1a.trans hx.1, hx.2.trans_lt hs2b⟩
      have h0 : (b x).re = 0 :=
        le_antisymm (not_lt.1 fun h => hemp ⟨x, hxV, h⟩) (hre x).1
      rw [hgv, ← IGBlueprint.Lib.N15_3G1Cut.trace_eq_range]
      exact sI.edge _ h0
    have h2 : g '' Iic s2 ⊆ range r ∪ g '' Iic s1 := by
      rintro _ ⟨x, hx, rfl⟩
      rcases le_or_gt x s1 with h | h
      · exact Or.inr ⟨x, h, rfl⟩
      · exact Or.inl (hbase x ⟨h, hx⟩)
    exact hs2a.ne (hstr s1 s2 hs2a.le h2)
  set Z : Set unitInterval := {x | (D x).re = 0 ∧ (D x).im / (2 * π) ∈ range ((↑) : ℤ → ℝ)} with hZ
  have hZc : IsClosed Z :=
    (isClosed_eq (Complex.continuous_re.comp hDc) continuous_const).inter
      (Int.isClosedEmbedding_coe_real.isClosed_range.preimage
        ((Complex.continuous_im.comp hDc).div_const _))
  have hPZ : P ⊆ Z := by
    intro x hx
    have hbx : b x ∈ strip I.modulus := ⟨hx, (hre x).2⟩
    have he : I.logPoint (b' (σ x)) = I.logPoint (b x) := by
      rw [← hgv'', ← hgv]
      exact hσg x
    have hbx' : b' (σ x) ∈ strip I.modulus := by
      refine ⟨?_, (hre'' _).2⟩
      rcases (hre'' (σ x)).1.eq_or_lt with h0 | h0
      · exfalso
        have h1 := sI.edge _ h0.symm
        rw [he] at h1
        have h2 := (sI.mem _ hbx).2
        exact h2 fun h => connectedComponentIn_subset _ _ h h1
      · exact h0
    obtain ⟨n, hn⟩ := (sI.inj _ hbx _ hbx').1 (congrArg value he).symm
    have hDx : D x = n * (2 * π * Complex.I) := by
      show b' (σ x) - b x = _
      rw [hn, add_sub_cancel_left]
      rfl
    refine ⟨?_, n, ?_⟩
    · rw [hDx]; simp
    · rw [hDx]
      simp [Real.pi_ne_zero]
  have hall : ∀ x, x ∈ Z := fun x => (hZc.closure_subset_iff.2 hPZ) (hPd x)
  have hconst : ∀ x y : unitInterval, ¬ (D x).im / (2 * π) < (D y).im / (2 * π) := by
    intro x y hlt
    obtain ⟨-, nx, ex⟩ := hall x
    obtain ⟨-, ny, ey⟩ := hall y
    have hn : nx < ny := by
      rw [← ex, ← ey] at hlt
      exact_mod_cast hlt
    have h1 : (nx : ℝ) + 1 / 2 ∈ Icc ((D x).im / (2 * π)) ((D y).im / (2 * π)) := by
      rw [← ex, ← ey]
      have : (nx : ℝ) + 1 ≤ ny := by exact_mod_cast hn
      constructor <;> linarith
    obtain ⟨c, -, hc⟩ := isPreconnected_univ.intermediate_value (mem_univ x) (mem_univ y)
      (((Complex.continuous_im.comp hDc).div_const (2 * π)).continuousOn) h1
    obtain ⟨-, nc, ec⟩ := hall c
    have h2 : (nc : ℝ) = nx + 1 / 2 := ec.trans hc
    have h3 : (2 : ℤ) * nc = 2 * nx + 1 := by
      have : (2 : ℝ) * nc = 2 * nx + 1 := by rw [h2]; ring
      exact_mod_cast this
    omega
  have hD1 : D 1 = 0 := by
    show b' (σ 1) - b 1 = 0
    rw [hσ1, hb1, hb1', hend, sub_self]
  have hD0 : D 0 = 0 := by
    have h1 : (D 0).im / (2 * π) = (D 1).im / (2 * π) :=
      le_antisymm (not_lt.1 (hconst 1 0)) (not_lt.1 (hconst 0 1))
    have h2 : (D 0).im = 0 := by
      rw [hD1, Complex.zero_im, zero_div, div_eq_zero_iff] at h1
      exact h1.resolve_right (by positivity)
    exact Complex.ext (hall 0).1 h2
  have h3 : b' 0 = b 0 := by
    have := sub_eq_zero.1 hD0
    rwa [hσ0] at this
  rw [hb0, hb0'] at h3
  have h4 := congrArg Complex.im h3
  simp at h4
  exact h4.symm

theorem backDet : IGBlueprint.Piece.BackDet := by
  intro I I' J hI hI' ho hm h h'
  obtain ⟨A, hA, -, hJ, -, -, hpre, T, hT, hs, hg⟩ := h
  obtain ⟨A', hA', -, -, -, -, hpre', T', hT', hs', hg'⟩ := h'
  have hstub := stub_eq I I' J hI hI' ho hm hpre.1 hpre'.1
  exact ⟨hstub, driver_eq I I' J A A' T T' hI hI' hJ ho hm hstub hA hA' hT hT' hs hs' hg hg'⟩

end IGBlueprint.CutGeo

/-! ## `GrowthRelNull` from the analytic description of the grown cut -/

namespace IGBlueprint.Piece

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped ENNReal Real

attribute [local instance] IGBlueprint.Lib.CurveMeas.sph_borel IGBlueprint.Lib.CurveBorel.sphMetric
  IGBlueprint.Lib.CurveBorel.sph_secondCountable

def basicLine (I : AnnularCut) (A : Curve) : Prop :=
  A.Simple ∧ A.start = I.start false ∧ A.finish ∈ I.strip ∧ A.trace ⊆ I.strip ∪ I.base

/-- PIECE: on a marked cut, "`J` is the cut grown along `A` to level `s`" is an analytic relation. -/
def GrowthAnalytic : Prop :=
  ∃ (Y : Type) (_ : MeasurableSpace Y) (_ : StandardBorelSpace Y)
    (Q : Set ((((AnnularCut × ℝ) × Curve) × AnnularCut) × Y)), MeasurableSet Q ∧
    ∀ (I J : AnnularCut) (s : ℝ) (A : Curve), I.marked → basicLine I A →
      (I.growthCut A s J ↔ ∃ y, ((((I, s), A), J), y) ∈ Q)

theorem value_pt_piece (w : ℂ) : value (pt w) = w := rfl

theorem measurableSet_basicLine : ∃ M : Set (AnnularCut × Curve), MeasurableSet M ∧
    ∀ I A, 0 < I.modulus → ((I, A) ∈ M ↔ basicLine I A) := by
  set Z := AnnularCut × Curve
  have hrun : ∀ t : ℝ, Measurable fun q : Z => q.2.run t := fun t =>
    N27_4.measurable_curve_run_uncurry.comp (measurable_const.prodMk measurable_snd)
  have hmod : Measurable fun q : Z => q.1.modulus := IGBlueprint.Root80_5.cut_modulus.comp measurable_fst
  have hre : ∀ t : ℝ, Measurable fun q : Z => (value (q.2.run t)).re := fun t =>
    Complex.measurable_re.comp (IGBlueprint.Lib.N1_1.measurable_value.comp (hrun t))
  have hstart : Measurable fun q : Z => q.1.start false :=
    OnePoint.continuous_coe.measurable.comp
      ((Complex.measurable_ofReal.comp (IGBlueprint.Root80_5.cut_driver.comp measurable_fst)).mul_const _)
  have htr : MeasurableSet {q : Z | pole ∈ q.2.trace} :=
    measurable_snd (N15_3.measurableSet_mem_trace' pole)
  obtain ⟨DQ, hDQ, hDQd⟩ := TopologicalSpace.exists_countable_dense unitInterval
  refine ⟨{q | q.2.Simple} ∩ {q | q.2.run 0 = q.1.start false} ∩
    ({q | q.2.run 1 ≠ pole} ∩ {q | 0 < (value (q.2.run 1)).re} ∩ {q | (value (q.2.run 1)).re < q.1.modulus}) ∩
    ({q | pole ∈ q.2.trace}ᶜ ∩ ⋃ r : ℚ, ({q : Z | (r : ℝ) < q.1.modulus} ∩ ⋂ t ∈ DQ,
      {q : Z | 0 ≤ (value (q.2.run (t : ℝ))).re ∧ (value (q.2.run (t : ℝ))).re ≤ r})), ?_, fun I A hm => ?_⟩
  · refine (((measurable_snd N15_6P.measurableSet_simple).inter (measurableSet_eq_fun (hrun 0) hstart)).inter
      ((((hrun 1) (measurableSet_singleton pole)).compl.inter (measurableSet_lt measurable_const (hre 1))).inter
        (measurableSet_lt (hre 1) hmod))).inter (htr.compl.inter (MeasurableSet.iUnion fun r => ?_))
    exact (measurableSet_lt measurable_const hmod).inter (MeasurableSet.biInter hDQ fun t _ =>
      (measurableSet_le measurable_const (hre t)).inter (measurableSet_le (hre t) measurable_const))
  have hfin : A.finish ∈ I.strip ↔
      A.run 1 ≠ pole ∧ 0 < (value (A.run 1)).re ∧ (value (A.run 1)).re < I.modulus := by
    constructor
    · rintro ⟨w, hw, he⟩
      change A.run 1 ≠ pole ∧ 0 < (value A.finish).re ∧ (value A.finish).re < I.modulus
      change A.finish ≠ pole ∧ _
      rw [← he, value_pt_piece]
      exact ⟨OnePoint.coe_ne_infty _, hw.1, hw.2⟩
    · rintro ⟨hn, h0, h1⟩
      exact ⟨value A.finish, ⟨h0, h1⟩, IGBlueprint.Lib.N17_2Chart.pt_value hn⟩
  have htrace : A.trace ⊆ I.strip ∪ I.base ↔ pole ∉ A.trace ∧ ∃ r : ℚ, (r : ℝ) < I.modulus ∧
      ∀ t ∈ DQ, 0 ≤ (value (A.run (t : ℝ))).re ∧ (value (A.run (t : ℝ))).re ≤ r := by
    have hc : pole ∉ A.trace → Continuous fun t : unitInterval => (value (A.run (t : ℝ))).re := by
      intro hp
      have hn : ∀ t : unitInterval, A.run (t : ℝ) ≠ pole := fun t h' => hp ⟨t, t.2, h'⟩
      refine Complex.continuous_re.comp (continuous_iff_continuousAt.2 fun t => ?_)
      have h1 : ContinuousAt (fun t : unitInterval => A.run (t : ℝ)) t :=
        ((IGBlueprint.Lib.N17_2Window.continuous_run A).comp continuous_subtype_val).continuousAt
      have h2 : ContinuousAt value (A.run (t : ℝ)) := by
        rw [← IGBlueprint.Lib.N17_2Chart.pt_value (hn t)]
        exact OnePoint.continuousAt_coe.2 continuousAt_id
      exact ContinuousAt.comp (f := fun t : unitInterval => A.run (t : ℝ)) h2 h1
    constructor
    · intro h
      have hp : pole ∉ A.trace := fun hp => by
        rcases h hp with ⟨w, -, he⟩ | ⟨w, -, he⟩ <;> exact OnePoint.coe_ne_infty _ he
      have hb : ∀ t : unitInterval, 0 ≤ (value (A.run (t : ℝ))).re ∧ (value (A.run (t : ℝ))).re < I.modulus := by
        intro t
        have hmem : A.run (t : ℝ) ∈ A.trace := mem_image_of_mem _ t.2
        rcases h hmem with ⟨w, hw, he⟩ | ⟨w, hw, he⟩
        all_goals rw [← he, value_pt_piece]
        · exact ⟨hw.1.le, hw.2⟩
        · exact ⟨le_of_eq hw.symm, lt_of_eq_of_lt hw hm⟩
      obtain ⟨t₀, -, ht₀⟩ := isCompact_univ.exists_isMaxOn univ_nonempty (hc hp).continuousOn
      obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (hb t₀).2
      exact ⟨hp, r, hr2, fun t _ => ⟨(hb t).1, (ht₀ (mem_univ t)).trans hr1.le⟩⟩
    · rintro ⟨hp, r, hr, h⟩
      have hcl : IsClosed {t : unitInterval | 0 ≤ (value (A.run (t : ℝ))).re ∧
          (value (A.run (t : ℝ))).re ≤ (r : ℝ)} :=
        (isClosed_le continuous_const (hc hp)).inter (isClosed_le (hc hp) continuous_const)
      rintro _ ⟨t, ht, rfl⟩
      have h3 := (hcl.closure_subset_iff.2 fun d hd => h d hd) (hDQd ⟨t, ht⟩)
      have h4 := IGBlueprint.Lib.N17_2Chart.pt_value (p := A.run t) (fun h' => hp ⟨t, ht, h'⟩)
      rcases h3.1.eq_or_lt with h0 | h0
      · exact Or.inr ⟨_, h0.symm, h4⟩
      · exact Or.inl ⟨_, ⟨h0, h3.2.trans_lt hr⟩, h4⟩
  unfold basicLine
  rw [hfin, htrace]
  simp only [mem_inter_iff, mem_setOf_eq, mem_compl_iff, mem_iUnion, mem_iInter]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩, h6, h7⟩
    exact ⟨h1, h2, ⟨h3, h4, h5⟩, h6, h7⟩
  · rintro ⟨h1, h2, ⟨h3, h4, h5⟩, h6, h7⟩
    exact ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩, h6, h7⟩


theorem growthRelNull_of (hGA : GrowthAnalytic) : GrowthRelNull := by
  intro lam _ M hlam
  obtain ⟨Mb, hMm, hM⟩ := measurableSet_basicLine
  obtain ⟨Y, _, _, Q, hQm, hQ⟩ := hGA
  haveI := IGBlueprint.Root80_5.cut_standard
  set E : Set (((AnnularCut × AnnularCut) × Curve) × Y) :=
    {q | (q.1.1.1, q.1.2) ∈ Mb} ∩ {q | ((((q.1.1.1, q.1.1.2.modulus), q.1.2), q.1.1.2), q.2) ∈ Q} with hE
  have h1 : Measurable fun q : ((AnnularCut × AnnularCut) × Curve) × Y => q.1.1.1 :=
    measurable_fst.comp (measurable_fst.comp measurable_fst)
  have h2 : Measurable fun q : ((AnnularCut × AnnularCut) × Curve) × Y => q.1.1.2 :=
    measurable_snd.comp (measurable_fst.comp measurable_fst)
  have hA : Measurable fun q : ((AnnularCut × AnnularCut) × Curve) × Y => q.1.2 :=
    measurable_snd.comp measurable_fst
  have hEm : MeasurableSet E :=
    ((h1.prodMk hA) hMm).inter
      (((((h1.prodMk (IGBlueprint.Root80_5.cut_modulus.comp h2)).prodMk hA).prodMk h2).prodMk
        measurable_snd) hQm)
  have hproj : Measurable fun q : ((AnnularCut × AnnularCut) × Curve) × Y => q.1.1 :=
    measurable_fst.comp measurable_fst
  have hPn : NullMeasurableSet ((fun q : ((AnnularCut × AnnularCut) × Curve) × Y => q.1.1) '' E) lam := by
    letI := upgradeStandardBorel (AnnularCut × AnnularCut)
    exact InteractingSLE.analyticSet_nullMeasurableSet (hEm.analyticSet_image hproj) _
  refine hPn.congr (Filter.eventuallyEq_set.2 ?_)
  filter_upwards [hlam] with z hz
  have hm : 0 < z.1.modulus := hz.1.2.2.2.1
  constructor
  · rintro ⟨q, hq, rfl⟩
    have hb : basicLine q.1.1.1 q.1.2 := (hM _ _ hm).1 hq.1
    exact ⟨q.1.2, hb, (hQ _ _ _ _ hz.1 hb).2 ⟨q.2, hq.2⟩⟩
  · rintro ⟨A, hb, hg⟩
    have hb' : basicLine z.1 A := hb
    obtain ⟨y, hy⟩ := (hQ _ _ _ _ hz.1 hb').1 hg
    exact ⟨((z, A), y), ⟨(hM _ _ hm).2 hb', hy⟩, rfl⟩

end IGBlueprint.Piece

namespace IGBlueprint.Root80_5

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib IGBlueprint.Piece
open scoped NNReal ENNReal Real Classical

/-- `DriftRead` from node 79.1, the edge angle and the two named pieces. -/
theorem driftRead_of (p : PairParameters) (hp : p.good) (h79 : N79_1) (hE : EdgeAngleBorel)
    (hN : GrowthRelNull) (hB : BackDet) : DriftRead p := by
  intro M _ hmatch s μ hsel R hR ζ hζ n
  have htop : Tendsto s atTop atTop := hsel.2.1
  have hlev := fun k : ℕ => driftLevel p hp h79 hE hN hB M hmatch s μ hsel R hR n (n+1+k) (by omega)
  choose φ hφm hφ using hlev
  refine ⟨fun J => limUnder atTop fun k => φ k J,
    (StronglyMeasurable.limUnder fun k => (hφm k).stronglyMeasurable).measurable, ?_⟩
  have hlim : ∀ᵐ x ∂R, Tendsto (fun k => (x.1 k).slope p) atTop (𝓝 (annularLimit p x.1)) :=
    ae_of_ae_map measurable_fst.aemeasurable
      (p := fun I : ℕ → AnnularCut => Tendsto (fun k => (I k).slope p) atTop
        (𝓝 (limUnder atTop fun k => (I k).slope p))) hζ.1
  filter_upwards [hlim, ae_all_iff.2 hφ] with x hx hk
  have hidx : Tendsto (fun k : ℕ => n+1+k) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_add_left k (n+1)) tendsto_id
  have h0 : Tendsto (fun k => (x.1 (n+1+k)).slope p - φ k (x.1 n)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun k => (Real.norm_eq_abs _).trans_le (hk k)) ?_
    exact tendsto_const_nhds.div_atTop (htop.comp hidx)
  have := (hx.comp hidx).sub h0
  rw [sub_zero] at this
  refine (Tendsto.limUnder_eq (this.congr fun k => ?_)).symm
  simp

/-- `DriftRead` from node 79.1, the edge angle and the analytic description of the grown cut. -/
theorem driftRead (p : PairParameters) (hp : p.good) (h79 : N79_1) (hE : EdgeAngleBorel)
    (hGA : GrowthAnalytic) : DriftRead p :=
  driftRead_of p hp h79 hE (IGBlueprint.Piece.growthRelNull_of hGA) IGBlueprint.CutGeo.backDet

end IGBlueprint.Root80_5

#print axioms IGBlueprint.CutGeo.backDet
#print axioms IGBlueprint.Root80_5.driftRead
