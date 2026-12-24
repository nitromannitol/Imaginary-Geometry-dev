import IGBlueprint.S76LimitData
import IGBlueprint.S29ConesData
import IGBlueprint.S29BanksData
import IGBlueprint.S30AccessData
import IGBlueprint.S60ShoreData
import IGBlueprint.RadialMarkov
import IGBlueprint.Lib.N23_1CoverTip
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.CurveRepMeasurable
import IGBlueprint.Lib.N5_3MarkedPasted
import IGBlueprint.Lib.N4_1Transfer
import InteractingSLE.Foundations.Measure.AnalyticUniversal
import IGBlueprint.Lib.N15_3G1Cut
import IGBlueprint.Lib.N4_5B
import IGBlueprint.Geometry
import IGBlueprint.Lib.N79_1RingUnique
import IGBlueprint.Lib.N79_1EdgeLog
import IGBlueprint.Lib.N27_1PrefixState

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

section File_N79_1CrossSets

/-! Universal measurability of the conditions on a pair of crossing lines (node 79.1), first part: projections, curves,
and the sides of a closed set coded by a parameter. -/

set_option autoImplicit false

namespace IGBlueprint.Lib.N79_1Cross

open MeasureTheory Set Filter IGBlueprint
open scoped Topology Pointwise

theorem sph_borel : BorelSpace Sph := ⟨rfl⟩

attribute [local instance] sph_borel

/-- The projection of a Borel set is measurable for every finite measure. -/
theorem nm_exists {Y Z : Type*} [MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace Z]
    [StandardBorelSpace Z] (μ : Measure Y) [IsFiniteMeasure μ] {B : Set (Y × Z)} (hB : MeasurableSet B) :
    NullMeasurableSet {y | ∃ z, (y, z) ∈ B} μ := by
  obtain ⟨t, hb, hp⟩ := StandardBorelSpace.polish (α := Y)
  letI := t
  have e : {y | ∃ z, (y, z) ∈ B} = Prod.fst '' B := by
    ext y; simp
  rw [e]
  exact InteractingSLE.analyticSet_nullMeasurableSet (hB.analyticSet_image measurable_fst) μ

/-- A condition for all `z` whose failure is Borel. -/
theorem nm_forall {Y Z : Type*} [MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace Z]
    [StandardBorelSpace Z] (μ : Measure Y) [IsFiniteMeasure μ] {P : Y → Z → Prop}
    (hP : MeasurableSet {p : Y × Z | ¬ P p.1 p.2}) : NullMeasurableSet {y | ∀ z, P y z} μ := by
  have e : {y | ∀ z, P y z} = {y | ∃ z, (y, z) ∈ {p : Y × Z | ¬ P p.1 p.2}}ᶜ := by
    ext y; simp
  rw [e]
  exact (nm_exists μ hP).compl

/-! ### Curves -/

theorem run_projIcc (c : Curve) (t : ℝ) (ht : t ∈ unitInterval) : c.run t = c.rep (projIcc 0 1 zero_le_one t) := by
  unfold Curve.run
  rw [dif_pos ht, projIcc_of_mem zero_le_one ht]

theorem measurable_rep_eval : Measurable fun p : Curve × ℝ => p.1.rep (projIcc 0 1 zero_le_one p.2) := by
  have hp : Continuous fun p : RawCurve × ℝ => projIcc (0:ℝ) 1 zero_le_one p.2 :=
    (continuous_projIcc (h := (zero_le_one : (0:ℝ) ≤ 1))).comp continuous_snd
  have h : Continuous fun p : RawCurve × ℝ => p.1 (projIcc 0 1 zero_le_one p.2) :=
    continuous_eval.comp (continuous_fst.prodMk hp)
  exact h.measurable.comp ((CurveRepMeasurable.measurable_rep.comp measurable_fst).prodMk measurable_snd)

theorem measurable_run : Measurable fun p : Curve × ℝ => p.1.run p.2 := by
  have h0 : Measurable fun p : Curve × ℝ => p.1.rep 0 := by
    have := measurable_rep_eval.comp (measurable_fst.prodMk (measurable_const (a := (0:ℝ)))
      : Measurable fun p : Curve × ℝ => (p.1, (0:ℝ)))
    have e : projIcc (0:ℝ) 1 zero_le_one 0 = (0 : unitInterval) := projIcc_left _
    simpa only [Function.comp_def, e] using this
  have h1 : Measurable fun p : Curve × ℝ => p.1.rep 1 := by
    have := measurable_rep_eval.comp (measurable_fst.prodMk (measurable_const (a := (1:ℝ)))
      : Measurable fun p : Curve × ℝ => (p.1, (1:ℝ)))
    have e : projIcc (0:ℝ) 1 zero_le_one 1 = (1 : unitInterval) := projIcc_right _
    simpa only [Function.comp_def, e] using this
  have e : (fun p : Curve × ℝ => p.1.run p.2) = fun p => if p.2 ∈ unitInterval then
      p.1.rep (projIcc 0 1 zero_le_one p.2) else if p.2 < 0 then p.1.rep 0 else p.1.rep 1 := by
    funext p
    by_cases h : p.2 ∈ unitInterval
    · rw [if_pos h, run_projIcc _ _ h]
    · rw [if_neg h]
      unfold Curve.run
      rw [dif_neg h]
  rw [e]
  refine Measurable.ite (measurable_snd measurableSet_Icc) measurable_rep_eval ?_
  exact Measurable.ite (measurable_snd measurableSet_Iio) h0 h1

theorem measurable_value : Measurable value := by
  classical
  refine measurable_of_isOpen fun U hU => ?_
  have e : value ⁻¹' U = OnePoint.some '' U ∪ ({OnePoint.infty} ∩ {_p | (0:ℂ) ∈ U}) := by
    ext p
    induction p using OnePoint.rec with
    | infty => simp [value]
    | coe z => simp [value]
  rw [e]
  refine ((OnePoint.isOpen_image_coe.2 hU).measurableSet).union (MeasurableSet.inter ?_ (MeasurableSet.const _))
  exact isClosed_singleton.measurableSet

theorem continuous_pt : Continuous pt := OnePoint.continuous_coe

theorem value_pt (z : ℂ) : value (pt z) = z := rfl

theorem pt_value {w : Sph} (h : w ≠ OnePoint.infty) : pt (value w) = w := by
  induction w using OnePoint.rec with
  | infty => exact absurd rfl h
  | coe z => rfl

theorem pt_ne (z : ℂ) : pt z ≠ OnePoint.infty := OnePoint.coe_ne_infty z

theorem pt_injective : Function.Injective pt := OnePoint.coe_injective

/-! ### Sides of a closed set coded by a parameter -/

/-- The sets `G y` are closed, membership is Borel and so is missing a fixed compact set. -/
structure Code {Y : Type*} [MeasurableSpace Y] (G : Y → Set ℂ) : Prop where
  closed : ∀ y, IsClosed (G y)
  mem : MeasurableSet {p : Y × ℂ | p.2 ∈ G p.1}
  miss : ∀ K : Set ℂ, IsCompact K → MeasurableSet {y | Disjoint K (G y)}

/-- The countably many closed discs. -/
abbrev Disc := (ℚ × ℚ) × ℚ

def centre (i : Disc) : ℂ := (i.1.1 : ℝ) + (i.1.2 : ℝ) * Complex.I

def disc (i : Disc) : Set ℂ := Metric.closedBall (centre i) (i.2 : ℝ)

def inner (i : Disc) : Set ℂ := Metric.ball (centre i) (i.2 : ℝ)

/-- A chain of discs from `z` to `w`. -/
def Chain (l : List Disc) (z w : ℂ) : Prop :=
  ∃ h : l ≠ [], l.IsChain (fun i j => (inner i ∩ inner j).Nonempty) ∧ z ∈ inner (l.head h) ∧ w ∈ inner (l.getLast h)

theorem exists_disc {U : Set ℂ} (hU : IsOpen U) {z : ℂ} (hz : z ∈ U) :
    ∃ i : Disc, z ∈ inner i ∧ disc i ⊆ U := by
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 hU z hz
  obtain ⟨r, hr0, hr1⟩ := exists_rat_btwn (show ε/4 < ε/2 by linarith)
  obtain ⟨a, ha0, ha1⟩ := exists_rat_btwn (show z.re - ε/8 < z.re + ε/8 by linarith)
  obtain ⟨b, hb0, hb1⟩ := exists_rat_btwn (show z.im - ε/8 < z.im + ε/8 by linarith)
  have hd : dist z (centre ((a, b), r)) < ε/4 := by
    rw [dist_eq_norm]
    refine lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _) ?_
    have h1 : |(z - centre ((a, b), r)).re| < ε/8 := by
      simp [centre, abs_lt]; constructor <;> linarith
    have h2 : |(z - centre ((a, b), r)).im| < ε/8 := by
      simp [centre, abs_lt]; constructor <;> linarith
    linarith
  refine ⟨((a, b), r), ?_, fun w hw => hsub ?_⟩
  · exact Metric.mem_ball.2 (lt_trans hd hr0)
  · have hw' : dist w (centre ((a, b), r)) ≤ r := Metric.mem_closedBall.1 hw
    rw [Metric.mem_ball]
    have := dist_triangle_right w z (centre ((a, b), r))
    linarith

/-- In the complement of a closed set, one component is reached by chains of discs that miss the set. -/
theorem mem_component_iff {F : Set ℂ} (hF : IsClosed F) (z w : ℂ) :
    w ∈ connectedComponentIn Fᶜ z ↔ ∃ l : List Disc, (∀ i ∈ l, Disjoint (disc i) F) ∧ Chain l z w := by
  constructor
  · intro hw
    have hz : z ∈ Fᶜ := connectedComponentIn_nonempty_iff.1 ⟨w, hw⟩
    set R : Set ℂ := {w | ∃ l : List Disc, (∀ i ∈ l, Disjoint (disc i) F) ∧ Chain l z w} with hR
    have hRopen : IsOpen R := by
      rw [isOpen_iff_forall_mem_open]
      rintro x ⟨l, hl, h, hc, hzl, hxl⟩
      exact ⟨inner (l.getLast h), fun v hv => ⟨l, hl, h, hc, hzl, hv⟩, Metric.isOpen_ball, hxl⟩
    have hsub : ∀ i : Disc, disc i ⊆ Fᶜ → Disjoint (disc i) F := fun i hi =>
      disjoint_left.2 fun x hx => hi hx
    have hzR : z ∈ R := by
      obtain ⟨i, hi, hiU⟩ := exists_disc hF.isOpen_compl hz
      refine ⟨[i], by simpa using hsub i hiU, by simp, List.isChain_singleton _, hi, hi⟩
    have hcl : ∀ x ∈ Fᶜ, x ∈ closure R → x ∈ R := by
      intro x hx hxc
      obtain ⟨i, hi, hiU⟩ := exists_disc hF.isOpen_compl hx
      obtain ⟨v, hvi, l, hl, h, hc, hzl, hvl⟩ := mem_closure_iff.1 hxc (inner i) Metric.isOpen_ball hi
      refine ⟨l ++ [i], ?_, by simp, ?_, ?_, by simpa using hi⟩
      · intro j hj
        rcases List.mem_append.1 hj with h' | h'
        · exact hl j h'
        · rw [List.mem_singleton.1 h']; exact hsub i hiU
      · refine List.isChain_append.2 ⟨hc, List.isChain_singleton _, fun a ha b hb => ?_⟩
        rw [List.getLast?_eq_some_getLast h, Option.mem_some_iff] at ha
        simp only [List.head?_cons, Option.mem_some_iff] at hb
        subst ha hb
        exact ⟨v, hvl, hvi⟩
      · rw [List.head_append_of_ne_nil h]; exact hzl
    have hpre : IsPreconnected (connectedComponentIn Fᶜ z) := isPreconnected_connectedComponentIn
    have : connectedComponentIn Fᶜ z ⊆ R := by
      refine hpre.subset_of_closure_inter_subset hRopen ⟨z, mem_connectedComponentIn hz, hzR⟩ ?_
      rintro x ⟨hxc, hx⟩
      exact hcl x (connectedComponentIn_subset _ _ hx) hxc
    exact this hw
  · rintro ⟨l, hl, h, hc, hz, hw⟩
    have hin : ∀ i : Disc, inner i ⊆ disc i := fun i => Metric.ball_subset_closedBall
    have key : ∀ (l : List Disc) (h : l ≠ []), (∀ i ∈ l, Disjoint (disc i) F) →
        l.IsChain (fun i j => (inner i ∩ inner j).Nonempty) →
        IsPreconnected (⋃ i ∈ l, inner i) := by
      intro l
      induction l with
      | nil => intro h; exact absurd rfl h
      | cons a t ih =>
        intro _ hl hc
        by_cases ht : t = []
        · subst ht
          simpa [inner] using (convex_ball (centre a) (a.2 : ℝ)).isPreconnected
        have hu : (⋃ i ∈ a :: t, inner i) = inner a ∪ ⋃ i ∈ t, inner i := by simp
        rw [hu]
        obtain ⟨b, t', rfl⟩ := List.exists_cons_of_ne_nil ht
        rw [List.isChain_cons_cons] at hc
        obtain ⟨v, hva, hvb⟩ := hc.1
        refine IsPreconnected.union v hva ?_ (convex_ball _ _).isPreconnected
          (ih ht (fun i hi => hl i (List.mem_cons_of_mem _ hi)) hc.2)
        exact mem_biUnion (List.mem_cons_self) hvb
    have hsub : (⋃ i ∈ l, inner i) ⊆ Fᶜ := by
      refine iUnion₂_subset fun i hi x hx => ?_
      exact disjoint_left.1 (hl i hi) (hin i hx)
    exact (key l h hl hc).subset_connectedComponentIn (mem_biUnion (List.head_mem h) hz) hsub
      (mem_biUnion (List.getLast_mem h) hw)

section Sides

variable {Y : Type*} [MeasurableSpace Y] {G : Y → Set ℂ}

theorem measurableSet_component (hG : Code G) (w : ℂ) :
    MeasurableSet {p : Y × ℂ | p.2 ∈ connectedComponentIn (G p.1)ᶜ w} := by
  have e : {p : Y × ℂ | p.2 ∈ connectedComponentIn (G p.1)ᶜ w} =
      ⋃ l : List Disc, (⋂ i ∈ {i | i ∈ l}, Prod.fst ⁻¹' {y | Disjoint (disc i) (G y)}) ∩
        Prod.snd ⁻¹' {z | Chain l w z} := by
    ext p
    simp only [mem_setOf_eq, mem_component_iff (hG.closed p.1), mem_iUnion, mem_inter_iff, mem_iInter, mem_preimage]
  rw [e]
  refine MeasurableSet.iUnion fun l => MeasurableSet.inter ?_ (measurable_snd ?_)
  · exact MeasurableSet.biInter (List.finite_toSet l).countable fun i _ =>
      measurable_fst (hG.miss _ (isCompact_closedBall _ _))
  · by_cases h : l ≠ [] ∧ l.IsChain (fun i j => (inner i ∩ inner j).Nonempty) ∧
        ∃ h : l ≠ [], w ∈ inner (l.head h)
    · have e : {z | Chain l w z} = inner (l.getLast h.1) := by
        ext z
        exact ⟨fun ⟨_, _, _, hz⟩ => hz, fun hz => ⟨h.1, h.2.1, h.2.2.2, hz⟩⟩
      rw [e]
      exact Metric.isOpen_ball.measurableSet
    · have e : {z | Chain l w z} = ∅ := by
        ext z
        exact ⟨fun ⟨h0, h1, h2, _⟩ => (h ⟨h0, h1, h0, h2⟩).elim, fun hz => hz.elim⟩
      rw [e]
      exact MeasurableSet.empty

/-- The points joined to `y I` in the complement, for all large `σ y`. `σ = -1` is below, `σ = 1` above. -/
def side (σ : ℝ) (F : Set ℂ) : Set ℂ :=
  {z | ∃ N : ℕ, Disjoint ((fun y : ℝ => ((σ * y : ℝ) : ℂ) * Complex.I) '' Ici (N : ℝ)) F ∧
    z ∈ connectedComponentIn Fᶜ (((σ * N : ℝ) : ℂ) * Complex.I)}

theorem mem_side_iff {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (F : Set ℂ) (z : ℂ) :
    z ∈ side σ F ↔ ∀ᶠ y : ℝ in atTop, z ∈ connectedComponentIn Fᶜ (((σ * y : ℝ) : ℂ) * Complex.I) := by
  have hax : ∀ N : ℝ, IsPreconnected ((fun y : ℝ => ((σ * y : ℝ) : ℂ) * Complex.I) '' Ici N) := fun N =>
    isPreconnected_Ici.image _ (by fun_prop)
  have hsame : ∀ N : ℝ, Disjoint ((fun y : ℝ => ((σ * y : ℝ) : ℂ) * Complex.I) '' Ici N) F → ∀ y ≥ N,
      connectedComponentIn Fᶜ (((σ * y : ℝ) : ℂ) * Complex.I) =
        connectedComponentIn Fᶜ (((σ * N : ℝ) : ℂ) * Complex.I) := by
    intro N hN y hy
    refine (connectedComponentIn_eq ?_).symm
    refine (hax N).subset_connectedComponentIn (mem_image_of_mem _ self_mem_Ici) ?_ (mem_image_of_mem _ hy)
    exact fun x hx => disjoint_left.1 hN hx
  constructor
  · rintro ⟨N, hN, hz⟩
    filter_upwards [eventually_ge_atTop (N : ℝ)] with y hy
    rwa [hsame N hN y hy]
  · intro h
    obtain ⟨M, hM⟩ := eventually_atTop.1 h
    obtain ⟨N, hN⟩ := exists_nat_ge M
    have hd : Disjoint ((fun y : ℝ => ((σ * y : ℝ) : ℂ) * Complex.I) '' Ici (N : ℝ)) F := by
      refine disjoint_left.2 ?_
      rintro x ⟨y, hy, rfl⟩ hx
      have := connectedComponentIn_nonempty_iff.1 ⟨z, hM y (le_trans hN hy)⟩
      exact this hx
    exact ⟨N, hd, hM N hN⟩

theorem isOpen_side (σ : ℝ) {F : Set ℂ} (hF : IsClosed F) : IsOpen (side σ F) := by
  have e : side σ F = ⋃ N ∈ {N : ℕ | Disjoint ((fun y : ℝ => ((σ * y : ℝ) : ℂ) * Complex.I) '' Ici (N : ℝ)) F},
      connectedComponentIn Fᶜ (((σ * N : ℝ) : ℂ) * Complex.I) := by
    ext z
    simp only [side, mem_setOf_eq, mem_iUnion, exists_prop]
  rw [e]
  exact isOpen_biUnion fun N _ => hF.isOpen_compl.connectedComponentIn

theorem measurableSet_side (hG : Code G) (σ : ℝ) : MeasurableSet {p : Y × ℂ | p.2 ∈ side σ (G p.1)} := by
  have e : {p : Y × ℂ | p.2 ∈ side σ (G p.1)} = ⋃ N : ℕ,
      (Prod.fst ⁻¹' ⋂ k : ℕ, {y | Disjoint
        ((fun t : ℝ => ((σ * t : ℝ) : ℂ) * Complex.I) '' Icc (N : ℝ) (N + k)) (G y)}) ∩
      {p : Y × ℂ | p.2 ∈ connectedComponentIn (G p.1)ᶜ (((σ * N : ℝ) : ℂ) * Complex.I)} := by
    ext p
    simp only [side, mem_setOf_eq, mem_iUnion, mem_inter_iff, mem_preimage, mem_iInter]
    refine exists_congr fun N => and_congr_left fun _ => ?_
    constructor
    · exact fun h k => h.mono_left (image_mono Icc_subset_Ici_self)
    · intro h
      refine disjoint_left.2 ?_
      rintro x ⟨t, ht, rfl⟩ hx
      obtain ⟨k, hk⟩ := exists_nat_ge (t - N)
      exact disjoint_left.1 (h k) (mem_image_of_mem _ ⟨ht, by linarith⟩) hx
  rw [e]
  refine MeasurableSet.iUnion fun N => MeasurableSet.inter (measurable_fst ?_) (measurableSet_component hG _)
  exact MeasurableSet.iInter fun k => hG.miss _ (isCompact_Icc.image (by fun_prop))

/-- The rational points. -/
def ratPt (q : ℚ × ℚ) : ℂ := (q.1 : ℝ) + (q.2 : ℝ) * Complex.I

theorem measurableSet_closure_side (hG : Code G) (σ : ℝ) :
    MeasurableSet {p : Y × ℂ | p.2 ∈ closure (side σ (G p.1))} := by
  have key : ∀ y z, z ∈ closure (side σ (G y)) ↔
      ∀ k : ℕ, ∃ q : ℚ × ℚ, ratPt q ∈ side σ (G y) ∧ dist z (ratPt q) < 1 / (k + 1) := by
    intro y z
    constructor
    · intro h k
      have hk : (0:ℝ) < 1 / (k + 1) := by positivity
      obtain ⟨w, hw, hzw⟩ := Metric.mem_closure_iff.1 h (1 / (k + 1)) hk
      have hopen : IsOpen (side σ (G y) ∩ Metric.ball z (1 / (k + 1))) :=
        (isOpen_side σ (hG.closed y)).inter Metric.isOpen_ball
      obtain ⟨i, hi, hiU⟩ := exists_disc hopen ⟨hw, by rwa [Metric.mem_ball, dist_comm]⟩
      have hr : (0:ℝ) < (i.2 : ℝ) := lt_of_le_of_lt dist_nonneg (Metric.mem_ball.1 hi)
      have hc : ratPt i.1 ∈ disc i := Metric.mem_closedBall_self hr.le
      refine ⟨i.1, (hiU hc).1, ?_⟩
      rw [dist_comm]
      exact Metric.mem_ball.1 (hiU hc).2
    · intro h
      refine Metric.mem_closure_iff.2 fun ε hε => ?_
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      obtain ⟨q, hq, hd⟩ := h k
      exact ⟨_, hq, lt_trans hd hk⟩
  have e : {p : Y × ℂ | p.2 ∈ closure (side σ (G p.1))} = ⋂ k : ℕ, ⋃ q : ℚ × ℚ,
      (Prod.fst ⁻¹' {y | ratPt q ∈ side σ (G y)}) ∩ (Prod.snd ⁻¹' Metric.ball (ratPt q) (1 / (k + 1))) := by
    ext p
    simp only [mem_setOf_eq, key, mem_iInter, mem_iUnion, mem_inter_iff, mem_preimage, Metric.mem_ball]
  rw [e]
  refine MeasurableSet.iInter fun k => MeasurableSet.iUnion fun q => MeasurableSet.inter (measurable_fst ?_)
    (measurable_snd Metric.isOpen_ball.measurableSet)
  exact measurable_id.prodMk measurable_const (measurableSet_side hG σ)

/-- Order of two lines, read on their ranges. -/
def LowerSets (F H : Set ℂ) : Prop :=
  side (-1) F ⊆ side (-1) H ∧ side 1 H ⊆ side 1 F ∧ F ⊆ closure (side (-1) H) ∧ H ⊆ closure (side 1 F)

theorem lower_iff (a b : Passage) : a.lower b ↔ LowerSets (range a.pos) (range b.pos) := by
  have hb : ∀ c : Passage, c.below = side (-1) (range c.pos) := by
    intro c
    ext z
    rw [mem_side_iff (Or.inr rfl)]
    show (∀ᶠ y : ℝ in atBot, z ∈ connectedComponentIn (range c.pos)ᶜ (y * Complex.I)) ↔ _
    rw [show (atBot : Filter ℝ) = map Neg.neg atTop from map_neg_atTop.symm, eventually_map]
    simp only [neg_one_mul]
  have ha : ∀ c : Passage, c.above = side 1 (range c.pos) := by
    intro c
    ext z
    rw [mem_side_iff (Or.inl rfl)]
    simp only [one_mul]
    rfl
  unfold Passage.lower LowerSets
  rw [hb a, hb b, ha a, ha b]

theorem nm_lower [StandardBorelSpace Y] (μ : Measure Y) [IsFiniteMeasure μ] {H : Y → Set ℂ} (hG : Code G)
    (hH : Code H) : NullMeasurableSet {y | LowerSets (G y) (H y)} μ := by
  have sub : ∀ (A B : Y → Set ℂ), MeasurableSet {p : Y × ℂ | p.2 ∈ A p.1} →
      MeasurableSet {p : Y × ℂ | p.2 ∈ B p.1} → NullMeasurableSet {y | A y ⊆ B y} μ := by
    intro A B hA hB
    exact nm_forall μ (P := fun y z => z ∈ A y → z ∈ B y)
      ((hA.diff hB).congr (by ext p; simp [mem_diff, Classical.not_imp]))
  have e : {y | LowerSets (G y) (H y)} = {y | side (-1) (G y) ⊆ side (-1) (H y)} ∩
      ({y | side 1 (H y) ⊆ side 1 (G y)} ∩ ({y | G y ⊆ closure (side (-1) (H y))} ∩
        {y | H y ⊆ closure (side 1 (G y))})) := rfl
  rw [e]
  refine (sub _ _ (measurableSet_side hG _) (measurableSet_side hH _)).inter
    ((sub _ _ (measurableSet_side hH _) (measurableSet_side hG _)).inter
    ((sub _ _ hG.mem (measurableSet_closure_side hH _)).inter
    (sub _ _ hH.mem (measurableSet_closure_side hG _))))

end Sides

end IGBlueprint.Lib.N79_1Cross

end File_N79_1CrossSets

section File_N79_1CrossMeas

/-! Universal measurability of the conditions on a pair of crossing lines (node 79.1): the lines, the common arcs and
the assembly. The data of the cut enter as Borel functions of a parameter; `I.crossing` is `Cross` with `rfl` lines. -/

set_option autoImplicit false

namespace IGBlueprint.Lib.N79_1Cross

open MeasureTheory Set Filter IGBlueprint
open scoped Topology Pointwise unitInterval

attribute [local instance] sph_borel

noncomputable section

/-- Equality of points of the sphere is a measurable relation. -/
theorem sph_measurableEq : MeasurableEq Sph := by
  refine ⟨?_⟩
  have e : diagonal Sph = (Prod.fst ⁻¹' {OnePoint.infty} ∩ Prod.snd ⁻¹' {OnePoint.infty}) ∪
      (((Prod.fst ⁻¹' {OnePoint.infty})ᶜ ∩ (Prod.snd ⁻¹' {OnePoint.infty})ᶜ) ∩
        {p : Sph × Sph | value p.1 = value p.2}) := by
    ext ⟨a, b⟩
    simp only [mem_diagonal_iff, mem_union, mem_inter_iff, mem_preimage, mem_singleton_iff,
      mem_compl_iff]
    constructor
    · rintro rfl
      by_cases h : a = OnePoint.infty
      · exact Or.inl ⟨h, h⟩
      · exact Or.inr ⟨⟨h, h⟩, rfl⟩
    · rintro (⟨h1, h2⟩ | ⟨⟨h1, h2⟩, h⟩)
      · rw [h1, h2]
      · rw [← pt_value h1, ← pt_value h2]
        exact congrArg pt h
  rw [e]
  have h1 : MeasurableSet (Prod.fst ⁻¹' {OnePoint.infty} : Set (Sph × Sph)) :=
    measurable_fst (measurableSet_singleton _)
  have h2 : MeasurableSet (Prod.snd ⁻¹' {OnePoint.infty} : Set (Sph × Sph)) :=
    measurable_snd (measurableSet_singleton _)
  exact (h1.inter h2).union ((h1.compl.inter h2.compl).inter
    (measurableSet_eq_fun (measurable_value.comp measurable_fst)
      (measurable_value.comp measurable_snd)))

attribute [local instance] sph_measurableEq

/-! ### The extended line -/

def ext (B : Curve) (t : ℝ) : ℂ :=
  if t < 0 then value B.start + t else if t ≤ 1 then value (B.run t) else value B.finish + ((t - 1 : ℝ) : ℂ)

def line (m : ℝ) (B : Curve) : Passage := ⟨univ, ext B, 0, m⟩

def lineSet (B : Curve) (c : ℂ) : Set ℂ := range fun t => ext B t + c

/-- The discontinuous pieces all give this curve. -/
noncomputable def junk : Curve := Curve.ofRaw (Classical.epsilon fun _ : RawCurve => False)

theorem run_eq (B : Curve) : B.run = fun t => B.rep (projIcc 0 1 zero_le_one t) := by
  funext t
  by_cases h : t ∈ unitInterval
  · exact run_projIcc B t h
  · unfold Curve.run
    rw [dif_neg h]
    by_cases h0 : t < 0
    · rw [if_pos h0, projIcc_of_le_left _ h0.le]; rfl
    · have h1 : 1 ≤ t := by
        by_contra hc
        exact h ⟨not_lt.1 h0, (not_le.1 hc).le⟩
      rw [if_neg h0, projIcc_of_right_le _ h1]; rfl

theorem continuous_run (B : Curve) : Continuous B.run := by
  rw [run_eq]
  exact B.rep.continuous.comp continuous_projIcc

theorem trace_eq (B : Curve) : B.trace = B.run '' Icc 0 1 := rfl

theorem isCompact_trace (B : Curve) : IsCompact B.trace := by
  rw [trace_eq]
  exact isCompact_Icc.image (continuous_run B)

theorem range_ext (B : Curve) : range (ext B) =
    (fun t : ℝ => value B.start + (t : ℂ)) '' Iic 0 ∪ (value '' B.trace ∪
      (fun t : ℝ => value B.finish + (t : ℂ)) '' Ici 0) := by
  have h0 : ext B 0 = value B.start := by
    simp [ext, Curve.start]
  have h1 : ext B 1 = value B.finish := by
    simp [ext, Curve.finish]
  have hmid : ∀ t ∈ Icc (0:ℝ) 1, ext B t = value (B.run t) := fun t ht => by
    simp only [ext, if_neg (not_lt.2 ht.1), if_pos ht.2]
  apply Subset.antisymm
  · rintro _ ⟨t, rfl⟩
    by_cases ht0 : t < 0
    · exact Or.inl ⟨t, ht0.le, by simp [ext, ht0]⟩
    by_cases ht1 : t ≤ 1
    · refine Or.inr (Or.inl ⟨B.run t, ⟨t, ⟨not_lt.1 ht0, ht1⟩, rfl⟩, ?_⟩)
      exact (hmid t ⟨not_lt.1 ht0, ht1⟩).symm
    · refine Or.inr (Or.inr ⟨t - 1, ?_, by simp [ext, ht0, ht1]⟩)
      exact mem_Ici.2 (by linarith [not_le.1 ht1])
  · rintro z (⟨t, ht, rfl⟩ | ⟨w, ⟨t, ht, rfl⟩, rfl⟩ | ⟨t, ht, rfl⟩)
    · rcases (mem_Iic.1 ht).lt_or_eq with h | rfl
      · exact ⟨t, by simp [ext, h]⟩
      · exact ⟨0, by simp [h0]⟩
    · exact ⟨t, hmid t ht⟩
    · rcases (mem_Ici.1 ht).lt_or_eq with h | rfl
      · refine ⟨t + 1, ?_⟩
        have a : ¬ t + 1 < 0 := by linarith
        have b : ¬ t + 1 ≤ 1 := by linarith
        simp [ext, a, b]
      · exact ⟨1, by simp [h1]⟩

theorem value_image {K : Set Sph} :
    value '' K = pt ⁻¹' K ∪ ({_z | OnePoint.infty ∈ K} ∩ {0}) := by
  apply Subset.antisymm
  · rintro _ ⟨w, hw, rfl⟩
    induction w using OnePoint.rec with
    | infty => exact Or.inr ⟨hw, rfl⟩
    | coe z => exact Or.inl hw
  · rintro z (h | ⟨h, rfl⟩)
    · exact ⟨pt z, h, rfl⟩
    · exact ⟨OnePoint.infty, h, rfl⟩

theorem isClosed_lineSet (B : Curve) (c : ℂ) : IsClosed (lineSet B c) := by
  have e : lineSet B c = (fun w => w + c) '' range (ext B) := by
    rw [← range_comp]; rfl
  rw [e]
  refine (Homeomorph.addRight c).isClosed_image.2 ?_
  rw [range_ext]
  have hray : ∀ (v : ℂ) (S : Set ℝ), IsClosed S → IsClosed ((fun t : ℝ => v + (t : ℂ)) '' S) := fun v S hS =>
    ((Homeomorph.addLeft v).isClosedEmbedding.comp Complex.isometry_ofReal.isClosedEmbedding).isClosedMap S hS
  refine (hray _ _ isClosed_Iic).union (IsClosed.union ?_ (hray _ _ isClosed_Ici))
  rw [value_image]
  refine ((isCompact_trace B).isClosed.preimage continuous_pt).union ?_
  by_cases h : (OnePoint.infty : Sph) ∈ B.trace
  · simp [h]
  · simp [h]

/-! ### The data of a crossing line -/

structure Good (m : ℝ) (B : Curve) : Prop where
  simple : B.Simple
  start_ne : B.start ≠ OnePoint.infty
  finish_ne : B.finish ≠ OnePoint.infty
  start_re : (value B.start).re = 0
  finish_re : (value B.finish).re = m
  width : 0 ≤ m
  re_mem : ∀ t ∈ Icc (0:ℝ) 1, B.run t ≠ OnePoint.infty → (value (B.run t)).re ∈ Icc 0 m

/-- The line as a path in the sphere: `∞` where the curve passes `∞`. -/
noncomputable def sph (B : Curve) (c : ℂ) (t : ℝ) : Sph :=
  if t ≤ 0 then pt (value B.start + t + c)
  else if t ≤ 1 then Homeomorph.onePointCongr (Homeomorph.addRight c) (B.run t)
  else pt (value B.finish + ((t - 1 : ℝ) : ℂ) + c)

variable {m : ℝ} {B : Curve} {c : ℂ}

theorem congr_pt (c z : ℂ) : Homeomorph.onePointCongr (Homeomorph.addRight c) (pt z) = pt (z + c) := rfl

theorem congr_infty (c : ℂ) :
    Homeomorph.onePointCongr (Homeomorph.addRight c) OnePoint.infty = OnePoint.infty := rfl

theorem sph_infty {t : ℝ} (hB : Good m B) (h : sph B c t = OnePoint.infty) :
    t ∈ Icc (0:ℝ) 1 ∧ B.run t = OnePoint.infty := by
  unfold sph at h
  split_ifs at h with h0 h1
  · exact absurd h (pt_ne _)
  · refine ⟨⟨(not_le.1 h0).le, h1⟩, ?_⟩
    apply (Homeomorph.onePointCongr (Homeomorph.addRight c)).injective
    rw [h, congr_infty]
  · exact absurd h (pt_ne _)

theorem sph_eq_pt {t : ℝ} (hB : Good m B) (h : sph B c t ≠ OnePoint.infty) : sph B c t = pt (ext B t + c) := by
  unfold sph at h ⊢
  split_ifs at h ⊢ with h0 h1
  · rcases h0.lt_or_eq with h' | rfl
    · simp [ext, h']
    · simp [ext, Curve.start]
  · have hr : B.run t ≠ OnePoint.infty := fun e => h (by rw [e, congr_infty])
    have he : ext B t = value (B.run t) := by
      simp only [ext, if_neg (not_lt.2 (not_le.1 h0).le), if_pos h1]
    rw [he]
    conv_lhs => rw [← pt_value hr]
    rfl
  · have a : ¬ t < 0 := by linarith [not_le.1 h0]
    simp only [ext, if_neg a, if_neg h1]

theorem ext_infty {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (h : B.run t = OnePoint.infty) : ext B t = 0 := by
  simp only [ext, if_neg (not_lt.2 ht.1), if_pos ht.2, h]
  rfl

theorem continuous_sph (hB : Good m B) (c : ℂ) : Continuous (sph B c) := by
  refine continuous_if_le continuous_id continuous_const
    ((continuous_pt.comp (by fun_prop)).continuousOn) ?_ ?_
  · refine ContinuousOn.congr (f := fun t => if t ≤ 1 then
        Homeomorph.onePointCongr (Homeomorph.addRight c) (B.run t)
      else pt (value B.finish + ((t - 1 : ℝ) : ℂ) + c)) ?_ (fun t _ => rfl)
    refine (continuous_if_le continuous_id continuous_const
      (((Homeomorph.onePointCongr (Homeomorph.addRight c)).continuous.comp (continuous_run B)).continuousOn)
      ((continuous_pt.comp (by fun_prop)).continuousOn) ?_).continuousOn
    rintro t (rfl : t = 1)
    have : B.run 1 = pt (value B.finish) := (pt_value hB.finish_ne).symm
    simp only [Function.comp_apply, this, congr_pt]
    simp
  · rintro t (rfl : t = 0)
    have : B.run 0 = pt (value B.start) := (pt_value hB.start_ne).symm
    simp only [zero_le_one, if_true, this, congr_pt]
    simp

theorem injective_sph (hB : Good m B) (hc : c.re = 0) : Function.Injective (sph B c) := by
  have left : ∀ t : ℝ, t ≤ 0 → ∃ z : ℂ, sph B c t = pt z ∧ z.re = t := by
    intro t ht
    refine ⟨value B.start + t + c, by simp only [sph, if_pos ht], ?_⟩
    simp [hB.start_re, hc]
  have right : ∀ t : ℝ, 1 < t → ∃ z : ℂ, sph B c t = pt z ∧ z.re = m + (t - 1) := by
    intro t ht
    have a : ¬ t ≤ 0 := by linarith
    have b : ¬ t ≤ 1 := by linarith
    refine ⟨value B.finish + ((t - 1 : ℝ) : ℂ) + c, by simp only [sph, if_neg a, if_neg b], ?_⟩
    simp [hB.finish_re, hc]
  have mid : ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ z : ℂ, sph B c t = pt z → z.re ∈ Icc 0 m := by
    intro t h0 h1 z hz
    have e : sph B c t = Homeomorph.onePointCongr (Homeomorph.addRight c) (B.run t) := by
      simp only [sph, if_neg (not_le.2 h0), if_pos h1]
    have hr : B.run t ≠ OnePoint.infty := fun h => pt_ne z (by rw [← hz, e, h, congr_infty])
    rw [e, ← pt_value hr, congr_pt] at hz
    rw [← pt_injective hz]
    simpa [hc] using hB.re_mem t ⟨h0.le, h1⟩ hr
  have midinj : ∀ s t : ℝ, 0 < s → s ≤ 1 → 0 < t → t ≤ 1 → sph B c s = sph B c t → s = t := by
    intro s t hs0 hs1 ht0 ht1 h
    simp only [sph, if_neg (not_le.2 hs0), if_pos hs1, if_neg (not_le.2 ht0), if_pos ht1] at h
    exact hB.simple ⟨hs0.le, hs1⟩ ⟨ht0.le, ht1⟩
      ((Homeomorph.onePointCongr (Homeomorph.addRight c)).injective h)
  have zero_mid : ∀ t : ℝ, 0 < t → t ≤ 1 → sph B c t ≠ sph B c 0 := by
    intro t h0 h1 h
    have e0 : sph B c 0 = Homeomorph.onePointCongr (Homeomorph.addRight c) (B.run 0) := by
      have : B.run 0 = pt (value B.start) := (pt_value hB.start_ne).symm
      simp [sph, this]
      rfl
    rw [e0] at h
    simp only [sph, if_neg (not_le.2 h0), if_pos h1] at h
    have := hB.simple ⟨h0.le, h1⟩ ⟨le_rfl, zero_le_one⟩
      ((Homeomorph.onePointCongr (Homeomorph.addRight c)).injective h)
    exact h0.ne' this
  have key : ∀ s t : ℝ, s < t → sph B c s ≠ sph B c t := by
    intro s t hst h
    rcases le_or_gt s 0 with hs | hs
    · obtain ⟨z, hz, hzr⟩ := left s hs
      rcases le_or_gt t 0 with ht | ht
      · obtain ⟨w, hw, hwr⟩ := left t ht
        have : z = w := pt_injective (by rw [← hz, ← hw, h])
        rw [this] at hzr
        linarith
      rcases le_or_gt t 1 with ht1 | ht1
      · have hr := mid t ht ht1 z (by rw [← h, hz])
        rw [hzr] at hr
        have hs0 : s = 0 := le_antisymm hs hr.1
        exact zero_mid t ht ht1 (by rw [← h, hs0])
      · obtain ⟨w, hw, hwr⟩ := right t ht1
        have : z = w := pt_injective (by rw [← hz, ← hw, h])
        rw [this] at hzr
        linarith [hB.width]
    rcases le_or_gt t 1 with ht1 | ht1
    · exact hst.ne (midinj s t hs (hst.le.trans ht1) (hs.trans hst) ht1 h)
    obtain ⟨w, hw, hwr⟩ := right t ht1
    rcases le_or_gt s 1 with hs1 | hs1
    · have hr := mid s hs hs1 w (by rw [h, hw])
      rw [hwr] at hr
      linarith [hr.2]
    · obtain ⟨z, hz, hzr⟩ := right s hs1
      have : z = w := pt_injective (by rw [← hz, ← hw, h])
      rw [this] at hzr
      linarith
  intro s t h
  rcases lt_trichotomy s t with hlt | rfl | hlt
  · exact absurd h (key s t hlt)
  · rfl
  · exact absurd h.symm (key t s hlt)

theorem tendsto_pt_re {l : Filter ℝ} {f : ℝ → ℂ} (h : Tendsto (fun t => ‖(f t).re‖) l atTop) :
    Tendsto (fun t => pt (f t)) l (𝓝 OnePoint.infty) := by
  have h' : Tendsto f l (coclosedCompact ℂ) := by
    rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    refine tendsto_atTop_mono (fun t => ?_) h
    exact Complex.abs_re_le_norm (f t)
  exact OnePoint.tendsto_coe_infty.comp h'

theorem eventually_sph_notMem (hB : Good m B) (hc : c.re = 0) {K : Set Sph} (hK : IsClosed K)
    (hi : (OnePoint.infty : Sph) ∉ K) : (∀ᶠ t in atTop, sph B c t ∉ K) ∧ ∀ᶠ t in atBot, sph B c t ∉ K := by
  have hn : Kᶜ ∈ 𝓝 (OnePoint.infty : Sph) := hK.isOpen_compl.mem_nhds hi
  constructor
  · have : Tendsto (sph B c) atTop (𝓝 OnePoint.infty) := by
      have h : Tendsto (fun t : ℝ => pt (value B.finish + ((t - 1 : ℝ) : ℂ) + c)) atTop (𝓝 OnePoint.infty) := by
        refine tendsto_pt_re (tendsto_norm_atTop_atTop.comp ?_)
        have e : (fun t : ℝ => (value B.finish + ((t - 1 : ℝ) : ℂ) + c).re) = fun t => (m - 1) + t := by
          funext t; simp [hB.finish_re, hc]; ring
        rw [e]
        exact tendsto_atTop_add_const_left _ _ tendsto_id
      refine h.congr' ?_
      filter_upwards [eventually_gt_atTop (1:ℝ)] with t ht
      have a : ¬ t ≤ 0 := by linarith
      have b : ¬ t ≤ 1 := by linarith
      simp only [sph, if_neg a, if_neg b]
    exact this hn
  · have : Tendsto (sph B c) atBot (𝓝 OnePoint.infty) := by
      have h : Tendsto (fun t : ℝ => pt (value B.start + t + c)) atBot (𝓝 OnePoint.infty) := by
        refine tendsto_pt_re (tendsto_abs_atBot_atTop.comp ?_)
        have e : (fun t : ℝ => (value B.start + t + c).re) = fun t => t := by
          funext t; simp [hB.start_re, hc]
        rw [e]
        exact tendsto_id
      refine h.congr' ?_
      filter_upwards [eventually_le_atBot (0:ℝ)] with t ht
      simp only [sph, if_pos ht]
    exact this hn

/-- An arc of the line that stays in the finite plane is traced over one interval of times. -/
theorem exists_interval (hB : Good m B) (hc : c.re = 0) (γ : C(unitInterval, ℂ)) (hγ : Function.Injective γ)
    (h : ∀ u, pt (γ u) ∈ range (sph B c)) :
    ∃ s u : ℝ, s < u ∧ sph B c '' Icc s u = range fun v => pt (γ v) := by
  set K : Set Sph := range fun v => pt (γ v) with hK
  have hKc : IsCompact K := isCompact_range (continuous_pt.comp γ.continuous)
  have hKi : (OnePoint.infty : Sph) ∉ K := by
    rintro ⟨v, hv⟩; exact pt_ne _ hv
  set S : Set ℝ := sph B c ⁻¹' K with hS
  have hScl : IsClosed S := hKc.isClosed.preimage (continuous_sph hB c)
  have hbd : Bornology.IsBounded S := by
    obtain ⟨h1, h2⟩ := eventually_sph_notMem hB hc hKc.isClosed hKi
    obtain ⟨a, ha⟩ := eventually_atTop.1 h1
    obtain ⟨b, hb⟩ := eventually_atBot.1 h2
    refine (Metric.isBounded_Icc b a).subset fun t ht => ⟨?_, ?_⟩
    · by_contra hc'
      exact hb t (not_le.1 hc').le ht
    · by_contra hc'
      exact ha t (not_le.1 hc').le ht
  have hSc : IsCompact S := Metric.isCompact_of_isClosed_isBounded hScl hbd
  have himg : sph B c '' S = K := by
    refine image_preimage_eq_of_subset ?_
    rintro _ ⟨v, rfl⟩; exact h v
  have : CompactSpace S := isCompact_iff_compactSpace.1 hSc
  let f : S → K := fun t => ⟨sph B c t, t.2⟩
  have hf : Function.Bijective f := by
    refine ⟨fun a b hab => Subtype.ext (injective_sph hB hc (congrArg Subtype.val hab)), fun k => ?_⟩
    obtain ⟨t, ht, e⟩ : (k : Sph) ∈ sph B c '' S := by rw [himg]; exact k.2
    exact ⟨⟨t, ht⟩, Subtype.ext e⟩
  have hfc : Continuous (Equiv.ofBijective f hf) :=
    ((continuous_sph hB c).comp continuous_subtype_val).subtype_mk _
  let e := hfc.homeoOfEquivCompactToT2
  have : PreconnectedSpace K := Subtype.preconnectedSpace
    (isPreconnected_range (continuous_pt.comp γ.continuous))
  have : PreconnectedSpace S := by
    refine ⟨?_⟩
    have := isPreconnected_range e.symm.continuous
    rwa [e.symm.surjective.range_eq] at this
  have hSpre : IsPreconnected S := isPreconnected_iff_preconnectedSpace.2 this
  have hmem : ∀ v, ∃ t ∈ S, sph B c t = pt (γ v) := by
    intro v
    have : pt (γ v) ∈ sph B c '' S := by rw [himg]; exact ⟨v, rfl⟩
    exact this
  obtain ⟨t0, ht0, e0⟩ := hmem 0
  obtain ⟨t1, ht1, e1⟩ := hmem 1
  have hne : t0 ≠ t1 := by
    intro hh
    rw [hh, e1] at e0
    exact one_ne_zero (hγ (pt_injective e0))
  have hIcc : S = Icc (sInf S) (sSup S) := eq_Icc_of_connected_compact ⟨⟨t0, ht0⟩, hSpre⟩ hSc
  refine ⟨sInf S, sSup S, ?_, by rw [← hIcc, himg]⟩
  have a0 : t0 ∈ Icc (sInf S) (sSup S) := hIcc ▸ ht0
  have a1 : t1 ∈ Icc (sInf S) (sSup S) := hIcc ▸ ht1
  rcases hne.lt_or_gt with hlt | hlt
  · exact lt_of_le_of_lt a0.1 (lt_of_lt_of_le hlt a1.2)
  · exact lt_of_le_of_lt a1.1 (lt_of_lt_of_le hlt a0.2)

/-! ### Pieces -/

def pfun (B : Curve) (c : ℂ) (s u : ℝ) : ℝ → Sph := fun v => pt (ext B (s + (u - s) * v) + c)

theorem mem_uIcc_affine (s u : ℝ) {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) : s + (u - s) * v ∈ uIcc s u := by
  rcases le_total s u with h | h
  · rw [uIcc_of_le h]
    constructor <;> nlinarith [hv.1, hv.2]
  · rw [uIcc_of_ge h]
    constructor <;> nlinarith [hv.1, hv.2]

theorem image_affine (s u : ℝ) : (fun v => s + (u - s) * v) '' Icc (0:ℝ) 1 = uIcc s u := by
  apply Subset.antisymm
  · rintro _ ⟨v, hv, rfl⟩; exact mem_uIcc_affine s u hv
  · intro x hx
    rcases eq_or_ne s u with h | h
    · subst h
      rw [uIcc_self, mem_singleton_iff] at hx
      exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [hx]⟩
    have hd : u - s ≠ 0 := sub_ne_zero.2 h.symm
    have e : s + (u - s) * ((x - s) / (u - s)) = x := by field_simp; ring
    refine ⟨(x - s) / (u - s), ?_, e⟩
    rcases h.lt_or_gt with h' | h'
    · rw [uIcc_of_le h'.le] at hx
      have hp : 0 < u - s := sub_pos.2 h'
      exact ⟨div_nonneg (by linarith [hx.1]) hp.le, (div_le_one hp).2 (by linarith [hx.2])⟩
    · rw [uIcc_of_ge h'.le] at hx
      have hn : u - s < 0 := sub_neg.2 h'
      exact ⟨div_nonneg_of_nonpos (by linarith [hx.2]) hn.le, (div_le_one_of_neg hn).2 (by linarith [hx.1])⟩

/-- A piece that avoids `∞` is an injective curve. -/
theorem piece_cont (hB : Good m B) (hc : c.re = 0) {s u : ℝ} (hsu : s ≠ u)
    (h : ∀ τ ∈ uIcc s u, sph B c τ ≠ OnePoint.infty) :
    ∃ p : RawCurve, Function.Injective p ∧ Curve.ofFun (pfun B c s u) = Curve.ofRaw p ∧
      range p = sph B c '' uIcc s u ∧ ∀ v : unitInterval, p v = sph B c (s + (u - s) * v) := by
  let p : RawCurve := ⟨fun v => sph B c (s + (u - s) * v),
    (continuous_sph hB c).comp (by fun_prop)⟩
  have hp : ∀ v : unitInterval, p v = pfun B c s u v := fun v =>
    sph_eq_pt hB (h _ (mem_uIcc_affine s u v.2))
  refine ⟨p, fun a b hab => ?_, IGBlueprint.Lib.N17_2Chart.ofFun_eq hp, ?_, fun v => rfl⟩
  · have := injective_sph hB hc hab
    exact Subtype.ext (mul_left_cancel₀ (sub_ne_zero.2 hsu.symm) (add_left_cancel this))
  · rw [← image_affine, image_image]
    ext w
    constructor
    · rintro ⟨v, rfl⟩; exact ⟨v, v.2, rfl⟩
    · rintro ⟨v, hv, rfl⟩; exact ⟨⟨v, hv⟩, rfl⟩

/-- A piece through `∞` is not continuous. -/
theorem piece_jump (hB : Good m B) (hc : c.re = 0) {s u : ℝ} (hsu : s ≠ u) {τ : ℝ} (hτ : τ ∈ uIcc s u)
    (h : sph B c τ = OnePoint.infty) : Curve.ofFun (pfun B c s u) = junk := by
  have hno : ¬ ∃ p : RawCurve, ∀ v : unitInterval, p v = pfun B c s u v := by
    rintro ⟨p, hp⟩
    rw [← image_affine] at hτ
    obtain ⟨v0, hv0, e0⟩ := hτ
    let w : unitInterval := ⟨v0, hv0⟩
    have hG : Continuous fun v : unitInterval => sph B c (s + (u - s) * v) :=
      (continuous_sph hB c).comp (by fun_prop)
    have hd : Dense ({w}ᶜ : Set unitInterval) := dense_compl_singleton w
    have heq : (p : unitInterval → Sph) = fun v : unitInterval => sph B c (s + (u - s) * v) := by
      refine Continuous.ext_on hd p.continuous hG fun v hv => ?_
      have hne : sph B c (s + (u - s) * v) ≠ OnePoint.infty := by
        intro e
        have := injective_sph hB hc (e.trans h.symm)
        rw [← e0] at this
        exact hv (Subtype.ext (mul_left_cancel₀ (sub_ne_zero.2 hsu.symm) (add_left_cancel this)))
      rw [hp v, sph_eq_pt hB hne]; rfl
    have := congrFun heq w
    rw [hp w, show (s + (u - s) * (w:ℝ)) = τ from e0, h] at this
    exact pt_ne _ this
  unfold Curve.ofFun junk
  congr 2
  funext p
  exact propext ⟨fun hp => hno ⟨p, hp⟩, False.elim⟩

theorem ofRaw_eq_of_reparam {p q : RawCurve} (e : unitInterval ≃o unitInterval) (h : ∀ u, p u = q (e u)) :
    Curve.ofRaw p = Curve.ofRaw q := by
  refine Quot.sound (le_antisymm ?_ (IGBlueprint.Lib.CurveBorel.matchCost_nonneg p q))
  unfold matchCost
  have h0 : sSup (range fun u => sdist (p u) (q (e u))) = 0 := by
    have : (fun u => sdist (p u) (q (e u))) = fun _ => (0:ℝ) := by
      funext u; rw [h u, IGBlueprint.Lib.CurveBorel.sdist_self]
    rw [this, range_const, csSup_singleton]
  by_cases hb : BddBelow {r | ∃ e : unitInterval ≃o unitInterval, r = sSup (range fun u => sdist (p u) (q (e u)))}
  · exact csInf_le hb ⟨e, h0.symm⟩
  · rw [Real.sInf_of_not_bddBelow hb]

/-- Two injective curves with the same range agree, up to the orientation. -/
theorem ofRaw_eq_or {p q : RawCurve} (hp : Function.Injective p) (hq : Function.Injective q)
    (h : range p = range q) : Curve.ofRaw p = Curve.ofRaw q ∨
      Curve.ofRaw p = Curve.ofRaw (q.comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩) := by
  have hqe : Topology.IsEmbedding q := (q.continuous.isClosedEmbedding hq).isEmbedding
  have hmem : ∀ u, ∃ v, q v = p u := fun u => by
    have : p u ∈ range q := h ▸ mem_range_self u
    exact this
  choose e he using hmem
  have hec : Continuous e := by
    rw [hqe.continuous_iff]
    have : q ∘ e = p := funext he
    rw [this]
    exact p.continuous
  have hei : Function.Injective e := fun a b hab => hp (by rw [← he a, ← he b, hab])
  have hes : Function.Surjective e := fun v => by
    obtain ⟨u, hu⟩ : q v ∈ range p := h.symm ▸ mem_range_self v
    exact ⟨u, hq (by rw [he u, hu])⟩
  rcases Continuous.strictMono_of_inj_boundedOrder' hec hei with hm | ha
  · exact Or.inl (ofRaw_eq_of_reparam (StrictMono.orderIsoOfSurjective e hm hes) fun u => (he u).symm)
  · refine Or.inr ?_
    have hm : StrictMono fun u => unitInterval.symm (e u) := fun a b hab =>
      unitInterval.strictAnti_symm (ha hab)
    refine ofRaw_eq_of_reparam (StrictMono.orderIsoOfSurjective _ hm
      (unitInterval.symm_bijective.surjective.comp hes)) fun u => ?_
    show p u = q (unitInterval.symm (unitInterval.symm (e u)))
    rw [unitInterval.symm_symm, he u]

theorem ofRaw_symm_affine (hB : Good m B) (hc : c.re = 0) {s u : ℝ} (hsu : s ≠ u)
    (h : ∀ τ ∈ uIcc s u, sph B c τ ≠ OnePoint.infty) (q : RawCurve) (hq : Function.Injective q)
    (hr : sph B c '' uIcc s u = range q) :
    Curve.ofFun (pfun B c s u) = Curve.ofRaw q ∨ Curve.ofFun (pfun B c u s) = Curve.ofRaw q := by
  obtain ⟨p, hp, hpf, hpr, hpv⟩ := piece_cont hB hc hsu h
  obtain ⟨p', hp', hpf', hpr', hpv'⟩ := piece_cont hB hc hsu.symm (by rwa [uIcc_comm])
  rcases ofRaw_eq_or hq hp (by rw [hpr, hr]) with e | e
  · exact Or.inl (by rw [hpf, e])
  · refine Or.inr (by
      rw [hpf', e]
      congr 1
      ext v
      show p' v = p (unitInterval.symm v)
      rw [hpv', hpv, unitInterval.coe_symm_eq]
      congr 1
      ring)

theorem start_ofRaw (p : RawCurve) : (Curve.ofRaw p).start = p 0 := IGBlueprint.Lib.N4_3Rep.start_ofRaw p

theorem finish_ofRaw (p : RawCurve) : (Curve.ofRaw p).finish = p 1 := IGBlueprint.Lib.N4_3Rep.finish_ofRaw p

/-! ### Common arcs -/

def Junked (G : Set ℂ) : Prop := junk.Simple ∧ ∀ z ∈ junk.trace, z ∈ pt '' G

/-- The first line also has to trace the junk curve forwards. -/
def Ahead (B : Curve) (c : ℂ) : Prop :=
  Junked (lineSet B c) ∧ ∃ s u : ℝ, s < u ∧ pt (ext B s + c) = junk.start ∧ pt (ext B u + c) = junk.finish

def Arc (F H : Set ℂ) : Prop := ∃ γ : C(unitInterval, ℂ), Function.Injective γ ∧ ∀ u, γ u ∈ F ∧ γ u ∈ H

theorem sharedAny_eq (a b : Curve) (m j1 j2 : ℝ) (i k : ℤ) :
    ((line m a).translate i).sharedAny ((line m b).translate k) ↔
      ∃ s u t v : ℝ, s < u ∧ t ≠ v ∧
        Curve.ofFun (pfun a (fullTurn * i * Complex.I) s u) =
          Curve.ofFun (pfun b (fullTurn * k * Complex.I) t v) := by
  constructor
  · rintro ⟨s, -, u, -, t, -, v, -, h1, h2, h3⟩
    exact ⟨s, u, t, v, h1, h2, h3⟩
  · rintro ⟨s, u, t, v, h1, h2, h3⟩
    exact ⟨s, trivial, u, trivial, t, trivial, v, trivial, h1, h2, h3⟩

theorem shift_re (i : ℤ) : ((fullTurn : ℂ) * i * Complex.I).re = 0 := by
  simp

theorem injective_raw_rep {d : Curve} (h : d.Simple) : Function.Injective d.rep := by
  intro a b hab
  refine Subtype.ext (h a.2 b.2 ?_)
  rw [run_projIcc d a a.2, run_projIcc d b b.2, projIcc_val, projIcc_val]
  exact hab

theorem range_rep (d : Curve) : range d.rep = d.trace := by
  ext w
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨v, v.2, by rw [run_projIcc d v v.2, projIcc_val]⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨⟨t, ht⟩, by rw [run_projIcc d t ht, projIcc_of_mem zero_le_one ht]⟩

theorem arc_of_raw {p : RawCurve} (hp : Function.Injective p) (h : ∀ v, p v ≠ OnePoint.infty) :
    ∃ γ : C(unitInterval, ℂ), Function.Injective γ ∧ ∀ v, pt (γ v) = p v := by
  have hc : Continuous fun v => value (p v) := by
    have : Topology.IsEmbedding pt := OnePoint.isOpenEmbedding_coe.isEmbedding
    rw [this.continuous_iff]
    have e : pt ∘ (fun v => value (p v)) = p := funext fun v => pt_value (h v)
    rw [e]; exact p.continuous
  refine ⟨⟨_, hc⟩, fun a b hab => hp ?_, fun v => pt_value (h v)⟩
  rw [← pt_value (h a), ← pt_value (h b)]
  exact congrArg pt hab

/-- Two short arcs disjoint from two given points. -/
theorem exists_avoid (γ : C(unitInterval, ℂ)) (hγ : Function.Injective γ) (x y : ℂ) :
    ∃ δ : C(unitInterval, ℂ), Function.Injective δ ∧ (∀ v, ∃ w, δ v = γ w) ∧ ∀ v, δ v ≠ x ∧ δ v ≠ y := by
  have hsub : ∀ a : ℝ, 0 ≤ a → a + 1/10 ≤ 1 →
      ∃ δ : C(unitInterval, ℂ), Function.Injective δ ∧
        (∀ v, ∃ w : unitInterval, (w:ℝ) ∈ Icc a (a + 1/10) ∧ δ v = γ w) := by
    intro a ha ha1
    have hm : ∀ v : unitInterval, a + (v:ℝ)/10 ∈ unitInterval := fun v =>
      ⟨by linarith [v.2.1], by linarith [v.2.2]⟩
    let g : C(unitInterval, unitInterval) := ⟨fun v => ⟨a + (v:ℝ)/10, hm v⟩, by fun_prop⟩
    refine ⟨γ.comp g, hγ.comp ?_, fun v => ⟨g v, ⟨?_, ?_⟩, rfl⟩⟩
    · intro v w h
      have := congrArg (fun z : unitInterval => (z:ℝ)) h
      exact Subtype.ext (by simp [g] at this; linarith)
    · show a ≤ a + (v:ℝ)/10
      linarith [v.2.1]
    · show a + (v:ℝ)/10 ≤ a + 1/10
      linarith [v.2.2]
  have pick : ∃ a : ℝ, 0 ≤ a ∧ a + 1/10 ≤ 1 ∧
      ∀ w : unitInterval, (w:ℝ) ∈ Icc a (a + 1/10) → γ w ≠ x ∧ γ w ≠ y := by
    by_contra hc
    push Not at hc
    have bad : ∀ a : ℝ, 0 ≤ a → a + 1/10 ≤ 1 →
        ∃ w : unitInterval, (w:ℝ) ∈ Icc a (a + 1/10) ∧ (γ w = x ∨ γ w = y) := by
      intro a ha ha1
      obtain ⟨w, hw, h⟩ := hc a ha ha1
      refine ⟨w, hw, ?_⟩
      by_cases hx : γ w = x
      · exact Or.inl hx
      · exact Or.inr (h hx)
    obtain ⟨w1, h1, e1⟩ := bad 0 le_rfl (by norm_num)
    obtain ⟨w2, h2, e2⟩ := bad (2/5) (by norm_num) (by norm_num)
    obtain ⟨w3, h3, e3⟩ := bad (4/5) (by norm_num) (by norm_num)
    have n12 : γ w1 ≠ γ w2 := fun h => by
      have := hγ h; rw [this] at h1; linarith [h1.2, h2.1]
    have n13 : γ w1 ≠ γ w3 := fun h => by
      have := hγ h; rw [this] at h1; linarith [h1.2, h3.1]
    have n23 : γ w2 ≠ γ w3 := fun h => by
      have := hγ h; rw [this] at h2; linarith [h2.2, h3.1]
    rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2 <;> rcases e3 with e3 | e3
    all_goals first
      | exact n12 (e1.trans e2.symm)
      | exact n13 (e1.trans e3.symm)
      | exact n23 (e2.trans e3.symm)
  obtain ⟨a, ha, ha1, hav⟩ := pick
  obtain ⟨δ, hδ, hw⟩ := hsub a ha ha1
  refine ⟨δ, hδ, fun v => ?_, fun v => ?_⟩
  · obtain ⟨w, _, e⟩ := hw v; exact ⟨w, e⟩
  · obtain ⟨w, h, e⟩ := hw v
    rw [e]; exact hav w h

theorem mem_sph_of_lineSet (hB : Good m B) {z : ℂ} (hz : z ∈ lineSet B c) (hne : z ≠ c) : pt z ∈ range (sph B c) := by
  obtain ⟨t, rfl⟩ := hz
  refine ⟨t, sph_eq_pt hB fun h => hne ?_⟩
  obtain ⟨ht, hr⟩ := sph_infty hB h
  simp [ext_infty ht hr]

theorem mem_lineSet_of_sph (hB : Good m B) {t : ℝ} {z : ℂ} (h : sph B c t = pt z) : z ∈ lineSet B c := by
  have hne : sph B c t ≠ OnePoint.infty := h ▸ pt_ne z
  exact ⟨t, pt_injective ((sph_eq_pt hB hne).symm.trans h)⟩

theorem infty_mem_trace (hB : Good m B) {t : ℝ} (h : sph B c t = OnePoint.infty) :
    (OnePoint.infty : Sph) ∈ B.trace := by
  obtain ⟨ht, hr⟩ := sph_infty hB h
  exact ⟨t, ht, hr⟩

theorem jump_of_mem (hB : Good m B) (c : ℂ) (h : (OnePoint.infty : Sph) ∈ B.trace) :
    ∃ τ ∈ uIcc (0:ℝ) 1, sph B c τ = OnePoint.infty := by
  obtain ⟨t, ht, e⟩ := h
  have h0 : t ≠ 0 := by
    rintro rfl; exact hB.start_ne e
  refine ⟨t, by rwa [uIcc_of_le zero_le_one], ?_⟩
  simp only [sph, if_neg (not_le.2 (lt_of_le_of_ne ht.1 h0.symm)), if_pos ht.2, e, congr_infty]

theorem sharedAny_iff {a b : Curve} (ha : Good m a) (hb : Good m b) (i k : ℤ) :
    ((line m a).translate i).sharedAny ((line m b).translate k) ↔
      ((OnePoint.infty : Sph) ∈ a.trace ∧ (OnePoint.infty : Sph) ∈ b.trace) ∨
      ((OnePoint.infty : Sph) ∈ a.trace ∧ Junked (lineSet b (fullTurn * k * Complex.I))) ∨
      ((OnePoint.infty : Sph) ∈ b.trace ∧ Ahead a (fullTurn * i * Complex.I)) ∨
      Arc (lineSet a (fullTurn * i * Complex.I)) (lineSet b (fullTurn * k * Complex.I)) := by
  rw [sharedAny_eq a b m 0 0 i k]
  set c : ℂ := fullTurn * i * Complex.I with hcdef
  set d : ℂ := fullTurn * k * Complex.I with hddef
  have hc : c.re = 0 := shift_re i
  have hd : d.re = 0 := shift_re k
  have junked : ∀ (B : Curve) (e : ℂ), Good m B → e.re = 0 → ∀ s u : ℝ, s ≠ u →
      (∀ τ ∈ uIcc s u, sph B e τ ≠ OnePoint.infty) → Curve.ofFun (pfun B e s u) = junk →
      Junked (lineSet B e) := by
    intro B e hB he s u hsu h hj
    obtain ⟨p, hp, hpf, hpr, -⟩ := piece_cont hB he hsu h
    rw [hpf] at hj
    unfold Junked
    rw [← hj]
    refine ⟨IGBlueprint.Lib.N4_5B.simple_ofRaw hp, fun z hz => ?_⟩
    rw [IGBlueprint.Lib.N15_3G1Cut.trace_ofRaw, hpr] at hz
    obtain ⟨τ, hτ, rfl⟩ := hz
    exact ⟨_, mem_range_self τ, (sph_eq_pt hB (h τ hτ)).symm⟩
  have unjunk : ∀ (B : Curve) (e : ℂ), Good m B → e.re = 0 → (OnePoint.infty : Sph) ∉ B.trace →
      Junked (lineSet B e) → ∃ s u : ℝ, s ≠ u ∧ Curve.ofFun (pfun B e s u) = junk := by
    intro B e hB he hi ⟨hs, ht⟩
    have hfin : ∀ τ, sph B e τ ≠ OnePoint.infty := fun τ h => hi (infty_mem_trace hB h)
    have hrep := injective_raw_rep hs
    have hne : ∀ v, junk.rep v ≠ OnePoint.infty := by
      intro v h
      obtain ⟨z, _, hz⟩ := ht (junk.rep v) (range_rep junk ▸ mem_range_self v)
      exact pt_ne z (hz.trans h)
    obtain ⟨γ, hγ, hγv⟩ := arc_of_raw hrep hne
    have hmem : ∀ v, pt (γ v) ∈ range (sph B e) := by
      intro v
      obtain ⟨z, ⟨τ, hτ⟩, hz⟩ := ht (junk.rep v) (range_rep junk ▸ mem_range_self v)
      refine ⟨τ, ?_⟩
      exact (sph_eq_pt hB (hfin τ)).trans ((congrArg pt hτ).trans (hz.trans (hγv v).symm))
    obtain ⟨s, u, hsu, himg⟩ := exists_interval hB he γ hγ hmem
    have hr : sph B e '' uIcc s u = range junk.rep := by
      rw [uIcc_of_le hsu.le, himg]
      exact congrArg range (funext hγv)
    have hjr : Curve.ofRaw junk.rep = junk := IGBlueprint.Lib.N17_2Chart.ofRaw_rep junk
    rcases ofRaw_symm_affine hB he hsu.ne (fun τ _ => hfin τ) junk.rep hrep hr with h | h
    · exact ⟨s, u, hsu.ne, h.trans hjr⟩
    · exact ⟨u, s, hsu.ne', h.trans hjr⟩
  constructor
  · rintro ⟨s, u, t, v, hsu, htv, he⟩
    by_cases h1 : ∃ τ ∈ uIcc s u, sph a c τ = OnePoint.infty
    · obtain ⟨τ, hτ, e1⟩ := h1
      rw [piece_jump ha hc hsu.ne hτ e1] at he
      by_cases h2 : ∃ τ' ∈ uIcc t v, sph b d τ' = OnePoint.infty
      · obtain ⟨τ', _, e2⟩ := h2
        exact Or.inl ⟨infty_mem_trace ha e1, infty_mem_trace hb e2⟩
      · push Not at h2
        exact Or.inr (Or.inl ⟨infty_mem_trace ha e1, junked b d hb hd t v htv h2 he.symm⟩)
    push Not at h1
    by_cases h2 : ∃ τ' ∈ uIcc t v, sph b d τ' = OnePoint.infty
    · obtain ⟨τ', hτ, e2⟩ := h2
      rw [piece_jump hb hd htv hτ e2] at he
      refine Or.inr (Or.inr (Or.inl ⟨infty_mem_trace hb e2, junked a c ha hc s u hsu.ne h1 he, s, u, hsu, ?_⟩))
      obtain ⟨p, hp, hpf, -, hpv⟩ := piece_cont ha hc hsu.ne h1
      rw [hpf] at he
      rw [← he, start_ofRaw, finish_ofRaw, hpv, hpv]
      have e0 : s + (u - s) * ((0 : unitInterval) : ℝ) = s := by simp
      have e1 : s + (u - s) * ((1 : unitInterval) : ℝ) = u := by simp
      rw [e0, e1]
      exact ⟨(sph_eq_pt ha (h1 s left_mem_uIcc)).symm, (sph_eq_pt ha (h1 u right_mem_uIcc)).symm⟩
    push Not at h2
    refine Or.inr (Or.inr (Or.inr ?_))
    obtain ⟨p, hp, hpf, hpr, -⟩ := piece_cont ha hc hsu.ne h1
    obtain ⟨q, hq, hqf, hqr, -⟩ := piece_cont hb hd htv h2
    have hrange : range p = range q := by
      rw [← IGBlueprint.Lib.N15_3G1Cut.trace_ofRaw, ← IGBlueprint.Lib.N15_3G1Cut.trace_ofRaw,
        ← hpf, ← hqf, he]
    have hfin : ∀ w, p w ≠ OnePoint.infty := by
      intro w
      obtain ⟨τ, hτ, e⟩ : p w ∈ sph a c '' uIcc s u := hpr ▸ mem_range_self w
      exact e ▸ h1 τ hτ
    obtain ⟨γ, hγ, hγv⟩ := arc_of_raw hp hfin
    refine ⟨γ, hγ, fun w => ?_⟩
    obtain ⟨τ, hτ, e⟩ : p w ∈ sph a c '' uIcc s u := hpr ▸ mem_range_self w
    obtain ⟨τ', hτ', e'⟩ : p w ∈ sph b d '' uIcc t v := by
      rw [← hqr, ← hrange]; exact mem_range_self w
    exact ⟨mem_lineSet_of_sph ha (e.trans (hγv w).symm), mem_lineSet_of_sph hb (e'.trans (hγv w).symm)⟩
  · have both : (OnePoint.infty : Sph) ∈ a.trace → (OnePoint.infty : Sph) ∈ b.trace →
        ∃ s u t v : ℝ, s < u ∧ t ≠ v ∧ Curve.ofFun (pfun a c s u) = Curve.ofFun (pfun b d t v) := by
      intro h1 h2
      obtain ⟨τ, hτ, e1⟩ := jump_of_mem ha c h1
      obtain ⟨τ', hτ', e2⟩ := jump_of_mem hb d h2
      exact ⟨0, 1, 0, 1, zero_lt_one, zero_ne_one, by
        rw [piece_jump ha hc zero_ne_one hτ e1, piece_jump hb hd zero_ne_one hτ' e2]⟩
    rintro (⟨h1, h2⟩ | ⟨h1, hj⟩ | ⟨h2, hj⟩ | ⟨γ, hγ, hmem⟩)
    · exact both h1 h2
    · by_cases h2 : (OnePoint.infty : Sph) ∈ b.trace
      · exact both h1 h2
      obtain ⟨t, v, htv, e⟩ := unjunk b d hb hd h2 hj
      obtain ⟨τ, hτ, e1⟩ := jump_of_mem ha c h1
      exact ⟨0, 1, t, v, zero_lt_one, htv, by rw [piece_jump ha hc zero_ne_one hτ e1, e]⟩
    · by_cases h1 : (OnePoint.infty : Sph) ∈ a.trace
      · exact both h1 h2
      obtain ⟨hj, s, u, hsu, hs0, hu1⟩ := hj
      obtain ⟨τ, hτ, e2⟩ := jump_of_mem hb d h2
      obtain ⟨s', u', hsu', e⟩ := unjunk a c ha hc h1 hj
      have hfin : ∀ τ, sph a c τ ≠ OnePoint.infty := fun τ h => h1 (infty_mem_trace ha h)
      obtain ⟨p, hp, hpf, -, hpv⟩ := piece_cont ha hc hsu' (fun τ _ => hfin τ)
      have hjp : junk = Curve.ofRaw p := e.symm.trans hpf
      have a0 : sph a c s = sph a c s' := by
        rw [sph_eq_pt ha (hfin s), hs0, hjp, start_ofRaw, hpv]; simp
      have a1 : sph a c u = sph a c u' := by
        rw [sph_eq_pt ha (hfin u), hu1, hjp, finish_ofRaw, hpv]; simp
      have es := injective_sph ha hc a0
      have eu := injective_sph ha hc a1
      subst es eu
      exact ⟨s, u, 0, 1, hsu, zero_ne_one, by rw [piece_jump hb hd zero_ne_one hτ e2, e]⟩
    · obtain ⟨δ, hδ, hsub, hav⟩ := exists_avoid γ hγ c d
      have h1 : ∀ w, pt (δ w) ∈ range (sph a c) := fun w => by
        obtain ⟨x, hx⟩ := hsub w
        exact mem_sph_of_lineSet ha (hx ▸ (hmem x).1) (hav w).1
      have h2 : ∀ w, pt (δ w) ∈ range (sph b d) := fun w => by
        obtain ⟨x, hx⟩ := hsub w
        exact mem_sph_of_lineSet hb (hx ▸ (hmem x).2) (hav w).2
      obtain ⟨s, u, hsu, himg⟩ := exists_interval ha hc δ hδ h1
      obtain ⟨t, v, htv, himg'⟩ := exists_interval hb hd δ hδ h2
      have fin : ∀ (B : Curve) (e : ℂ), Good m B → e.re = 0 → ∀ s u : ℝ, s < u →
          sph B e '' Icc s u = (range fun v => pt (δ v)) →
          ∀ τ ∈ uIcc s u, sph B e τ ≠ OnePoint.infty := by
        intro B e _ _ s u hsu h τ hτ hinf
        rw [uIcc_of_le hsu.le] at hτ
        obtain ⟨w, hw⟩ : sph B e τ ∈ range fun v => pt (δ v) := h ▸ mem_image_of_mem _ hτ
        exact pt_ne _ (hw.trans hinf)
      have f1 := fin a c ha hc s u hsu himg
      have f2 := fin b d hb hd t v htv himg'
      obtain ⟨p, hp, hpf, hpr, -⟩ := piece_cont ha hc hsu.ne f1
      have hr : sph b d '' uIcc t v = range p := by
        rw [hpr, uIcc_of_le hsu.le, uIcc_of_le htv.le, himg, himg']
      rcases ofRaw_symm_affine hb hd htv.ne f2 p hp hr with h | h
      · exact ⟨s, u, t, v, hsu, htv.ne, by rw [hpf, h]⟩
      · exact ⟨s, u, v, t, hsu, htv.ne', by rw [hpf, h]⟩

/-! ### Measurability -/

section Meas

variable {Y : Type*} [MeasurableSpace Y]

theorem code_line {B : Y → Curve} (hB : Measurable B) (c : ℂ) : Code fun y => lineSet (B y) c := by
  have hs : Measurable fun y => value (B y).start :=
    measurable_value.comp (measurable_run.comp (hB.prodMk (measurable_const (a := (0:ℝ)))))
  have hf : Measurable fun y => value (B y).finish :=
    measurable_value.comp (measurable_run.comp (hB.prodMk (measurable_const (a := (1:ℝ)))))
  have hinf : MeasurableSet {y | (OnePoint.infty : Sph) ∈ (B y).trace} :=
    (hB.prodMk (measurable_const (a := (OnePoint.infty : Sph)))) IGBlueprint.Lib.N5_3.measurable_tracePoint
  have mem : ∀ y z, z ∈ lineSet (B y) c ↔
      (z - c - value (B y).start ∈ Complex.ofReal '' Iic 0) ∨
      (pt (z - c) ∈ (B y).trace ∨ ((OnePoint.infty : Sph) ∈ (B y).trace ∧ z - c = 0)) ∨
      (z - c - value (B y).finish ∈ Complex.ofReal '' Ici 0) := by
    intro y z
    have e : z ∈ lineSet (B y) c ↔ z - c ∈ range (ext (B y)) := by
      constructor
      · rintro ⟨t, rfl⟩; exact ⟨t, by ring⟩
      · rintro ⟨t, ht⟩; exact ⟨t, by show ext (B y) t + c = z; rw [ht]; ring⟩
    rw [e, range_ext, value_image]
    have ray : ∀ (v w : ℂ) (S : Set ℝ), w ∈ (fun t : ℝ => v + (t:ℂ)) '' S ↔ w - v ∈ Complex.ofReal '' S := by
      intro v w S
      constructor
      · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, by ring⟩
      · rintro ⟨t, ht, h⟩; exact ⟨t, ht, by show v + Complex.ofReal t = w; rw [h]; ring⟩
    simp only [mem_union, ray, mem_preimage, mem_inter_iff, mem_setOf_eq, mem_singleton_iff]
  have real : ∀ S : Set ℝ, IsClosed S → MeasurableSet (Complex.ofReal '' S) := fun S hS =>
    (Complex.isometry_ofReal.isClosedEmbedding.isClosedMap S hS).measurableSet
  refine ⟨fun y => isClosed_lineSet _ _, ?_, fun K hK => ?_⟩
  · have e : {p : Y × ℂ | p.2 ∈ lineSet (B p.1) c} =
        (fun p : Y × ℂ => p.2 - c - value (B p.1).start) ⁻¹' (Complex.ofReal '' Iic 0) ∪
        (((fun p : Y × ℂ => (B p.1, pt (p.2 - c))) ⁻¹' {z : Curve × Sph | z.2 ∈ z.1.trace} ∪
          (Prod.fst ⁻¹' {y | (OnePoint.infty : Sph) ∈ (B y).trace} ∩ (fun p : Y × ℂ => p.2 - c) ⁻¹' {0})) ∪
        (fun p : Y × ℂ => p.2 - c - value (B p.1).finish) ⁻¹' (Complex.ofReal '' Ici 0)) := by
      ext p
      exact mem p.1 p.2
    rw [e]
    have h2 : Measurable fun p : Y × ℂ => p.2 - c := measurable_snd.sub_const c
    refine MeasurableSet.union ?_ (MeasurableSet.union (MeasurableSet.union ?_ ?_) ?_)
    · exact (h2.sub (hs.comp measurable_fst)) (real _ isClosed_Iic)
    · exact ((hB.comp measurable_fst).prodMk (continuous_pt.measurable.comp h2))
        IGBlueprint.Lib.N5_3.measurable_tracePoint
    · exact (measurable_fst hinf).inter (h2 (measurableSet_singleton 0))
    · exact (h2.sub (hf.comp measurable_fst)) (real _ isClosed_Ici)
  · set K' : Set ℂ := (fun z => z - c) '' K with hK'
    have hK'c : IsCompact K' := hK.image (by fun_prop)
    have ray : ∀ (v : ℂ) (S : Set ℝ), Disjoint K' ((fun t : ℝ => v + (t:ℂ)) '' S) ↔
        v ∉ K' - Complex.ofReal '' S := by
      intro v S
      rw [disjoint_left]
      constructor
      · rintro h ⟨k, hk, _, ⟨t, ht, rfl⟩, e⟩
        exact h hk ⟨t, ht, by
          have e' : k - (t:ℂ) = v := e
          rw [← e']; ring⟩
      · rintro h k hk ⟨t, ht, rfl⟩
        exact h ⟨_, hk, _, mem_image_of_mem _ ht, show v + (t:ℂ) - (t:ℂ) = v by ring⟩
    have hsub : ∀ S : Set ℝ, IsClosed S → IsClosed (K' - Complex.ofReal '' S) := by
      intro S hS
      have h1 : IsClosed (Complex.ofReal '' S) := Complex.isometry_ofReal.isClosedEmbedding.isClosedMap S hS
      rw [sub_eq_add_neg, add_comm]
      exact h1.neg.add_right_of_isCompact hK'c
    have e : {y | Disjoint K (lineSet (B y) c)} =
        {y | (value (B y).start) ∈ (K' - Complex.ofReal '' Iic 0)}ᶜ ∩
        (({y | Disjoint (B y).trace (pt '' K')} ∩ ({_y : Y | (0:ℂ) ∈ K'} ∩
          {y | (OnePoint.infty : Sph) ∈ (B y).trace})ᶜ) ∩
        {y | (value (B y).finish) ∈ (K' - Complex.ofReal '' Ici 0)}ᶜ) := by
      ext y
      have d1 : Disjoint K (lineSet (B y) c) ↔ Disjoint K' (range (ext (B y))) := by
        rw [disjoint_left, disjoint_left]
        constructor
        · rintro h _ ⟨k, hk, rfl⟩ ⟨t, ht⟩
          exact h hk ⟨t, by show ext (B y) t + c = k; rw [ht]; ring⟩
        · rintro h k hk ⟨t, rfl⟩
          exact h ⟨_, hk, rfl⟩ ⟨t, by ring⟩
      have d2 : Disjoint K' (value '' (B y).trace) ↔ Disjoint (B y).trace (pt '' K') ∧
          ¬ ((0:ℂ) ∈ K' ∧ (OnePoint.infty : Sph) ∈ (B y).trace) := by
        rw [disjoint_left, disjoint_left]
        constructor
        · intro h
          refine ⟨?_, fun ⟨h0, hi⟩ => h h0 ⟨_, hi, rfl⟩⟩
          rintro _ hw ⟨k, hk, rfl⟩
          exact h hk ⟨_, hw, rfl⟩
        · rintro ⟨h1, h2⟩ k hk ⟨w, hw, rfl⟩
          induction w using OnePoint.rec with
          | infty => exact h2 ⟨hk, hw⟩
          | coe z => exact h1 hw ⟨z, hk, rfl⟩
      show Disjoint K (lineSet (B y) c) ↔ _
      rw [d1, range_ext, disjoint_union_right, disjoint_union_right, ray, ray, d2]
      rfl
    rw [e]
    refine (hs (hsub _ isClosed_Iic).measurableSet).compl.inter
      ((MeasurableSet.inter ?_ ((MeasurableSet.const _).inter hinf).compl).inter
        (hf (hsub _ isClosed_Ici).measurableSet).compl)
    exact hB (IGBlueprint.Lib.N4_1.measurableSet_disjoint_trace (hK'c.image continuous_pt))

variable [StandardBorelSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]

theorem nm_junked {G : Y → Set ℂ} (hG : Code G) : NullMeasurableSet {y | Junked (G y)} μ := by
  refine NullMeasurableSet.inter (MeasurableSet.const _).nullMeasurableSet ?_
  have e : {y | ∀ z ∈ junk.trace, z ∈ pt '' G y} = {y | ∀ t : ℝ, t ∈ Icc (0:ℝ) 1 →
      junk.run t ≠ OnePoint.infty ∧ value (junk.run t) ∈ G y} := by
    ext y
    constructor
    · intro h t ht
      obtain ⟨z, hz, e⟩ := h _ ⟨t, ht, rfl⟩
      rw [← e]
      exact ⟨pt_ne z, hz⟩
    · rintro h _ ⟨t, ht, rfl⟩
      exact ⟨_, (h t ht).2, pt_value (h t ht).1⟩
  show NullMeasurableSet {y | ∀ z ∈ junk.trace, z ∈ pt '' G y} μ
  rw [e]
  refine nm_forall μ ?_
  have hr : Measurable fun p : Y × ℝ => junk.run p.2 :=
    measurable_run.comp ((measurable_const (a := junk)).prodMk measurable_snd)
  have hm : MeasurableSet {p : Y × ℝ | p.2 ∈ Icc (0:ℝ) 1 →
      junk.run p.2 ≠ OnePoint.infty ∧ value (junk.run p.2) ∈ G p.1} := by
    have a : MeasurableSet {p : Y × ℝ | p.2 ∈ Icc (0:ℝ) 1} := measurable_snd measurableSet_Icc
    have b : MeasurableSet {p : Y × ℝ | junk.run p.2 ≠ OnePoint.infty} :=
      (hr (measurableSet_singleton _)).compl
    have c : MeasurableSet {p : Y × ℝ | value (junk.run p.2) ∈ G p.1} :=
      (measurable_fst.prodMk (measurable_value.comp hr)) hG.mem
    exact (a.compl.union (b.inter c)).congr (by
      ext p; simp only [mem_union, mem_compl_iff, mem_inter_iff, mem_setOf_eq]; tauto)
  exact hm.compl

theorem nm_ahead {B : Y → Curve} (hB : Measurable B) (c : ℂ) : NullMeasurableSet {y | Ahead (B y) c} μ := by
  refine (nm_junked μ (code_line hB c)).inter ?_
  have hs : Measurable fun p : Y × ℝ => value (B p.1).start := measurable_value.comp
    (measurable_run.comp ((hB.comp measurable_fst).prodMk (measurable_const (a := (0:ℝ)))))
  have hf : Measurable fun p : Y × ℝ => value (B p.1).finish := measurable_value.comp
    (measurable_run.comp ((hB.comp measurable_fst).prodMk (measurable_const (a := (1:ℝ)))))
  have hr : Measurable fun p : Y × ℝ => value ((B p.1).run p.2) := measurable_value.comp
    (measurable_run.comp ((hB.comp measurable_fst).prodMk measurable_snd))
  have he : Measurable fun p : Y × ℝ => ext (B p.1) p.2 := by
    refine Measurable.ite (measurable_snd measurableSet_Iio)
      (hs.add (Complex.measurable_ofReal.comp measurable_snd)) (Measurable.ite (measurable_snd measurableSet_Iic) hr
        (hf.add (Complex.measurable_ofReal.comp (measurable_snd.sub_const 1))))
  have h : MeasurableSet {p : Y × (ℝ × ℝ) | p.2.1 < p.2.2 ∧ pt (ext (B p.1) p.2.1 + c) = junk.start ∧
      pt (ext (B p.1) p.2.2 + c) = junk.finish} := by
    have m1 : Measurable fun p : Y × (ℝ × ℝ) => pt (ext (B p.1) p.2.1 + c) := continuous_pt.measurable.comp
      ((he.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).add_const c)
    have m2 : Measurable fun p : Y × (ℝ × ℝ) => pt (ext (B p.1) p.2.2 + c) := continuous_pt.measurable.comp
      ((he.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))).add_const c)
    exact (measurableSet_lt (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)).inter
      ((measurableSet_eq_fun m1 measurable_const).inter (measurableSet_eq_fun m2 measurable_const))
  have e : {y | ∃ s u : ℝ, s < u ∧ pt (ext (B y) s + c) = junk.start ∧ pt (ext (B y) u + c) = junk.finish} =
      {y | ∃ z : ℝ × ℝ, (y, z) ∈ {p : Y × (ℝ × ℝ) | p.2.1 < p.2.2 ∧ pt (ext (B p.1) p.2.1 + c) = junk.start ∧
        pt (ext (B p.1) p.2.2 + c) = junk.finish}} := by
    ext y; simp
  show NullMeasurableSet {y | ∃ s u : ℝ, s < u ∧ _} μ
  rw [e]
  exact nm_exists μ h

theorem nm_arc {F H : Y → Set ℂ} (hF : Code F) (hH : Code H) : NullMeasurableSet {y | Arc (F y) (H y)} μ := by
  letI : MeasurableSpace C(unitInterval, ℂ) := borel _
  have : BorelSpace C(unitInterval, ℂ) := ⟨rfl⟩
  have hinj : MeasurableSet {γ : C(unitInterval, ℂ) | Function.Injective γ} := by
    have e : {γ : C(unitInterval, ℂ) | Function.Injective γ} = (⋃ n : ℕ,
        {γ : C(unitInterval, ℂ) | ∃ p : {p : unitInterval × unitInterval // 1 / (n + 1 : ℝ) ≤ dist p.1 p.2},
          γ p.1.1 = γ p.1.2})ᶜ := by
      ext γ
      simp only [mem_setOf_eq, mem_compl_iff, mem_iUnion, not_exists]
      constructor
      · rintro h n ⟨p, hp⟩ e
        rw [h e, dist_self] at hp
        have : (0:ℝ) < 1 / (n + 1) := by positivity
        linarith
      · intro h a b hab
        by_contra hne
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (dist_pos.2 hne)
        exact h n ⟨(a, b), hn.le⟩ hab
    rw [e]
    refine (MeasurableSet.iUnion fun n => IsClosed.measurableSet ?_).compl
    have : CompactSpace {p : unitInterval × unitInterval // 1 / (n + 1 : ℝ) ≤ dist p.1 p.2} :=
      isCompact_iff_compactSpace.1 (isClosed_le continuous_const continuous_dist).isCompact
    have hc : IsClosed {q : C(unitInterval, ℂ) ×
        {p : unitInterval × unitInterval // 1 / (n + 1 : ℝ) ≤ dist p.1 p.2} | q.1 q.2.1.1 = q.1 q.2.1.2} :=
      isClosed_eq (continuous_eval.comp (continuous_fst.prodMk (by fun_prop)))
        (continuous_eval.comp (continuous_fst.prodMk (by fun_prop)))
    have e2 : {γ : C(unitInterval, ℂ) | ∃ p : {p : unitInterval × unitInterval // 1 / (n + 1 : ℝ) ≤ dist p.1 p.2},
        γ p.1.1 = γ p.1.2} = Prod.fst '' {q : C(unitInterval, ℂ) ×
        {p : unitInterval × unitInterval // 1 / (n + 1 : ℝ) ≤ dist p.1 p.2} | q.1 q.2.1.1 = q.1 q.2.1.2} := by
      ext γ; simp
    rw [e2]
    exact isClosedMap_fst_of_compactSpace _ hc
  have hin : ∀ G : Y → Set ℂ, Code G →
      MeasurableSet {p : Y × C(unitInterval, ℂ) | ∀ u, p.2 u ∈ G p.1} := by
    intro G hG
    obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense unitInterval
    have e : {p : Y × C(unitInterval, ℂ) | ∀ u, p.2 u ∈ G p.1} =
        ⋂ u ∈ D, (fun p : Y × C(unitInterval, ℂ) => (p.1, p.2 u)) ⁻¹' {q | q.2 ∈ G q.1} := by
      ext p
      simp only [mem_setOf_eq, mem_iInter, mem_preimage]
      refine ⟨fun h u _ => h u, fun h u => ?_⟩
      have hcl : IsClosed (p.2 ⁻¹' G p.1) := (hG.closed p.1).preimage p.2.continuous
      exact hcl.closure_subset_iff.2 (fun v hv => h v hv) (hDd u)
    rw [e]
    refine MeasurableSet.biInter hDc fun u _ => ?_
    exact (measurable_fst.prodMk ((continuous_eval_const u).measurable.comp measurable_snd)) hG.mem
  have e : {y | Arc (F y) (H y)} = {y | ∃ γ, (y, γ) ∈
      (Prod.snd ⁻¹' {γ : C(unitInterval, ℂ) | Function.Injective γ} ∩
        ({p : Y × C(unitInterval, ℂ) | ∀ u, p.2 u ∈ F p.1} ∩ {p | ∀ u, p.2 u ∈ H p.1}))} := by
    ext y
    exact exists_congr fun γ => and_congr_right fun _ => forall_and
  rw [e]
  exact nm_exists μ ((measurable_snd hinj).inter ((hin F hF).inter (hin H hH)))

end Meas

/-! ### The crossing pairs -/

/-- The conditions of `AnnularCut.crossing`: width `m`, start points `q`, lower force point `f`, receiver angle `θ`,
turns `off` and receivers `(lo, hi)`. -/
def Cross (m : ℝ) (q : Bool → ℂ) (f : ℝ) (θ : ℝ → ℝ) (off lo hi : Bool → ℝ) (A : DirectedPair) : Prop :=
  ((∀ s : Bool, let B := if s then A.2 else A.1
      B.Simple ∧ B.start = pt (q s) ∧ B.finish ∈ pt '' {z : ℂ | z.re = m} ∧
        B.trace ⊆ closure (pt '' {z : ℂ | z.re ∈ Ioo 0 m}) ∧ B.firstTime (pt '' {z : ℂ | z.re = m}) = 1 ∧
        ∀ j : ℤ, ∀ e : Bool, pt (deck j (q e)) ∉ B.openTrace) ∧
    Disjoint (A.1.trace \ {A.1.start}) (pt '' (fun y : ℝ => y * Complex.I) '' Icc (f - fullTurn) f) ∧
    (∀ j : ℤ, let C := (line m A.1).translate j
      let D := (line m A.2).translate j
      C.lower D ∧ D.lower ((line m A.1).translate (j + 1)) ∧
        ¬ C.sharedAny D ∧ ¬ D.sharedAny ((line m A.1).translate (j + 1)))) ∧
  A.1.finish ∈ {z ∈ pt '' {z : ℂ | z.re = m} | θ (value z).im - off false ∈ Ioo (lo false) (hi false)} ∧
  A.2.finish ∈ {z ∈ pt '' {z : ℂ | z.re = m} | θ (value z).im - off true ∈ Ioo (lo true) (hi true)}

theorem mem_edge (m : ℝ) (w : Sph) : w ∈ pt '' {z : ℂ | z.re = m} ↔ w ≠ OnePoint.infty ∧ (value w).re = m := by
  constructor
  · rintro ⟨z, hz, rfl⟩; exact ⟨pt_ne z, hz⟩
  · rintro ⟨h, hr⟩; exact ⟨value w, hr, pt_value h⟩

theorem mem_closure_strip (m : ℝ) (w : Sph) : w ∈ closure (pt '' {z : ℂ | z.re ∈ Ioo 0 m}) ↔
    0 < m ∧ (w = OnePoint.infty ∨ (value w).re ∈ Icc 0 m) := by
  have hstrip : {z : ℂ | z.re ∈ Ioo 0 m} = Complex.re ⁻¹' Ioo 0 m := rfl
  rcases le_or_gt m 0 with hm | hm
  · have : {z : ℂ | z.re ∈ Ioo 0 m} = ∅ := by
      ext z
      simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]
      intro h; linarith [h.1, h.2]
    rw [this, image_empty, closure_empty]
    simp [hm.not_gt]
  rw [and_iff_right hm]
  have hcl : closure {z : ℂ | z.re ∈ Ioo 0 m} = Complex.re ⁻¹' Icc 0 m := by
    rw [hstrip, Complex.closure_preimage_re, closure_Ioo hm.ne]
  constructor
  · intro h
    have hsub : IsClosed ({OnePoint.infty} ∪ pt '' (Complex.re ⁻¹' Icc 0 m)) := by
      have e : ({OnePoint.infty} ∪ pt '' (Complex.re ⁻¹' Icc 0 m) : Set Sph)ᶜ =
          pt '' (Complex.re ⁻¹' Icc 0 m)ᶜ := by
        ext v
        induction v using OnePoint.rec with
        | infty =>
          simp only [mem_compl_iff, mem_union, mem_singleton_iff, true_or, not_true, false_iff]
          rintro ⟨z, _, hz⟩; exact pt_ne z hz
        | coe z =>
          have h1 : (z : Sph) ≠ OnePoint.infty := OnePoint.coe_ne_infty z
          have h2 : ∀ S : Set ℂ, (z : Sph) ∈ pt '' S ↔ z ∈ S := fun S => pt_injective.mem_set_image
          simp only [mem_compl_iff, mem_union, mem_singleton_iff, h1, false_or, h2]
      refine isOpen_compl_iff.1 ?_
      rw [e]
      exact OnePoint.isOpenEmbedding_coe.isOpenMap _ (isClosed_Icc.preimage Complex.continuous_re).isOpen_compl
    have : w ∈ {OnePoint.infty} ∪ pt '' (Complex.re ⁻¹' Icc 0 m) := by
      refine closure_minimal ?_ hsub h
      rintro _ ⟨z, hz, rfl⟩
      exact Or.inr ⟨z, Ioo_subset_Icc_self hz, rfl⟩
    rcases this with h | ⟨z, hz, rfl⟩
    · exact Or.inl h
    · exact Or.inr hz
  · have hinf : (OnePoint.infty : Sph) ∈ closure (pt '' {z : ℂ | z.re ∈ Ioo 0 m}) := by
      have ht : Tendsto (fun n : ℕ => pt (((m/2 : ℝ) : ℂ) + (n:ℝ) * Complex.I)) atTop (𝓝 OnePoint.infty) := by
        have h' : Tendsto (fun n : ℕ => ((m/2 : ℝ) : ℂ) + (n:ℝ) * Complex.I) atTop (coclosedCompact ℂ) := by
          rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
          refine tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
          refine le_trans ?_ (Complex.abs_im_le_norm _)
          simp
        exact OnePoint.tendsto_coe_infty.comp h'
      refine mem_closure_of_tendsto ht (Eventually.of_forall fun n => ⟨_, ?_, rfl⟩)
      show (((m/2 : ℝ) : ℂ) + (n:ℝ) * Complex.I).re ∈ Ioo 0 m
      simp [hm]
    rintro (rfl | h)
    · exact hinf
    by_cases hw : w = OnePoint.infty
    · exact hw ▸ hinf
    rw [← pt_value hw]
    refine image_closure_subset_closure_image continuous_pt ⟨_, ?_, rfl⟩
    rw [hcl]; exact h

theorem firstTime_eq_one (B : Curve) (E : Set Sph) :
    B.firstTime E = 1 ↔ ∀ t : ℝ, t ∈ Icc (0:ℝ) 1 → B.run t ∈ E → t = 1 := by
  have hbd : BddBelow (insert 1 {t ∈ unitInterval | B.run t ∈ E}) := by
    refine ⟨0, fun t ht => ?_⟩
    rcases ht with rfl | ht
    · exact zero_le_one
    · exact ht.1.1
  unfold Curve.firstTime
  constructor
  · intro h t ht hE
    have := csInf_le hbd (mem_insert_of_mem _ ⟨ht, hE⟩)
    rw [h] at this
    exact le_antisymm ht.2 this
  · intro h
    refine le_antisymm (csInf_le hbd (mem_insert _ _)) (le_csInf (insert_nonempty _ _) fun t ht => ?_)
    rcases ht with rfl | ⟨ht, hE⟩
    · exact le_rfl
    · exact (h t ht hE).ge

/-- **The crossing pairs are universally measurable**, jointly in Borel data. -/
theorem nm_cross {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {m f : X → ℝ} {q : X → Bool → ℂ}
    {θ : X → ℝ → ℝ} {off lo hi : X → Bool → ℝ} (hm : Measurable m) (hf : Measurable f)
    (hq : ∀ s, Measurable fun x => q x s) (hq0 : ∀ x s, (q x s).re = 0)
    (hθ : Measurable fun p : X × ℝ => θ p.1 p.2) (hoff : ∀ s, Measurable fun x => off x s)
    (hlo : ∀ s, Measurable fun x => lo x s) (hhi : ∀ s, Measurable fun x => hi x s)
    (μ : Measure (X × DirectedPair)) [IsFiniteMeasure μ] :
    NullMeasurableSet {p | Cross (m p.1) (q p.1) (f p.1) (θ p.1) (off p.1) (lo p.1) (hi p.1) p.2} μ := by
  set Y := X × DirectedPair with hY
  set B : Bool → Y → Curve := fun s p => if s then p.2.2 else p.2.1 with hBdef
  have hB : ∀ s, Measurable (B s) := by
    intro s
    cases s
    · exact measurable_fst.comp measurable_snd
    · exact measurable_snd.comp measurable_snd
  have hm' : Measurable fun p : Y => m p.1 := hm.comp measurable_fst
  have hrun : ∀ s, Measurable fun z : Y × ℝ => (B s z.1).run z.2 := fun s =>
    measurable_run.comp (((hB s).comp measurable_fst).prodMk measurable_snd)
  have hend : ∀ s (t : ℝ), Measurable fun p : Y => (B s p).run t := fun s t =>
    measurable_run.comp ((hB s).prodMk (measurable_const (a := t)))
  have hsimple : ∀ s, NullMeasurableSet {p : Y | (B s p).Simple} μ := by
    intro s
    have e : {p : Y | (B s p).Simple} = {p | ∀ z : ℝ × ℝ, z.1 ∈ Icc (0:ℝ) 1 → z.2 ∈ Icc (0:ℝ) 1 →
        (B s p).run z.1 = (B s p).run z.2 → z.1 = z.2} := by
      ext p
      exact ⟨fun h z h1 h2 he => h h1 h2 he, fun h a ha b hb he => h (a, b) ha hb he⟩
    rw [e]
    refine nm_forall μ ?_
    have r1 : Measurable fun z : Y × (ℝ × ℝ) => (B s z.1).run z.2.1 :=
      (hrun s).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    have r2 : Measurable fun z : Y × (ℝ × ℝ) => (B s z.1).run z.2.2 :=
      (hrun s).comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
    have a : MeasurableSet {z : Y × (ℝ × ℝ) | z.2.1 ∈ Icc (0:ℝ) 1} :=
      (measurable_fst.comp measurable_snd) measurableSet_Icc
    have b : MeasurableSet {z : Y × (ℝ × ℝ) | z.2.2 ∈ Icc (0:ℝ) 1} :=
      (measurable_snd.comp measurable_snd) measurableSet_Icc
    have c : MeasurableSet {z : Y × (ℝ × ℝ) | (B s z.1).run z.2.1 = (B s z.1).run z.2.2} :=
      measurableSet_eq_fun r1 r2
    have d : MeasurableSet {z : Y × (ℝ × ℝ) | z.2.1 = z.2.2} :=
      measurableSet_eq_fun (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)
    exact ((a.inter (b.inter c)).diff d).congr (by
      ext z; simp only [mem_diff, mem_inter_iff, mem_setOf_eq, Classical.not_imp, and_assoc] <;> exact Iff.rfl)
  have hstart : ∀ s, MeasurableSet {p : Y | (B s p).start = pt (q p.1 s)} := fun s =>
    measurableSet_eq_fun (hend s 0) (continuous_pt.measurable.comp ((hq s).comp measurable_fst))
  have hfin : ∀ s, MeasurableSet {p : Y | (B s p).finish ∈ pt '' {z : ℂ | z.re = m p.1}} := by
    intro s
    simp only [mem_edge]
    exact ((hend s 1) (measurableSet_singleton _)).compl.inter
      (measurableSet_eq_fun (Complex.measurable_re.comp (measurable_value.comp (hend s 1))) hm')
  have htr : ∀ s, NullMeasurableSet
      {p : Y | (B s p).trace ⊆ closure (pt '' {z : ℂ | z.re ∈ Ioo 0 (m p.1)})} μ := by
    intro s
    have e : {p : Y | (B s p).trace ⊆ closure (pt '' {z : ℂ | z.re ∈ Ioo 0 (m p.1)})} =
        {p | ∀ t : ℝ, t ∈ Icc (0:ℝ) 1 → 0 < m p.1 ∧
          ((B s p).run t = OnePoint.infty ∨ (value ((B s p).run t)).re ∈ Icc 0 (m p.1))} := by
      ext p
      simp only [← mem_closure_strip]
      exact ⟨fun h t ht => h ⟨t, ht, rfl⟩, fun h _ ⟨t, ht, e⟩ => e ▸ h t ht⟩
    rw [e]
    refine nm_forall μ ?_
    have a : MeasurableSet {z : Y × ℝ | z.2 ∈ Icc (0:ℝ) 1} := measurable_snd measurableSet_Icc
    have b : MeasurableSet {z : Y × ℝ | 0 < m z.1.1} :=
      measurableSet_lt measurable_const (hm'.comp measurable_fst)
    have c : MeasurableSet {z : Y × ℝ | (B s z.1).run z.2 = OnePoint.infty} :=
      (hrun s) (measurableSet_singleton _)
    have r : Measurable fun z : Y × ℝ => (value ((B s z.1).run z.2)).re :=
      Complex.measurable_re.comp (measurable_value.comp (hrun s))
    have d : MeasurableSet {z : Y × ℝ | (value ((B s z.1).run z.2)).re ∈ Icc 0 (m z.1.1)} :=
      (measurableSet_le measurable_const r).inter (measurableSet_le r (hm'.comp measurable_fst))
    exact (a.diff (b.inter (c.union d))).congr (by
      ext z; simp only [mem_diff, mem_inter_iff, mem_union, mem_setOf_eq, Classical.not_imp] <;> exact Iff.rfl)
  have hfirst : ∀ s, NullMeasurableSet
      {p : Y | (B s p).firstTime (pt '' {z : ℂ | z.re = m p.1}) = 1} μ := by
    intro s
    simp only [firstTime_eq_one, mem_edge]
    refine nm_forall μ ?_
    have a : MeasurableSet {z : Y × ℝ | z.2 ∈ Icc (0:ℝ) 1} := measurable_snd measurableSet_Icc
    have b : MeasurableSet {z : Y × ℝ | (B s z.1).run z.2 ≠ OnePoint.infty} :=
      ((hrun s) (measurableSet_singleton _)).compl
    have c : MeasurableSet {z : Y × ℝ | (value ((B s z.1).run z.2)).re = m z.1.1} :=
      measurableSet_eq_fun (Complex.measurable_re.comp (measurable_value.comp (hrun s)))
        (hm'.comp measurable_fst)
    have d : MeasurableSet {z : Y × ℝ | z.2 = 1} := measurable_snd (measurableSet_singleton 1)
    exact ((a.inter (b.inter c)).diff d).congr (by
      ext z; simp only [mem_diff, mem_inter_iff, mem_setOf_eq, Classical.not_imp, and_assoc] <;> exact Iff.rfl)
  have hopen : ∀ s (j : ℤ) (e : Bool), NullMeasurableSet {p : Y | pt (deck j (q p.1 e)) ∉ (B s p).openTrace} μ := by
    intro s j e
    have e' : {p : Y | pt (deck j (q p.1 e)) ∉ (B s p).openTrace} =
        {p | ∀ t : ℝ, t ∈ Ioo (0:ℝ) 1 → (B s p).run t ≠ pt (deck j (q p.1 e))} := by
      ext p
      exact ⟨fun h t ht he => h ⟨t, ht, he⟩, fun h ⟨t, ht, he⟩ => h t ht he⟩
    rw [e']
    refine nm_forall μ ?_
    have a : MeasurableSet {z : Y × ℝ | z.2 ∈ Ioo (0:ℝ) 1} := measurable_snd measurableSet_Ioo
    have hd : Measurable fun z : ℂ => deck j z := by unfold deck; fun_prop
    have c : MeasurableSet {z : Y × ℝ | (B s z.1).run z.2 = pt (deck j (q z.1.1 e))} :=
      measurableSet_eq_fun (hrun s) (continuous_pt.measurable.comp (hd.comp
        ((hq e).comp (measurable_fst.comp measurable_fst))))
    exact (a.inter c).congr (by
      ext z; simp only [mem_inter_iff, mem_setOf_eq, Classical.not_imp, not_not] <;> exact Iff.rfl)
  have hdisj : NullMeasurableSet {p : Y | Disjoint (p.2.1.trace \ {p.2.1.start})
      (pt '' (fun y : ℝ => y * Complex.I) '' Icc (f p.1 - fullTurn) (f p.1))} μ := by
    have seg : ∀ (w : Sph) (a b : ℝ), w ∈ pt '' (fun y : ℝ => y * Complex.I) '' Icc a b ↔
        w ≠ OnePoint.infty ∧ (value w).re = 0 ∧ (value w).im ∈ Icc a b := by
      intro w a b
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        exact ⟨pt_ne _, by simp [value_pt], by simpa [value_pt] using hy⟩
      · rintro ⟨h, hr, hi⟩
        refine ⟨value w, ⟨(value w).im, hi, ?_⟩, pt_value h⟩
        apply Complex.ext <;> simp [hr]
    have e : {p : Y | Disjoint (p.2.1.trace \ {p.2.1.start})
        (pt '' (fun y : ℝ => y * Complex.I) '' Icc (f p.1 - fullTurn) (f p.1))} =
        {p | ∀ t : ℝ, t ∈ Icc (0:ℝ) 1 → (B false p).run t ≠ (B false p).run 0 →
          ¬ ((B false p).run t ≠ OnePoint.infty ∧ (value ((B false p).run t)).re = 0 ∧
            (value ((B false p).run t)).im ∈ Icc (f p.1 - fullTurn) (f p.1))} := by
      ext p
      simp only [← seg]
      show Disjoint _ _ ↔ ∀ t : ℝ, _
      rw [disjoint_left]
      exact ⟨fun h t ht hne => h ⟨⟨t, ht, rfl⟩, hne⟩,
        fun h w ⟨⟨t, ht, e⟩, hne⟩ => e ▸ h t ht (e.symm ▸ hne)⟩
    rw [e]
    refine nm_forall μ ?_
    have a : MeasurableSet {z : Y × ℝ | z.2 ∈ Icc (0:ℝ) 1} := measurable_snd measurableSet_Icc
    have b : MeasurableSet {z : Y × ℝ | (B false z.1).run z.2 = (B false z.1).run 0} :=
      measurableSet_eq_fun (hrun false) ((hend false 0).comp measurable_fst)
    have c : MeasurableSet {z : Y × ℝ | (B false z.1).run z.2 = OnePoint.infty} :=
      (hrun false) (measurableSet_singleton _)
    have hv : Measurable fun z : Y × ℝ => value ((B false z.1).run z.2) := measurable_value.comp (hrun false)
    have d : MeasurableSet {z : Y × ℝ | (value ((B false z.1).run z.2)).re = 0} :=
      measurableSet_eq_fun (Complex.measurable_re.comp hv) measurable_const
    have hf' : Measurable fun z : Y × ℝ => f z.1.1 := hf.comp (measurable_fst.comp measurable_fst)
    have g : MeasurableSet {z : Y × ℝ | (value ((B false z.1).run z.2)).im ∈
        Icc (f z.1.1 - fullTurn) (f z.1.1)} :=
      (measurableSet_le (hf'.sub_const _) (Complex.measurable_im.comp hv)).inter
        (measurableSet_le (Complex.measurable_im.comp hv) hf')
    exact ((a.diff b).inter (c.compl.inter (d.inter g))).congr (by
      ext z; simp only [mem_diff, mem_inter_iff, mem_compl_iff, mem_setOf_eq, Classical.not_imp, not_not,
        and_assoc] <;> exact Iff.rfl)
  have hcode : ∀ s (j : ℤ), Code fun p : Y => lineSet (B s p) (fullTurn * j * Complex.I) := fun s j =>
    code_line (hB s) _
  have hrange : ∀ (a : ℝ) (C : Curve) (j : ℤ),
      range ((line a C).translate j).pos = lineSet C (fullTurn * j * Complex.I) := fun _ _ _ => rfl
  have hinf : ∀ s, MeasurableSet {p : Y | (OnePoint.infty : Sph) ∈ (B s p).trace} := fun s =>
    ((hB s).prodMk (measurable_const (a := (OnePoint.infty : Sph)))) IGBlueprint.Lib.N5_3.measurable_tracePoint
  have hshare : ∀ (s t : Bool) (i k : ℤ), NullMeasurableSet {p : Y |
      ((OnePoint.infty : Sph) ∈ (B s p).trace ∧ (OnePoint.infty : Sph) ∈ (B t p).trace) ∨
      ((OnePoint.infty : Sph) ∈ (B s p).trace ∧ Junked (lineSet (B t p) (fullTurn * k * Complex.I))) ∨
      ((OnePoint.infty : Sph) ∈ (B t p).trace ∧ Ahead (B s p) (fullTurn * i * Complex.I)) ∨
      Arc (lineSet (B s p) (fullTurn * i * Complex.I)) (lineSet (B t p) (fullTurn * k * Complex.I))} μ := by
    intro s t i k
    exact ((hinf s).inter (hinf t)).nullMeasurableSet.union
      (((hinf s).nullMeasurableSet.inter (nm_junked μ (hcode t k))).union
      (((hinf t).nullMeasurableSet.inter (nm_ahead μ (hB s) _)).union
      (nm_arc μ (hcode s i) (hcode t k))))
  have hrec : ∀ s, MeasurableSet {p : Y | (B s p).finish ∈
      {z ∈ pt '' {z : ℂ | z.re = m p.1} | θ p.1 (value z).im - off p.1 s ∈ Ioo (lo p.1 s) (hi p.1 s)}} := by
    intro s
    have hv : Measurable fun p : Y => θ p.1 (value (B s p).finish).im - off p.1 s :=
      (hθ.comp (measurable_fst.prodMk (Complex.measurable_im.comp (measurable_value.comp (hend s 1))))).sub
        ((hoff s).comp measurable_fst)
    exact (hfin s).inter ((measurableSet_lt ((hlo s).comp measurable_fst) hv).inter
      (measurableSet_lt hv ((hhi s).comp measurable_fst)))
  have hbasic : ∀ s, NullMeasurableSet {p : Y | (B s p).Simple ∧ (B s p).start = pt (q p.1 s) ∧
      (B s p).finish ∈ pt '' {z : ℂ | z.re = m p.1} ∧
      (B s p).trace ⊆ closure (pt '' {z : ℂ | z.re ∈ Ioo 0 (m p.1)}) ∧
      (B s p).firstTime (pt '' {z : ℂ | z.re = m p.1}) = 1 ∧
      ∀ j : ℤ, ∀ e : Bool, pt (deck j (q p.1 e)) ∉ (B s p).openTrace} μ := by
    intro s
    refine (hsimple s).inter ((hstart s).nullMeasurableSet.inter ((hfin s).nullMeasurableSet.inter
      ((htr s).inter ((hfirst s).inter ?_))))
    exact (NullMeasurableSet.iInter fun j : ℤ => NullMeasurableSet.iInter fun e : Bool => hopen s j e).congr
      (Filter.Eventually.of_forall fun p => propext
        ⟨fun h j e => mem_iInter.1 (mem_iInter.1 h j) e,
          fun h => mem_iInter.2 fun j => mem_iInter.2 fun e => h j e⟩)
  set L : ℤ → Set Y := fun j => {p | LowerSets (lineSet (B false p) (fullTurn * j * Complex.I))
      (lineSet (B true p) (fullTurn * j * Complex.I)) ∧
    LowerSets (lineSet (B true p) (fullTurn * j * Complex.I))
      (lineSet (B false p) (fullTurn * (j + 1 : ℤ) * Complex.I))} with hL
  set S : Bool → Bool → ℤ → ℤ → Set Y := fun s t i k => {p |
      ((OnePoint.infty : Sph) ∈ (B s p).trace ∧ (OnePoint.infty : Sph) ∈ (B t p).trace) ∨
      ((OnePoint.infty : Sph) ∈ (B s p).trace ∧ Junked (lineSet (B t p) (fullTurn * k * Complex.I))) ∨
      ((OnePoint.infty : Sph) ∈ (B t p).trace ∧ Ahead (B s p) (fullTurn * i * Complex.I)) ∨
      Arc (lineSet (B s p) (fullTurn * i * Complex.I)) (lineSet (B t p) (fullTurn * k * Complex.I))} with hS
  set Basic : Set Y := {p | ∀ s : Bool, (B s p).Simple ∧ (B s p).start = pt (q p.1 s) ∧
      (B s p).finish ∈ pt '' {z : ℂ | z.re = m p.1} ∧
      (B s p).trace ⊆ closure (pt '' {z : ℂ | z.re ∈ Ioo 0 (m p.1)}) ∧
      (B s p).firstTime (pt '' {z : ℂ | z.re = m p.1}) = 1 ∧
      ∀ j : ℤ, ∀ e : Bool, pt (deck j (q p.1 e)) ∉ (B s p).openTrace} with hBasic
  set R : Bool → Set Y := fun s => {p | (B s p).finish ∈
      {z ∈ pt '' {z : ℂ | z.re = m p.1} | θ p.1 (value z).im - off p.1 s ∈ Ioo (lo p.1 s) (hi p.1 s)}} with hR
  have good : ∀ p ∈ Basic, ∀ s, Good (m p.1) (B s p) := by
    intro p hp s
    obtain ⟨h1, h2, h3, h4, -, -⟩ := hp s
    rw [mem_edge] at h3
    have h2' : value (B s p).start = q p.1 s := by rw [h2]; rfl
    have hcl : ∀ t ∈ Icc (0:ℝ) 1, 0 < m p.1 ∧ ((B s p).run t = OnePoint.infty ∨
        (value ((B s p).run t)).re ∈ Icc 0 (m p.1)) := fun t ht =>
      (mem_closure_strip _ _).1 (h4 ⟨t, ht, rfl⟩)
    exact ⟨h1, h2 ▸ pt_ne _, h3.1, h2' ▸ hq0 p.1 s, h3.2, (hcl 0 ⟨le_rfl, zero_le_one⟩).1.le,
      fun t ht hne => (hcl t ht).2.resolve_left hne⟩
  have main : {p : Y | Cross (m p.1) (q p.1) (f p.1) (θ p.1) (off p.1) (lo p.1) (hi p.1) p.2} =
      (Basic ∩ ({p | Disjoint (p.2.1.trace \ {p.2.1.start})
          (pt '' (fun y : ℝ => y * Complex.I) '' Icc (f p.1 - fullTurn) (f p.1))} ∩
        ⋂ j : ℤ, L j ∩ ((S false true j j)ᶜ ∩ (S true false j (j + 1))ᶜ))) ∩ (R false ∩ R true) := by
    ext p
    have step : p ∈ Basic → ∀ j : ℤ,
        (((line (m p.1) p.2.1).translate j).lower ((line (m p.1) p.2.2).translate j) ∧
          ((line (m p.1) p.2.2).translate j).lower ((line (m p.1) p.2.1).translate (j + 1)) ∧
          ¬ ((line (m p.1) p.2.1).translate j).sharedAny ((line (m p.1) p.2.2).translate j) ∧
          ¬ ((line (m p.1) p.2.2).translate j).sharedAny ((line (m p.1) p.2.1).translate (j + 1)) ↔
        p ∈ L j ∩ ((S false true j j)ᶜ ∩ (S true false j (j + 1))ᶜ)) := by
      intro hp j
      have g0 : Good (m p.1) p.2.1 := good p hp false
      have g1 : Good (m p.1) p.2.2 := good p hp true
      rw [lower_iff, lower_iff, sharedAny_iff g0 g1, sharedAny_iff g1 g0]
      simp only [hrange]
      exact (and_assoc).symm
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4, h5⟩
      have hb : p ∈ Basic := h1
      exact ⟨⟨hb, h2, mem_iInter.2 fun j => (step hb j).1 (h3 j)⟩, h4, h5⟩
    · rintro ⟨⟨hb, h2, h3⟩, h4, h5⟩
      exact ⟨⟨hb, h2, fun j => (step hb j).2 (mem_iInter.1 h3 j)⟩, h4, h5⟩
  rw [main]
  refine (NullMeasurableSet.inter ?_ (hdisj.inter (NullMeasurableSet.iInter fun j => ?_))).inter
    ((hrec false).nullMeasurableSet.inter (hrec true).nullMeasurableSet)
  · rw [hBasic, setOf_forall]
    exact NullMeasurableSet.iInter hbasic
  · exact ((nm_lower μ (hcode false j) (hcode true j)).inter
      (nm_lower μ (hcode true j) (hcode false (j + 1)))).inter
      ((hshare false true j j).compl.inter (hshare true false j (j + 1)).compl)

end

end IGBlueprint.Lib.N79_1Cross

end File_N79_1CrossMeas

section File_N79_1DiskMap

/-!
The normalized disc chart of the complement of two curves is an analytic condition on the curves.

For curves `a x`, `b x` depending measurably on `x`, let `region x` be the component of `0` in the
complement of their traces.  When the traces reach infinity, the existence of a uniformization of the
disc onto `region x` with `0 ↦ 0` and positive derivative is the projection of a Borel set of pairs
`(x, f)` with `f` a continuous map of the closed disc into the sphere.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N79_1Disk

open MeasureTheory Set Filter TopologicalSpace IGBlueprint IGBlueprint.Lib.N79_1Cross
open scoped Topology

attribute [local instance] sph_borel IGBlueprint.Lib.CurveBorel.sphMetric
  IGBlueprint.Lib.CurveBorel.sph_secondCountable

noncomputable section

/-- A nonnegative function, continuous on a compact space and measurable in the parameter, vanishes
somewhere for a measurable set of parameters. -/
theorem measurableSet_exists_zero {X K : Type*} [MeasurableSpace X] [PseudoMetricSpace K]
    [CompactSpace K] {g : X → K → ℝ} (hc : ∀ x, Continuous (g x)) (hm : ∀ k, Measurable fun x => g x k)
    (h0 : ∀ x k, 0 ≤ g x k) : MeasurableSet {x | ∃ k, g x k = 0} := by
  cases isEmpty_or_nonempty K
  · have : {x : X | ∃ k : K, g x k = 0} = ∅ := by
      ext x
      simp
    rw [this]
    exact MeasurableSet.empty
  have e : {x | ∃ k, g x k = 0} = ⋂ n : ℕ, ⋃ i : ℕ, {x | g x (denseSeq K i) < 1 / (n + 1)} := by
    ext x
    simp only [mem_iInter, mem_iUnion]
    constructor
    · rintro ⟨k, hk⟩ n
      have ho : IsOpen {k | g x k < 1 / (n + 1)} := isOpen_lt (hc x) continuous_const
      obtain ⟨i, hi⟩ := (denseRange_denseSeq K).exists_mem_open ho
        ⟨k, by show g x k < 1 / (n + 1); rw [hk]; positivity⟩
      exact ⟨i, hi⟩
    · intro h
      choose i hi using h
      obtain ⟨k, -, φ, hφ, ht⟩ := isCompact_univ.tendsto_subseq (x := fun n => denseSeq K (i n))
        fun _ => mem_univ _
      refine ⟨k, ?_⟩
      have h1 : Tendsto (fun n => g x (denseSeq K (i (φ n)))) atTop (𝓝 (g x k)) :=
        ((hc x).tendsto k).comp ht
      have h2 : Tendsto (fun n => g x (denseSeq K (i (φ n)))) atTop (𝓝 0) := by
        refine squeeze_zero (fun n => h0 _ _) (fun n => (hi (φ n)).le) ?_
        exact tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
      exact tendsto_nhds_unique h1 h2
  rw [e]
  exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun i =>
    measurableSet_lt (hm _) measurable_const

/-! ### The maps -/

abbrev Ball := Metric.closedBall (0 : ℂ) 1
abbrev Maps := C(Ball, Sph)

instance : MeasurableSpace Maps := borel Maps
instance : BorelSpace Maps := ⟨rfl⟩

theorem maps_standard : StandardBorelSpace Maps := by
  have : CompleteSpace Sph := complete_of_compact
  infer_instance

theorem measurable_eval (z : Ball) : Measurable fun f : Maps => f z :=
  (ContinuousEvalConst.continuous_eval_const z).measurable

/-- The point of the closed disc nearest in the radial direction. -/
def clamp (z : ℂ) : Ball :=
  open Classical in
  if h : z ∈ Metric.closedBall (0 : ℂ) 1 then ⟨z, h⟩ else ⟨0, Metric.mem_closedBall_self zero_le_one⟩

theorem clamp_of_mem {z : ℂ} (h : z ∈ Metric.closedBall (0 : ℂ) 1) : (clamp z : ℂ) = z := by
  unfold clamp
  rw [dif_pos h]

/-- The finite value of `f` at `z`. -/
def fval (f : Maps) (z : ℂ) : ℂ := value (f (clamp z))

theorem measurable_fval (z : ℂ) : Measurable fun f : Maps => fval f z :=
  measurable_value.comp (measurable_eval _)

/-- The polynomial with the listed rational coefficients. -/
def poly : List (ℚ × ℚ) → ℂ → ℂ
  | [], _ => 0
  | q :: l, z => ((q.1 : ℝ) + (q.2 : ℝ) * Complex.I) + z * poly l z

theorem continuous_poly : ∀ l, Continuous (poly l)
  | [] => continuous_const
  | q :: l => continuous_const.add (continuous_id.mul (continuous_poly l))

/-! ### The conditions -/

variable {X : Type*} [MeasurableSpace X] (a b : X → Curve)

/-- The traces of the two curves. -/
def cut (x : X) : Set Sph := (a x).trace ∪ (b x).trace

/-- The component of `0` in the complement. -/
def region (x : X) : Set Sph := connectedComponentIn (cut a b x)ᶜ (pt 0)

/-- The finite part of the cut. -/
def flat (x : X) : Set ℂ := pt ⁻¹' cut a b x

/-- A countable dense set of points of a closed disc. -/
def pts (i : Disc) : Set (N79_1Cross.disc i) := Classical.choose (exists_countable_dense (N79_1Cross.disc i))

theorem pts_countable (i : Disc) : (pts i).Countable :=
  (Classical.choose_spec (exists_countable_dense (N79_1Cross.disc i))).1

theorem pts_dense (i : Disc) : Dense (pts i) :=
  (Classical.choose_spec (exists_countable_dense (N79_1Cross.disc i))).2

structure DiskGood (x : X) (f : Maps) : Prop where
  zero : f (clamp 0) = pt 0
  miss : ∀ z : Ball, ‖(z : ℂ)‖ < 1 → f z ∉ cut a b x
  edge : ∀ z : Ball, ‖(z : ℂ)‖ = 1 → f z ∉ region a b x
  inj : ∀ z w : Ball, ‖(z : ℂ)‖ < 1 → ‖(w : ℂ)‖ < 1 → f z = f w → z = w
  holo : ∀ i : Disc, N79_1Cross.disc i ⊆ Metric.ball 0 1 → ∀ m : ℕ, ∃ l : List (ℚ × ℚ),
    ∀ z ∈ pts i, ‖fval f z - poly l z‖ ≤ 1 / (m + 1)
  deriv : ∃ d : ℂ, Tendsto (fun n : ℕ => ((n : ℂ) + 2) * fval f (1 / ((n : ℂ) + 2))) atTop (𝓝 d) ∧
    0 < d.re ∧ d.im = 0

/-! ### Measurability -/

variable {a b}

theorem isClosed_cut (x : X) : IsClosed (cut a b x) :=
  (isCompact_trace _).isClosed.union (isCompact_trace _).isClosed

theorem code_flat (ha : Measurable a) (hb : Measurable b) : Code (flat a b) where
  closed x := (isClosed_cut x).preimage continuous_pt
  mem := by
    have h : ∀ c : X → Curve, Measurable c → MeasurableSet {p : X × ℂ | pt p.2 ∈ (c p.1).trace} :=
      fun c hc => ((hc.comp measurable_fst).prodMk (continuous_pt.measurable.comp measurable_snd))
        IGBlueprint.Lib.N5_3.measurable_tracePoint
    exact (h a ha).union (h b hb)
  miss K hK := by
    have h : ∀ c : X → Curve, Measurable c → MeasurableSet {x | ∃ z ∈ K, pt z ∈ (c x).trace} := by
      intro c hc
      have : CompactSpace K := isCompact_iff_compactSpace.1 hK
      have key := measurableSet_exists_zero (X := X) (K := K × Icc (0:ℝ) 1)
        (g := fun x k => dist (pt (k.1 : ℂ)) ((c x).run (k.2 : ℝ)))
        (fun x => (continuous_pt.comp (continuous_subtype_val.comp continuous_fst)).dist
          ((continuous_run (c x)).comp (continuous_subtype_val.comp continuous_snd)))
        (fun k => (measurable_const.dist (measurable_run.comp (hc.prodMk (measurable_const
          (a := (k.2 : ℝ))))))) (fun _ _ => dist_nonneg)
      have e : {x | ∃ z ∈ K, pt z ∈ (c x).trace} =
          {x | ∃ k : K × Icc (0:ℝ) 1, dist (pt (k.1 : ℂ)) ((c x).run (k.2 : ℝ)) = 0} := by
        ext x
        constructor
        · rintro ⟨z, hz, t, ht, e⟩
          exact ⟨(⟨z, hz⟩, ⟨t, ht⟩), dist_eq_zero.2 e.symm⟩
        · rintro ⟨⟨z, t⟩, h⟩
          exact ⟨z, z.2, t, t.2, (dist_eq_zero.1 h).symm⟩
      rw [e]
      exact key
    have e : {x | Disjoint K (flat a b x)} =
        ({x | ∃ z ∈ K, pt z ∈ (a x).trace} ∪ {x | ∃ z ∈ K, pt z ∈ (b x).trace})ᶜ := by
      ext x
      simp only [mem_compl_iff, mem_union, not_or]
      constructor
      · intro hd
        exact ⟨fun ⟨z, hz, h⟩ => disjoint_left.1 hd hz (Or.inl h),
          fun ⟨z, hz, h⟩ => disjoint_left.1 hd hz (Or.inr h)⟩
      · rintro ⟨h1, h2⟩
        refine disjoint_left.2 fun z hz h => ?_
        rcases h with h | h
        exacts [h1 ⟨z, hz, h⟩, h2 ⟨z, hz, h⟩]
    rw [e]
    exact ((h a ha).union (h b hb)).compl

/-- When the cut reaches infinity, the region lies in the plane. -/
theorem region_eq {x : X} (hp : pole ∈ cut a b x) :
    region a b x = pt '' connectedComponentIn (flat a b x)ᶜ 0 := by
  have hind : Topology.IsInducing pt := OnePoint.isOpenEmbedding_coe.isInducing
  have hsub : (cut a b x)ᶜ ⊆ range pt := by
    intro w hw
    rcases eq_or_ne w OnePoint.infty with h | h
    · exact absurd (h ▸ hp) hw
    · exact ⟨value w, pt_value h⟩
  by_cases h0 : pt 0 ∈ cut a b x
  · rw [region, connectedComponentIn_eq_empty (not_not_intro h0),
      connectedComponentIn_eq_empty (F := (flat a b x)ᶜ) (not_not_intro h0), image_empty]
  apply Subset.antisymm
  · have hC : region a b x ⊆ (cut a b x)ᶜ := connectedComponentIn_subset _ _
    have himg : pt '' (pt ⁻¹' region a b x) = region a b x :=
      image_preimage_eq_of_subset (hC.trans hsub)
    have hpre : IsPreconnected (pt ⁻¹' region a b x) := by
      rw [← hind.isPreconnected_image, himg]
      exact isPreconnected_connectedComponentIn
    rw [← himg]
    exact image_mono (hpre.subset_connectedComponentIn (mem_connectedComponentIn h0)
      fun z hz => hC hz)
  · refine (isPreconnected_connectedComponentIn.image pt continuous_pt.continuousOn
      ).subset_connectedComponentIn ⟨0, mem_connectedComponentIn h0, rfl⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    exact connectedComponentIn_subset (flat a b x)ᶜ 0 hz

theorem isOpen_region {x : X} (hp : pole ∈ cut a b x) : IsOpen (region a b x) := by
  rw [region_eq hp]
  exact OnePoint.isOpenEmbedding_coe.isOpenMap _
    (((isClosed_cut x).preimage continuous_pt).isOpen_compl.connectedComponentIn)

theorem measurableSet_good (ha : Measurable a) (hb : Measurable b) :
    MeasurableSet {p : X × Maps | pole ∈ cut a b p.1 ∧ DiskGood a b p.1 p.2} := by
  have hev : ∀ z : Ball, Measurable fun p : X × Maps => p.2 z := fun z =>
    (measurable_eval z).comp measurable_snd
  have htrace : ∀ c : X → Curve, Measurable c → MeasurableSet {x | pole ∈ (c x).trace} := fun c hc =>
    (hc.prodMk (measurable_const (a := pole))) IGBlueprint.Lib.N5_3.measurable_tracePoint
  have hpole : MeasurableSet {p : X × Maps | pole ∈ cut a b p.1} :=
    measurable_fst ((htrace a ha).union (htrace b hb))
  have h0 : MeasurableSet {p : X × Maps | p.2 (clamp 0) = pt 0} :=
    hev _ (measurableSet_singleton _)
  have hmiss : MeasurableSet {p : X × Maps | ∀ z : Ball, ‖(z : ℂ)‖ < 1 → p.2 z ∉ cut a b p.1} := by
    have h : ∀ c : X → Curve, Measurable c → ∀ n : ℕ, MeasurableSet {p : X × Maps |
        ∃ k : Metric.closedBall (0:ℂ) (1 - 1 / (n + 1)) × Icc (0:ℝ) 1,
          dist (p.2 (clamp k.1)) ((c p.1).run (k.2 : ℝ)) = 0} := by
      intro c hc n
      have hsub : ∀ z : Metric.closedBall (0:ℂ) (1 - 1 / (n + 1)), (z : ℂ) ∈ Metric.closedBall (0:ℂ) 1 :=
        fun z => Metric.closedBall_subset_closedBall
          (sub_le_self _ (by positivity)) z.2
      have hcl : Continuous fun z : Metric.closedBall (0:ℂ) (1 - 1 / (n + 1)) => clamp z := by
        have : (fun z : Metric.closedBall (0:ℂ) (1 - 1 / (n + 1)) => clamp z) =
            fun z => ⟨z, hsub z⟩ := funext fun z => Subtype.ext (clamp_of_mem (hsub z))
        rw [this]
        exact continuous_subtype_val.subtype_mk _
      exact measurableSet_exists_zero
        (g := fun (p : X × Maps) (k : Metric.closedBall (0:ℂ) (1 - 1 / (n + 1)) × Icc (0:ℝ) 1) =>
          dist (p.2 (clamp k.1)) ((c p.1).run (k.2 : ℝ)))
        (fun p => (p.2.continuous.comp (hcl.comp continuous_fst)).dist
          ((continuous_run (c p.1)).comp (continuous_subtype_val.comp continuous_snd)))
        (fun k => (hev _).dist (measurable_run.comp ((hc.comp measurable_fst).prodMk
          (measurable_const (a := (k.2 : ℝ)))))) (fun _ _ => dist_nonneg)
    have e : {p : X × Maps | ∀ z : Ball, ‖(z : ℂ)‖ < 1 → p.2 z ∉ cut a b p.1} =
        ⋂ n : ℕ, ({p : X × Maps | ∃ k : Metric.closedBall (0:ℂ) (1 - 1 / (n + 1)) × Icc (0:ℝ) 1,
            dist (p.2 (clamp k.1)) ((a p.1).run (k.2 : ℝ)) = 0}ᶜ ∩
          {p : X × Maps | ∃ k : Metric.closedBall (0:ℂ) (1 - 1 / (n + 1)) × Icc (0:ℝ) 1,
            dist (p.2 (clamp k.1)) ((b p.1).run (k.2 : ℝ)) = 0}ᶜ) := by
      ext p
      simp only [mem_iInter, mem_inter_iff, mem_compl_iff]
      constructor
      · intro h n
        have key : ∀ z : Metric.closedBall (0:ℂ) (1 - 1 / (n + 1)), p.2 (clamp z) ∉ cut a b p.1 := by
          intro z
          have hz : ‖(z : ℂ)‖ ≤ 1 - 1 / (n + 1) := mem_closedBall_zero_iff.1 z.2
          have hn : (0:ℝ) < 1 / (n + 1) := by positivity
          have hm : (z : ℂ) ∈ Metric.closedBall (0:ℂ) 1 := mem_closedBall_zero_iff.2 (by linarith)
          exact h _ (by rw [clamp_of_mem hm]; linarith)
        exact ⟨fun ⟨⟨z, t⟩, he⟩ => key z (Or.inl ⟨t, t.2, (dist_eq_zero.1 he).symm⟩),
          fun ⟨⟨z, t⟩, he⟩ => key z (Or.inr ⟨t, t.2, (dist_eq_zero.1 he).symm⟩)⟩
      · intro h z hz hmem
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hz)
        have hzm : (z : ℂ) ∈ Metric.closedBall (0:ℂ) (1 - 1 / (n + 1)) :=
          mem_closedBall_zero_iff.2 (by linarith)
        have hcz : clamp (z : ℂ) = z := Subtype.ext (clamp_of_mem z.2)
        rcases hmem with ⟨t, ht, he⟩ | ⟨t, ht, he⟩
        · exact (h n).1 ⟨(⟨z, hzm⟩, ⟨t, ht⟩), by rw [dist_eq_zero]; simp only [hcz]; exact he.symm⟩
        · exact (h n).2 ⟨(⟨z, hzm⟩, ⟨t, ht⟩), by rw [dist_eq_zero]; simp only [hcz]; exact he.symm⟩
    rw [e]
    exact MeasurableSet.iInter fun n => (h a ha n).compl.inter (h b hb n).compl
  have hreg : MeasurableSet {q : X × Sph | pole ∈ cut a b q.1 ∧ q.2 ∈ region a b q.1} := by
    have e : {q : X × Sph | pole ∈ cut a b q.1 ∧ q.2 ∈ region a b q.1} =
        Prod.fst ⁻¹' {x | pole ∈ cut a b x} ∩ ((Prod.snd ⁻¹' {OnePoint.infty})ᶜ ∩
          {q : X × Sph | value q.2 ∈ connectedComponentIn (flat a b q.1)ᶜ 0}) := by
      ext ⟨x, w⟩
      simp only [mem_inter_iff, mem_preimage, mem_compl_iff, mem_singleton_iff]
      refine and_congr_right fun hp => ?_
      show w ∈ region a b x ↔ _
      rw [region_eq hp]
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨pt_ne z, hz⟩
      · rintro ⟨hw, h⟩
        exact ⟨value w, h, pt_value hw⟩
    rw [e]
    refine (measurable_fst ((htrace a ha).union (htrace b hb))).inter
      ((measurable_snd (measurableSet_singleton _)).compl.inter ?_)
    exact (measurable_fst.prodMk (measurable_value.comp measurable_snd))
      (measurableSet_component (code_flat ha hb) 0)
  have hedge : MeasurableSet {p : X × Maps | pole ∈ cut a b p.1 ∧
      ∀ z : Ball, ‖(z : ℂ)‖ = 1 → p.2 z ∉ region a b p.1} := by
    have : Nonempty (Metric.sphere (0:ℂ) 1) := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
    set d := denseSeq (Metric.sphere (0:ℂ) 1) with hd
    have e : {p : X × Maps | pole ∈ cut a b p.1 ∧ ∀ z : Ball, ‖(z : ℂ)‖ = 1 → p.2 z ∉ region a b p.1}
        = {p : X × Maps | pole ∈ cut a b p.1} ∩ ⋂ i : ℕ,
          ((fun p : X × Maps => (p.1, p.2 (clamp (d i)))) ⁻¹'
            {q : X × Sph | pole ∈ cut a b q.1 ∧ q.2 ∈ region a b q.1})ᶜ := by
      ext p
      simp only [mem_inter_iff, mem_iInter, mem_compl_iff, mem_preimage]
      refine and_congr_right fun hp => ?_
      have hm : ∀ z : Metric.sphere (0:ℂ) 1, (z : ℂ) ∈ Metric.closedBall (0:ℂ) 1 :=
        fun z => Metric.sphere_subset_closedBall z.2
      constructor
      · intro h i hc
        refine h (clamp (d i)) ?_ hc.2
        rw [clamp_of_mem (hm _)]
        exact mem_sphere_zero_iff_norm.1 (d i).2
      · intro h z hz hc
        have hcl : Continuous fun z : Metric.sphere (0:ℂ) 1 => clamp z := by
          have : (fun z : Metric.sphere (0:ℂ) 1 => clamp z) = fun z => ⟨z, hm z⟩ :=
            funext fun z => Subtype.ext (clamp_of_mem (hm z))
          rw [this]
          exact continuous_subtype_val.subtype_mk _
        have ho : IsOpen {y : Metric.sphere (0:ℂ) 1 | p.2 (clamp y) ∈ region a b p.1} :=
          (isOpen_region hp).preimage (p.2.continuous.comp hcl)
        have hz' : (⟨z, mem_sphere_zero_iff_norm.2 hz⟩ : Metric.sphere (0:ℂ) 1) ∈
            {y : Metric.sphere (0:ℂ) 1 | p.2 (clamp y) ∈ region a b p.1} := by
          show p.2 (clamp (z : ℂ)) ∈ region a b p.1
          rwa [show clamp (z : ℂ) = z from Subtype.ext (clamp_of_mem z.2)]
        obtain ⟨i, hi⟩ := (denseRange_denseSeq (Metric.sphere (0:ℂ) 1)).exists_mem_open ho ⟨_, hz'⟩
        exact h i ⟨hp, hi⟩
    rw [e]
    exact hpole.inter (MeasurableSet.iInter fun i =>
      ((measurable_fst.prodMk (hev _)) hreg).compl)
  have hinj : MeasurableSet {p : X × Maps | ∀ z w : Ball, ‖(z : ℂ)‖ < 1 → ‖(w : ℂ)‖ < 1 →
      p.2 z = p.2 w → z = w} := by
    let K : ℕ → Set (Ball × Ball) := fun n => {q | ‖(q.1 : ℂ)‖ ≤ 1 - 1 / (n + 1) ∧
      ‖(q.2 : ℂ)‖ ≤ 1 - 1 / (n + 1) ∧ 1 / (n + 1) ≤ dist q.1 q.2}
    have hK : ∀ n, CompactSpace (K n) := fun n => by
      refine isCompact_iff_compactSpace.1 (IsClosed.isCompact ?_)
      show IsClosed ({q : Ball × Ball | ‖(q.1 : ℂ)‖ ≤ 1 - 1 / (n + 1)} ∩
        ({q : Ball × Ball | ‖(q.2 : ℂ)‖ ≤ 1 - 1 / (n + 1)} ∩ {q : Ball × Ball | 1 / (n + 1) ≤ dist q.1 q.2}))
      refine (isClosed_le ?_ continuous_const).inter ((isClosed_le ?_ continuous_const).inter
        (isClosed_le continuous_const continuous_dist))
      · exact (continuous_subtype_val.comp continuous_fst).norm
      · exact (continuous_subtype_val.comp continuous_snd).norm
    have h : ∀ n, MeasurableSet {p : X × Maps | ∃ q : K n, dist (p.2 q.1.1) (p.2 q.1.2) = 0} := fun n => by
      have := hK n
      exact measurableSet_exists_zero
        (g := fun (p : X × Maps) (q : K n) => dist (p.2 q.1.1) (p.2 q.1.2))
        (fun p => (p.2.continuous.comp (continuous_fst.comp continuous_subtype_val)).dist
          (p.2.continuous.comp (continuous_snd.comp continuous_subtype_val)))
        (fun q => (hev _).dist (hev _)) (fun _ _ => dist_nonneg)
    have e : {p : X × Maps | ∀ z w : Ball, ‖(z : ℂ)‖ < 1 → ‖(w : ℂ)‖ < 1 → p.2 z = p.2 w → z = w} =
        ⋂ n : ℕ, {p : X × Maps | ∃ q : K n, dist (p.2 q.1.1) (p.2 q.1.2) = 0}ᶜ := by
      ext p
      simp only [mem_iInter, mem_compl_iff]
      constructor
      · rintro h n ⟨⟨⟨z, w⟩, hz, hw, hd⟩, he⟩
        have hn : (0:ℝ) < 1 / (n + 1) := by positivity
        have := h z w (by dsimp only at hz; linarith) (by dsimp only at hw; linarith) (dist_eq_zero.1 he)
        subst this
        dsimp only at hd
        rw [dist_self] at hd
        linarith
      · intro h z w hz hw he
        by_contra hne
        have hpos : 0 < min (min (1 - ‖(z : ℂ)‖) (1 - ‖(w : ℂ)‖)) (dist z w) :=
          lt_min (lt_min (sub_pos.2 hz) (sub_pos.2 hw)) (dist_pos.2 hne)
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
        have h1 := hn.le.trans ((min_le_left _ _).trans (min_le_left _ _))
        have h2 := hn.le.trans ((min_le_left _ _).trans (min_le_right _ _))
        have h3 := hn.le.trans (min_le_right _ _)
        exact h n ⟨⟨(z, w), show _ ∧ _ ∧ _ from ⟨by linarith, by linarith, h3⟩⟩, dist_eq_zero.2 he⟩
    rw [e]
    exact MeasurableSet.iInter fun n => (h n).compl
  have hholo : MeasurableSet {p : X × Maps | ∀ i : Disc, N79_1Cross.disc i ⊆ Metric.ball 0 1 → ∀ m : ℕ,
      ∃ l : List (ℚ × ℚ), ∀ z ∈ pts i, ‖fval p.2 z - poly l z‖ ≤ 1 / (m + 1)} := by
    have h : ∀ (i : Disc) (m : ℕ) (l : List (ℚ × ℚ)),
        MeasurableSet {f : Maps | ∀ z ∈ pts i, ‖fval f z - poly l z‖ ≤ 1 / (m + 1)} := by
      intro i m l
      have e : {f : Maps | ∀ z ∈ pts i, ‖fval f z - poly l z‖ ≤ 1 / (m + 1)} =
          ⋂ z ∈ pts i, {f : Maps | ‖fval f z - poly l z‖ ≤ 1 / (m + 1)} := by
        ext f
        simp only [mem_iInter]
        exact Iff.rfl
      rw [e]
      exact MeasurableSet.biInter (pts_countable i) fun z _ =>
        measurableSet_le ((measurable_fval _).sub_const _).norm measurable_const
    have e : {p : X × Maps | ∀ i : Disc, N79_1Cross.disc i ⊆ Metric.ball 0 1 → ∀ m : ℕ,
        ∃ l : List (ℚ × ℚ), ∀ z ∈ pts i, ‖fval p.2 z - poly l z‖ ≤ 1 / (m + 1)} =
        ⋂ i : Disc, ⋂ _ : N79_1Cross.disc i ⊆ Metric.ball 0 1, ⋂ m : ℕ, ⋃ l : List (ℚ × ℚ),
          Prod.snd ⁻¹' {f : Maps | ∀ z ∈ pts i, ‖fval f z - poly l z‖ ≤ 1 / (m + 1)} := by
      ext p
      simp only [mem_iInter, mem_iUnion, mem_preimage]
      exact Iff.rfl
    rw [e]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun m =>
      MeasurableSet.iUnion fun l => measurable_snd (h i m l)
  have hderiv : MeasurableSet {p : X × Maps | ∃ d : ℂ,
      Tendsto (fun n : ℕ => ((n : ℂ) + 2) * fval p.2 (1 / ((n : ℂ) + 2))) atTop (𝓝 d) ∧
        0 < d.re ∧ d.im = 0} := by
    set h : ℕ → Maps → ℂ := fun n f => ((n : ℂ) + 2) * fval f (1 / ((n : ℂ) + 2)) with hh
    have hm : ∀ n, Measurable (h n) := fun n => (measurable_fval _).const_mul _
    have hex : MeasurableSet {f : Maps | ∃ c, Tendsto (fun n => h n f) atTop (𝓝 c)} :=
      measurableSet_exists_tendsto hm
    have hlim : Measurable fun f : Maps => limUnder atTop fun n => h n f :=
      (MeasureTheory.StronglyMeasurable.limUnder fun n => (hm n).stronglyMeasurable).measurable
    have e : {f : Maps | ∃ d : ℂ, Tendsto (fun n => h n f) atTop (𝓝 d) ∧ 0 < d.re ∧ d.im = 0} =
        {f : Maps | ∃ c, Tendsto (fun n => h n f) atTop (𝓝 c)} ∩
          {f | 0 < (limUnder atTop fun n => h n f).re ∧ (limUnder atTop fun n => h n f).im = 0} := by
      ext f
      constructor
      · rintro ⟨d, hd, h1, h2⟩
        refine ⟨⟨d, hd⟩, ?_⟩
        show 0 < (limUnder atTop fun n => h n f).re ∧ _
        rw [hd.limUnder_eq]
        exact ⟨h1, h2⟩
      · rintro ⟨⟨c, hc⟩, h1⟩
        have h1' : 0 < c.re ∧ c.im = 0 := by
          have := h1
          rw [mem_setOf_eq, hc.limUnder_eq] at this
          exact this
        exact ⟨c, hc, h1'⟩
    have key : MeasurableSet {f : Maps | ∃ d : ℂ, Tendsto (fun n => h n f) atTop (𝓝 d) ∧
        0 < d.re ∧ d.im = 0} := by
      rw [e]
      exact hex.inter ((measurableSet_lt measurable_const (Complex.measurable_re.comp hlim)).inter
        (measurableSet_eq_fun (Complex.measurable_im.comp hlim) measurable_const))
    exact measurable_snd key
  have e : {p : X × Maps | pole ∈ cut a b p.1 ∧ DiskGood a b p.1 p.2} =
      {p : X × Maps | p.2 (clamp 0) = pt 0} ∩
      {p : X × Maps | ∀ z : Ball, ‖(z : ℂ)‖ < 1 → p.2 z ∉ cut a b p.1} ∩
      {p : X × Maps | pole ∈ cut a b p.1 ∧ ∀ z : Ball, ‖(z : ℂ)‖ = 1 → p.2 z ∉ region a b p.1} ∩
      {p : X × Maps | ∀ z w : Ball, ‖(z : ℂ)‖ < 1 → ‖(w : ℂ)‖ < 1 → p.2 z = p.2 w → z = w} ∩
      {p : X × Maps | ∀ i : Disc, N79_1Cross.disc i ⊆ Metric.ball 0 1 → ∀ m : ℕ,
        ∃ l : List (ℚ × ℚ), ∀ z ∈ pts i, ‖fval p.2 z - poly l z‖ ≤ 1 / (m + 1)} ∩
      {p : X × Maps | ∃ d : ℂ,
        Tendsto (fun n : ℕ => ((n : ℂ) + 2) * fval p.2 (1 / ((n : ℂ) + 2))) atTop (𝓝 d) ∧
          0 < d.re ∧ d.im = 0} := by
    ext p
    exact ⟨fun ⟨hp, g⟩ => ⟨⟨⟨⟨⟨g.zero, g.miss⟩, hp, g.edge⟩, g.inj⟩, g.holo⟩, g.deriv⟩,
      fun ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ => ⟨h3.1, ⟨h1, h2, h3.2, h4, h5, h6⟩⟩⟩
  rw [e]
  exact ((((h0.inter hmiss).inter hedge).inter hinj).inter hholo).inter hderiv

end

end IGBlueprint.Lib.N79_1Disk

end File_N79_1DiskMap

section File_N79_1RingCode

/-! The normalized disc chart of two curves and the normalized map of the ring onto the disc without a third curve
are unique, their graph is Borel, and so the values of the ring map on the right edge of the strip depend measurably
on the three curves and the modulus. -/

namespace IGBlueprint.Lib.N79_1RingCode

open MeasureTheory Set Metric Filter TopologicalSpace IGBlueprint IGBlueprint.Lib.N79_1Cross
  IGBlueprint.Lib.N79_1Disk IGBlueprint.Lib.N79_1Ring
open scoped Topology Real

attribute [local instance] sph_borel IGBlueprint.Lib.CurveBorel.sphMetric
  IGBlueprint.Lib.CurveBorel.sph_secondCountable

noncomputable section

variable {X : Type*} [MeasurableSpace X] {a b c : X → Curve} {s : X → ℝ}

/-! ### The disc chart -/

theorem continuousOn_fval {x : X} {f : Maps} (hp : pole ∈ cut a b x) (hf : DiskGood a b x f) :
    ContinuousOn (fval f) (ball 0 1) := by
  intro z hz
  have hzc : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz
  have hfin : f (clamp z) ≠ pole := by
    intro h
    refine hf.miss (clamp z) ?_ (h ▸ hp)
    rw [clamp_of_mem hzc]
    exact mem_ball_zero_iff.1 hz
  have hcl : ContinuousOn clamp (closedBall (0 : ℂ) 1) := by
    rw [continuousOn_iff_continuous_restrict]
    exact continuous_id.congr fun w => (Subtype.ext (clamp_of_mem w.2)).symm
  have hc : ContinuousAt clamp z :=
    hcl.continuousAt (mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall)
  have hv : ContinuousAt value (f (clamp z)) := by
    revert hfin
    induction f (clamp z) using OnePoint.rec with
    | infty => exact fun h => (h rfl).elim
    | coe w =>
      intro _
      rw [OnePoint.continuousAt_coe]
      exact continuous_id.continuousAt
  have h2 : ContinuousAt (fun w => f (clamp w)) z :=
    ContinuousAt.comp (x := z) (g := fun w => f w) (f := clamp) f.continuous.continuousAt hc
  exact (ContinuousAt.comp (x := z) (g := value) (f := fun w => f (clamp w)) hv h2).continuousWithinAt

theorem differentiableOn_fval {x : X} {f : Maps} (hp : pole ∈ cut a b x) (hf : DiskGood a b x f) :
    DifferentiableOn ℂ (fval f) (ball 0 1) := by
  intro z0 hz0
  rw [mem_ball_zero_iff] at hz0
  -- a rational disc around `z0` inside the unit disc
  set e := (1 - ‖z0‖) / 4 with he
  have he0 : 0 < e := by
    have := sub_pos.2 hz0
    positivity
  obtain ⟨q1, hq1a, hq1b⟩ := exists_rat_btwn (show z0.re - e / 2 < z0.re + e / 2 by linarith)
  obtain ⟨q2, hq2a, hq2b⟩ := exists_rat_btwn (show z0.im - e / 2 < z0.im + e / 2 by linarith)
  obtain ⟨ρ, hρa, hρb⟩ := exists_rat_btwn (show e < 2 * e by linarith)
  set i : Disc := ((q1, q2), ρ) with hi
  have hd : dist z0 (centre i) < e := by
    have h1 : |(z0 - centre i).re| < e / 2 := by
      have : (z0 - centre i).re = z0.re - q1 := by simp [centre, hi]
      rw [this, abs_lt]
      constructor <;> linarith
    have h2 : |(z0 - centre i).im| < e / 2 := by
      have : (z0 - centre i).im = z0.im - q2 := by simp [centre, hi]
      rw [this, abs_lt]
      constructor <;> linarith
    rw [dist_eq_norm]
    exact (Complex.norm_le_abs_re_add_abs_im _).trans_lt (by linarith)
  have hsub : N79_1Cross.disc i ⊆ ball 0 1 := by
    intro w hw
    rw [N79_1Cross.disc, mem_closedBall] at hw
    rw [mem_ball_zero_iff]
    have h1 := dist_triangle w (centre i) z0
    rw [dist_comm (centre i)] at h1
    have h2 := norm_le_norm_add_norm_sub' w z0
    rw [← dist_eq_norm] at h2
    have h3 : (i.2 : ℝ) < 2 * e := hρb
    have h4 : 4 * e = 1 - ‖z0‖ := by rw [he]; ring
    linarith
  have hin : inner i ∈ 𝓝 z0 := isOpen_ball.mem_nhds (mem_ball.2 (hd.trans hρa))
  have hid : inner i ⊆ N79_1Cross.disc i := ball_subset_closedBall
  choose l hl using fun m : ℕ => hf.holo i hsub m
  have hbound : ∀ m, ∀ w ∈ N79_1Cross.disc i, ‖fval f w - poly (l m) w‖ ≤ 1 / (m + 1) := by
    intro m w hw
    have hcont : Continuous fun v : N79_1Cross.disc i => ‖fval f v - poly (l m) v‖ :=
      ((((continuousOn_fval hp hf).mono hsub).comp_continuous continuous_subtype_val fun v => v.2).sub
        ((continuous_poly _).comp continuous_subtype_val)).norm
    have hcl : IsClosed {v : N79_1Cross.disc i | ‖fval f v - poly (l m) v‖ ≤ 1 / (m + 1)} :=
      isClosed_le hcont continuous_const
    have : (⟨w, hw⟩ : N79_1Cross.disc i) ∈ closure (pts i) := pts_dense i _
    have hsubp : pts i ⊆ {v : N79_1Cross.disc i | ‖fval f v - poly (l m) v‖ ≤ 1 / (m + 1)} := fun v hv =>
      hl m v hv
    have h2 := closure_minimal hsubp hcl this
    exact h2
  have hu : TendstoUniformlyOn (fun m => poly (l m)) (fval f) atTop (inner i) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    filter_upwards [eventually_ge_atTop N] with m hm w hw
    rw [dist_eq_norm]
    refine (hbound m w (hid hw)).trans_lt (lt_of_le_of_lt ?_ hN)
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
  have hpoly : ∀ l, Differentiable ℂ (poly l) := by
    intro l
    induction l with
    | nil => exact differentiable_const 0
    | cons q l ih => exact (differentiable_const _).add (differentiable_id.mul ih)
  have := hu.tendstoLocallyUniformlyOn.differentiableOn
    (Eventually.of_forall fun m => (hpoly (l m)).differentiableOn) isOpen_ball
  exact (this.differentiableAt hin).differentiableWithinAt

theorem injOn_fval {x : X} {f : Maps} (hp : pole ∈ cut a b x) (hf : DiskGood a b x f) :
    InjOn (fval f) (ball 0 1) := by
  intro z hz w hw h
  have hcz : (clamp z : ℂ) = z := clamp_of_mem (ball_subset_closedBall hz)
  have hcw : (clamp w : ℂ) = w := clamp_of_mem (ball_subset_closedBall hw)
  have hfin : ∀ v : Ball, ‖(v : ℂ)‖ < 1 → f v ≠ pole := fun v hv h => hf.miss v hv (h ▸ hp)
  have h1 : ‖(clamp z : ℂ)‖ < 1 := by rw [hcz]; exact mem_ball_zero_iff.1 hz
  have h2 : ‖(clamp w : ℂ)‖ < 1 := by rw [hcw]; exact mem_ball_zero_iff.1 hw
  have hv : ∀ p q : Sph, p ≠ pole → q ≠ pole → value p = value q → p = q := by
    intro p q hp hq h
    induction p using OnePoint.rec with
    | infty => exact (hp rfl).elim
    | coe p =>
      induction q using OnePoint.rec with
      | infty => exact (hq rfl).elim
      | coe q => exact congrArg _ h
  have := hf.inj _ _ h1 h2 (hv _ _ (hfin _ h1) (hfin _ h2) h)
  rw [← hcz, ← hcw, this]

theorem pt_fval {x : X} {f : Maps} (hp : pole ∈ cut a b x) (hf : DiskGood a b x f) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : pt (fval f z) = f (clamp z) := by
  have hfin : f (clamp z) ≠ pole := by
    intro h
    refine hf.miss (clamp z) ?_ (h ▸ hp)
    rw [clamp_of_mem (ball_subset_closedBall hz)]
    exact mem_ball_zero_iff.1 hz
  unfold fval
  revert hfin
  induction f (clamp z) using OnePoint.rec with
  | infty => exact fun h => (h rfl).elim
  | coe w => exact fun _ => rfl

/-- The chart maps the open disc onto the component of `0`. -/
theorem image_disc {x : X} {f : Maps} (hp : pole ∈ cut a b x) (hf : DiskGood a b x f) :
    pt '' (fval f '' ball 0 1) = region a b x := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hopen : IsOpen (pt '' (fval f '' ball 0 1)) :=
    OnePoint.isOpenEmbedding_coe.isOpenMap _
      (isOpen_image_of_injOn isOpen_ball (differentiableOn_fval hp hf) (injOn_fval hp hf) isOpen_ball
        Subset.rfl)
  have himg : pt '' (fval f '' ball 0 1) = (fun z => f (clamp z)) '' ball 0 1 := by
    rw [image_image]
    exact image_congr fun z hz => pt_fval hp hf hz
  have hconn : IsPreconnected (pt '' (fval f '' ball 0 1)) :=
    (((convex_ball (0 : ℂ) 1).isPreconnected.image _ (continuousOn_fval hp hf)).image _
      continuous_pt.continuousOn)
  have hcut : pt '' (fval f '' ball 0 1) ⊆ (cut a b x)ᶜ := by
    rw [himg]
    rintro _ ⟨z, hz, rfl⟩
    refine hf.miss _ ?_
    rw [clamp_of_mem (ball_subset_closedBall hz)]
    exact mem_ball_zero_iff.1 hz
  have h00 : pt 0 ∈ pt '' (fval f '' ball 0 1) := by
    rw [himg]
    exact ⟨0, h0, hf.zero⟩
  have hsub : pt '' (fval f '' ball 0 1) ⊆ region a b x := hconn.subset_connectedComponentIn h00 hcut
  refine Subset.antisymm hsub ?_
  have hreg : IsPreconnected (region a b x) := isPreconnected_connectedComponentIn
  refine hreg.subset_of_closure_inter_subset hopen ⟨pt 0, hsub h00, h00⟩ ?_
  rintro y ⟨hy, hyr⟩
  have hK : IsCompact (range fun w : Ball => f w) := isCompact_range f.continuous
  have hcl : closure (pt '' (fval f '' ball 0 1)) ⊆ range fun w : Ball => f w := by
    refine closure_minimal ?_ hK.isClosed
    rw [himg]
    rintro _ ⟨z, -, rfl⟩
    exact ⟨_, rfl⟩
  obtain ⟨w, rfl⟩ := hcl hy
  have hw1 : ‖(w : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 w.2
  rcases hw1.lt_or_eq with h | h
  · rw [himg]
    refine ⟨w, mem_ball_zero_iff.2 h, ?_⟩
    exact congrArg f (Subtype.ext (clamp_of_mem w.2))
  · exact absurd hyr (hf.edge w h)

/-- The normalized chart is unique. -/
theorem diskGood_unique {x : X} {f g : Maps} (hp : pole ∈ cut a b x) (hf : DiskGood a b x f)
    (hg : DiskGood a b x g) : f = g := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hz : ∀ h : Maps, DiskGood a b x h → fval h 0 = 0 := by
    intro h hh
    unfold fval
    rw [hh.zero]
    rfl
  have himg : fval f '' ball 0 1 = fval g '' ball 0 1 :=
    (image_injective.2 OnePoint.coe_injective) ((image_disc hp hf).trans (image_disc hp hg).symm)
  have key : ∀ f g : Maps, DiskGood a b x f → DiskGood a b x g → fval f '' ball 0 1 = fval g '' ball 0 1 →
      ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (ball 0 1) ∧ MapsTo h (ball 0 1) (ball 0 1) ∧ h 0 = 0 ∧
        ∀ z ∈ ball (0 : ℂ) 1, fval g (h z) = fval f z := by
    intro f g hf hg himg
    refine ⟨fun z => Function.invFunOn (fval g) (ball 0 1) (fval f z), ?_, ?_, ?_, ?_⟩
    · exact (differentiableOn_invFunOn isOpen_ball (differentiableOn_fval hp hg) (injOn_fval hp hg)).comp
        (differentiableOn_fval hp hf) fun z hz => by
          have := mem_image_of_mem (fval f) hz
          rwa [himg] at this
    · intro z hz
      have h1 := mem_image_of_mem (fval f) hz
      rw [himg] at h1
      exact Function.invFunOn_mem h1
    · show Function.invFunOn (fval g) (ball 0 1) (fval f 0) = 0
      have h1 := (injOn_fval hp hg).leftInvOn_invFunOn h0
      rw [hz g hg] at h1
      rwa [hz f hf]
    · intro z hz
      have h1 := mem_image_of_mem (fval f) hz
      rw [himg] at h1
      exact Function.invFunOn_eq h1
  obtain ⟨h, hhd, hhm, hh0, hhe⟩ := key f g hf hg himg
  obtain ⟨k, hkd, hkm, hk0, hke⟩ := key g f hg hf himg.symm
  have hkh : ∀ z ∈ ball (0 : ℂ) 1, k (h z) = z := fun z hz =>
    injOn_fval hp hf (hkm (hhm hz)) hz (by rw [hke _ (hhm hz), hhe z hz])
  have hle : ∀ (h : ℂ → ℂ), DifferentiableOn ℂ h (ball 0 1) → MapsTo h (ball 0 1) (ball 0 1) → h 0 = 0 →
      ∀ z ∈ ball (0 : ℂ) 1, ‖h z‖ ≤ ‖z‖ := fun h hd hm h0 z hz =>
    Complex.norm_le_norm_of_mapsTo_ball hd (hm.mono_right ball_subset_closedBall) h0 (mem_ball_zero_iff.1 hz)
  have heq : ∀ z ∈ ball (0 : ℂ) 1, ‖h z‖ = ‖z‖ := fun z hz =>
    le_antisymm (hle h hhd hhm hh0 z hz) (by simpa [hkh z hz] using hle k hkd hkm hk0 _ (hhm hz))
  have hq : DifferentiableOn ℂ (dslope h 0) (ball 0 1) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds h0)).2 hhd
  have hslope : ∀ z : ℂ, z ≠ 0 → dslope h 0 z = h z / z := by
    intro z hz
    rw [dslope_of_ne _ hz, slope_def_field, hh0, sub_zero, sub_zero]
  have hq1 : ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → ‖dslope h 0 z‖ = 1 := fun z hz hz0 => by
    rw [hslope z hz0, norm_div, heq z hz, div_self (norm_ne_zero_iff.2 hz0)]
  have hhalf : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    norm_num
  have hhalf0 : (1 / 2 : ℂ) ≠ 0 := by norm_num
  have hmax : ∀ z ∈ ball (0 : ℂ) 1, ‖dslope h 0 z‖ ≤ 1 := by
    intro z hz
    by_cases hz0 : z = 0
    · subst hz0
      rw [dslope_same]
      have := Complex.norm_deriv_le_div_of_mapsTo_ball hhd
        (by rw [hh0]; exact hhm.mono_right ball_subset_closedBall) one_pos
      simpa using this
    · exact (hq1 z hz hz0).le
  have hconst : EqOn (dslope h 0) (Function.const ℂ (dslope h 0 (1 / 2))) (ball 0 1) :=
    Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball hq hhalf
      (fun z hz => by
        simp only [Function.comp, mem_setOf_eq, hq1 _ hhalf hhalf0]
        exact hmax z hz)
  set u := dslope h 0 (1 / 2) with hu
  have hu1 : ‖u‖ = 1 := hq1 _ hhalf hhalf0
  have hu0 : u ≠ 0 := norm_ne_zero_iff.1 (by rw [hu1]; exact one_ne_zero)
  have hhu : ∀ z ∈ ball (0 : ℂ) 1, h z = u * z := by
    intro z hz
    by_cases hz0 : z = 0
    · rw [hz0, hh0, mul_zero]
    have := hconst hz
    rw [hslope z hz0, Function.const_apply] at this
    rwa [div_eq_iff hz0] at this
  -- the derivatives at 0 are positive
  obtain ⟨d, hd, hdre, hdim⟩ := hf.deriv
  obtain ⟨d', hd', hdre', hdim'⟩ := hg.deriv
  have hdq : ∀ (f : Maps), DiskGood a b x f → ∀ v : ℂ, v ≠ 0 →
      Tendsto (fun n : ℕ => ((n : ℂ) + 2) * fval f (v * (1 / ((n : ℂ) + 2)))) atTop
        (𝓝 (v * deriv (fval f) 0)) := by
    intro f hf v hv
    have hD : HasDerivAt (fval f) (deriv (fval f) 0) 0 :=
      ((differentiableOn_fval hp hf).differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt
    have ht : Tendsto (fun n : ℕ => v * (1 / ((n : ℂ) + 2))) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
      · have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℂ) + 2)) atTop (𝓝 0) := by
          refine ((tendsto_add_atTop_iff_nat 1).2 tendsto_one_div_add_atTop_nhds_zero_nat).congr fun n => ?_
          push_cast
          ring_nf
        simpa using h1.const_mul v
      · have : ((n : ℂ) + 2) ≠ 0 := by
          have : ((n + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
          exact_mod_cast this
        exact mul_ne_zero hv (one_div_ne_zero this)
    have := (hD.tendsto_slope.comp ht).const_mul v
    refine this.congr fun n => ?_
    have h2 : ((n : ℂ) + 2) ≠ 0 := by
      have : ((n + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      exact_mod_cast this
    simp only [Function.comp, slope_def_field, hz f hf, sub_zero]
    field_simp
  have hdD : d = deriv (fval f) 0 := by
    have := hdq f hf 1 one_ne_zero
    simp only [one_mul] at this
    exact tendsto_nhds_unique hd this
  have hdD' : d' = deriv (fval g) 0 := by
    have := hdq g hg 1 one_ne_zero
    simp only [one_mul] at this
    exact tendsto_nhds_unique hd' this
  have hdd : d = u * d' := by
    rw [hdD']
    refine tendsto_nhds_unique hd ((hdq g hg u hu0).congr fun n => ?_)
    have hm : (1 / ((n : ℂ) + 2)) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_div, norm_one]
      have : ‖(n : ℂ) + 2‖ = (n : ℝ) + 2 := by
        have h : (n : ℂ) + 2 = ((n + 2 : ℕ) : ℂ) := by push_cast; ring
        rw [h, Complex.norm_natCast]
        push_cast
        ring
      rw [this, div_lt_one (by positivity)]
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    rw [← hhu _ hm, hhe _ hm]
  have hu_eq : u = 1 := by
    have hdr : d = (d.re : ℂ) := Complex.ext (by simp) (by simp [hdim])
    have hdr' : d' = (d'.re : ℂ) := Complex.ext (by simp) (by simp [hdim'])
    have hnorm : d.re = d'.re := by
      have := congrArg norm hdd
      rw [norm_mul, hu1, one_mul, hdr, hdr', Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hdre.le, Real.norm_of_nonneg hdre'.le] at this
      exact this
    have hd0 : d' ≠ 0 := fun h => by rw [h] at hdre'; simp at hdre'
    have : d = d' := by rw [hdr, hdr', hnorm]
    rw [this] at hdd
    exact mul_right_cancel₀ hd0 (by rw [one_mul]; exact hdd.symm)
  have hball : ∀ z ∈ ball (0 : ℂ) 1, f (clamp z) = g (clamp z) := by
    intro z hz
    have : fval f z = fval g z := by rw [← hhe z hz, hhu z hz, hu_eq, one_mul]
    rw [← pt_fval hp hf hz, ← pt_fval hp hg hz, this]
  have hdense : Dense {w : Ball | ‖(w : ℂ)‖ < 1} := by
    rw [Metric.dense_iff]
    intro w r hr
    have hw : ‖(w : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 w.2
    set t := min (r / 2) (1 / 2) with ht
    have ht0 : 0 < t := lt_min (half_pos hr) (by norm_num)
    have ht1 : t ≤ r / 2 := min_le_left _ _
    have ht2 : t ≤ 1 / 2 := min_le_right _ _
    have hn : ‖((1 - t : ℝ) : ℂ) * (w : ℂ)‖ = (1 - t) * ‖(w : ℂ)‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have hlt : ‖((1 - t : ℝ) : ℂ) * (w : ℂ)‖ < 1 := by
      rw [hn]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (by linarith) hw) (by linarith)
    refine ⟨⟨((1 - t : ℝ) : ℂ) * (w : ℂ), mem_closedBall_zero_iff.2 hlt.le⟩, ?_, hlt⟩
    rw [mem_ball, Subtype.dist_eq, dist_eq_norm]
    have : ((1 - t : ℝ) : ℂ) * (w : ℂ) - w = -((t : ℂ) * w) := by push_cast; ring
    rw [this, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le]
    exact lt_of_le_of_lt (mul_le_of_le_one_right ht0.le hw) (by linarith)
  refine ContinuousMap.ext fun w => ?_
  have := Continuous.ext_on hdense f.continuous g.continuous (fun w hw => by
    have h := hball w (mem_ball_zero_iff.2 hw)
    have e : clamp (w : ℂ) = w := Subtype.ext (clamp_of_mem w.2)
    rwa [e] at h)
  exact congrFun this w

/-! ### The code of the ring map -/

/-- The ring of modulus `s` in the coordinates `(−log|z| / s, z / |z|)`. -/
abbrev Dom := Ioo (0 : ℝ) 1 × Circle
abbrev Code := C(Dom, ℂ)

instance : MeasurableSpace Code := borel Code
instance : BorelSpace Code := ⟨rfl⟩

instance : LocallyCompactSpace (Ioo (0 : ℝ) 1) := isOpen_Ioo.locallyCompactSpace

theorem code_standard : StandardBorelSpace Code := by
  infer_instance

def proj (u : ℝ) : Ioo (0 : ℝ) 1 :=
  open Classical in
  if h : u ∈ Ioo (0 : ℝ) 1 then ⟨u, h⟩ else ⟨1 / 2, by norm_num, by norm_num⟩

theorem proj_of_mem {u : ℝ} (h : u ∈ Ioo (0 : ℝ) 1) : (proj u : ℝ) = u := by
  unfold proj
  rw [dif_pos h]

/-- The point of the code domain of a point of the ring of modulus `s`. -/
def place (s : ℝ) (z : ℂ) : Dom := (proj (-Real.log ‖z‖ / s), Circle.exp z.arg)

def kfun (κ : Code) (s : ℝ) (z : ℂ) : ℂ := κ (place s z)

/-- The function on the strip. -/
def sfun (κ : Code) (s : ℝ) (w : ℂ) : ℂ := κ (proj (1 - w.re / s), Circle.exp w.im)

theorem circle_arg {z : ℂ} (hz : z ≠ 0) : ((Circle.exp z.arg : Circle) : ℂ) = z / ‖z‖ := by
  rw [eq_div_iff (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)), Circle.coe_exp, mul_comm]
  exact Complex.norm_mul_exp_arg_mul_I z

theorem mem_ann_iff {s : ℝ} (hs : 0 < s) {z : ℂ} :
    z ∈ ann (Real.exp (-s)) ↔ z ≠ 0 ∧ -Real.log ‖z‖ / s ∈ Ioo (0 : ℝ) 1 := by
  have key : z ≠ 0 → (z ∈ ann (Real.exp (-s)) ↔ -Real.log ‖z‖ / s ∈ Ioo (0 : ℝ) 1) := by
    intro hz
    have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
    have h1 : Real.exp (-s) < ‖z‖ ↔ -s < Real.log ‖z‖ := (Real.lt_log_iff_exp_lt hn).symm
    have h2 : ‖z‖ < 1 ↔ Real.log ‖z‖ < 0 := (Real.log_neg_iff hn).symm
    show _ ∧ _ ↔ _ ∧ _
    rw [h1, h2, lt_div_iff₀ hs, zero_mul, div_lt_one hs]
    constructor <;> rintro ⟨h3, h4⟩ <;> constructor <;> linarith
  constructor
  · intro h
    have hz : z ≠ 0 := fun h0 => by
      have := h.1
      rw [h0, norm_zero] at this
      exact absurd this (not_lt.2 (Real.exp_pos _).le)
    exact ⟨hz, (key hz).1 h⟩
  · rintro ⟨hz, h⟩
    exact (key hz).2 h

theorem ne_zero_of_mem_ann {s : ℝ} (hs : 0 < s) {z : ℂ} (h : z ∈ ann (Real.exp (-s))) : z ≠ 0 :=
  ((mem_ann_iff hs).1 h).1

/-- The point of the ring with a given code point. -/
def unplace (s : ℝ) (p : Dom) : ℂ := (Real.exp (-s * p.1) : ℂ) * (p.2 : ℂ)

theorem norm_unplace (s : ℝ) (p : Dom) : ‖unplace s p‖ = Real.exp (-s * p.1) := by
  rw [unplace, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_of_nonneg (Real.exp_pos _).le]

theorem unplace_spec {s : ℝ} (hs : 0 < s) (p : Dom) :
    unplace s p ∈ ann (Real.exp (-s)) ∧ place s (unplace s p) = p := by
  have h1 := p.1.2.1
  have h2 := p.1.2.2
  have hlog : -Real.log ‖unplace s p‖ / s = p.1 := by
    rw [norm_unplace, Real.log_exp]
    field_simp
  have hne : unplace s p ≠ 0 := norm_pos_iff.1 (by rw [norm_unplace]; exact Real.exp_pos _)
  refine ⟨(mem_ann_iff hs).2 ⟨hne, by rw [hlog]; exact p.1.2⟩, Prod.ext ?_ ?_⟩
  · apply Subtype.ext
    show (proj (-Real.log ‖unplace s p‖ / s) : ℝ) = p.1
    rw [hlog, proj_of_mem p.1.2]
  · apply Subtype.ext
    show ((Circle.exp (unplace s p).arg : Circle) : ℂ) = p.2
    rw [circle_arg hne, norm_unplace]
    exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne')

theorem unplace_place {s : ℝ} (hs : 0 < s) {z : ℂ} (hz : z ∈ ann (Real.exp (-s))) :
    unplace s (place s z) = z := by
  obtain ⟨h0, h⟩ := (mem_ann_iff hs).1 hz
  have hn : 0 < ‖z‖ := norm_pos_iff.2 h0
  have h1 : (place s z).1.1 = -Real.log ‖z‖ / s := proj_of_mem h
  have h2 : ((place s z).2 : ℂ) = z / ‖z‖ := circle_arg h0
  unfold unplace
  rw [h1, h2]
  have : -s * (-Real.log ‖z‖ / s) = Real.log ‖z‖ := by field_simp
  rw [this, Real.exp_log hn]
  exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hn.ne')

theorem sfun_eq {κ : Code} {s : ℝ} (hs : 0 < s) (w : ℂ) : sfun κ s w = kfun κ s (Complex.exp (w - s)) := by
  have h1 : -Real.log ‖Complex.exp (w - s)‖ / s = 1 - w.re / s := by
    rw [Complex.norm_exp, Real.log_exp, Complex.sub_re, Complex.ofReal_re]
    field_simp
    ring
  have h2 : Circle.exp (Complex.exp (w - s)).arg = Circle.exp w.im := by
    apply Subtype.ext
    rw [circle_arg (Complex.exp_ne_zero _), Circle.coe_exp, eq_comm, eq_div_iff
      (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (Complex.exp_ne_zero _))), Complex.norm_exp,
      Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    refine Complex.ext ?_ ?_ <;> simp
  unfold sfun kfun place
  rw [h1, h2]

/-- The place of a point of the ring is continuous in the modulus and the point. -/
theorem continuousAt_place {s : ℝ} (hs : 0 < s) {z : ℂ} (hz : z ∈ ann (Real.exp (-s))) :
    ContinuousAt (fun q : ℝ × ℂ => place q.1 q.2) (s, z) := by
  obtain ⟨h0, h⟩ := (mem_ann_iff hs).1 hz
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 h0
  have hu : ContinuousAt (fun q : ℝ × ℂ => -Real.log ‖q.2‖ / q.1) (s, z) :=
    ((continuousAt_snd.norm.log hn).neg).div continuousAt_fst hs.ne'
  have hev : ∀ᶠ q : ℝ × ℂ in 𝓝 (s, z), -Real.log ‖q.2‖ / q.1 ∈ Ioo (0 : ℝ) 1 ∧ q.2 ≠ 0 :=
    (hu.eventually (isOpen_Ioo.mem_nhds h)).and (continuousAt_snd.eventually_ne h0)
  refine ContinuousAt.prodMk ?_ ?_
  · rw [Topology.IsInducing.subtypeVal.continuousAt_iff]
    refine hu.congr (hev.mono fun q hq => ?_)
    exact (proj_of_mem hq.1).symm
  · refine Topology.IsInducing.subtypeVal.continuousAt_iff.2 ?_
    have : ContinuousAt (fun q : ℝ × ℂ => q.2 / (‖q.2‖ : ℂ)) (s, z) :=
      continuousAt_snd.div (Complex.continuous_ofReal.continuousAt.comp continuousAt_snd.norm)
        (Complex.ofReal_ne_zero.2 hn)
    refine this.congr (hev.mono fun q hq => ?_)
    exact (circle_arg hq.2).symm

/-- The codes of holomorphic functions form a closed set. -/
theorem measurableSet_holo :
    MeasurableSet {q : ℝ × Code | 0 < q.1 ∧ DifferentiableOn ℂ (kfun q.2 q.1) (ann (Real.exp (-q.1)))} := by
  set T : Set (Ioi (0 : ℝ) × Code) := {q | DifferentiableOn ℂ (kfun q.2 q.1) (ann (Real.exp (-(q.1 : ℝ))))}
    with hT
  have hclosed : IsClosed T := by
    refine IsSeqClosed.isClosed fun q q0 hq hlim => ?_
    have hs0 : (0 : ℝ) < q0.1 := q0.1.2
    have hs : Tendsto (fun n => ((q n).1 : ℝ)) atTop (𝓝 q0.1) :=
      (continuous_subtype_val.tendsto _).comp ((continuous_fst.tendsto _).comp hlim)
    have hκ : Tendsto (fun n => (q n).2) atTop (𝓝 q0.2) := (continuous_snd.tendsto _).comp hlim
    intro z0 hz0
    -- a closed disc around `z0` in all the rings
    obtain ⟨r, hr, hrb⟩ := Metric.isOpen_iff.1 (isOpen_ann (Real.exp (-(q0.1 : ℝ)))) z0 hz0
    set W := ball z0 (r / 2) with hW
    have hWsub : W ⊆ ann (Real.exp (-(q0.1 : ℝ))) := (ball_subset_ball (by linarith)).trans hrb
    have hev : ∀ᶠ n in atTop, W ⊆ ann (Real.exp (-((q n).1 : ℝ))) := by
      have hC : closedBall z0 (r / 2) ⊆ ann (Real.exp (-(q0.1 : ℝ))) :=
        (closedBall_subset_ball (by linarith)).trans hrb
      have hne : (closedBall z0 (r / 2)).Nonempty := ⟨z0, mem_closedBall_self (by linarith)⟩
      obtain ⟨m, hm, hmin⟩ := (isCompact_closedBall z0 (r / 2)).exists_isMinOn hne continuous_norm.continuousOn
      have h1 : ∀ᶠ n in atTop, Real.exp (-((q n).1 : ℝ)) < ‖m‖ :=
        ((Real.continuous_exp.tendsto _).comp hs.neg).eventually (gt_mem_nhds (hC hm).1)
      refine h1.mono fun n hn w hw => ?_
      have hw' := ball_subset_closedBall hw
      exact ⟨hn.trans_le (hmin hw'), (hC hw').2⟩
    have hunif : TendstoLocallyUniformlyOn (fun n => kfun (q n).2 (q n).1) (kfun q0.2 q0.1) atTop W := by
      rw [tendstoLocallyUniformlyOn_iff_forall_tendsto]
      intro x hx
      have hxA := hWsub hx
      have hev2 : Continuous fun p : Code × Dom => p.1 p.2 := continuous_eval
      have hG : ContinuousAt (fun p : (ℝ × Code) × ℂ => p.1.2 (place p.1.1 p.2)) (((q0.1 : ℝ), q0.2), x) := by
        have h1 : ContinuousAt (fun p : (ℝ × Code) × ℂ => place p.1.1 p.2) (((q0.1 : ℝ), q0.2), x) :=
          ContinuousAt.comp (x := (((q0.1 : ℝ), q0.2), x)) (g := fun q : ℝ × ℂ => place q.1 q.2)
            (f := fun p : (ℝ × Code) × ℂ => (p.1.1, p.2)) (continuousAt_place hs0 hxA)
            ((continuousAt_fst.fst).prodMk continuousAt_snd)
        exact hev2.continuousAt.comp ((continuousAt_fst.snd).prodMk h1)
      have hA : Tendsto (fun p : ℕ × ℂ => ((((q p.1).1 : ℝ), (q p.1).2), p.2)) (atTop ×ˢ 𝓝[W] x)
          (𝓝 (((q0.1 : ℝ), q0.2), x)) :=
        ((hs.prodMk_nhds hκ).comp tendsto_fst).prodMk_nhds (tendsto_snd.mono_right nhdsWithin_le_nhds)
      have hB : Tendsto (fun p : ℕ × ℂ => (((q0.1 : ℝ), q0.2), p.2)) (atTop ×ˢ 𝓝[W] x)
          (𝓝 (((q0.1 : ℝ), q0.2), x)) :=
        tendsto_const_nhds.prodMk_nhds (tendsto_snd.mono_right nhdsWithin_le_nhds)
      exact ((hG.tendsto.comp hB).prodMk_nhds (hG.tendsto.comp hA)).mono_right (nhds_le_uniformity _)
    have hd : DifferentiableOn ℂ (kfun q0.2 q0.1) W :=
      hunif.differentiableOn (hev.mono fun n hn => (hq n).mono hn) isOpen_ball
    exact (hd.differentiableAt (ball_mem_nhds _ (half_pos hr))).differentiableWithinAt
  have himg : {q : ℝ × Code | 0 < q.1 ∧ DifferentiableOn ℂ (kfun q.2 q.1) (ann (Real.exp (-q.1)))}
      = (fun q : Ioi (0 : ℝ) × Code => ((q.1 : ℝ), q.2)) '' T := by
    ext q
    constructor
    · rintro ⟨h0, h⟩
      exact ⟨(⟨q.1, h0⟩, q.2), h, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p.1.2, hp⟩
  rw [himg]
  exact (((MeasurableEmbedding.subtype_coe measurableSet_Ioi).prodMap MeasurableEmbedding.id).measurableSet_image).2
    hclosed.measurableSet

/-! ### The conditions on the ring map -/

/-- The closest point of the closed disc. -/
def ret (z : ℂ) : Ball :=
  ⟨z / (max 1 ‖z‖ : ℝ), by
    rw [mem_closedBall_zero_iff, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (zero_le_one.trans (le_max_left _ _)),
      div_le_one (lt_of_lt_of_le one_pos (le_max_left _ _))]
    exact le_max_right _ _⟩

theorem continuous_ret : Continuous ret := by
  refine Continuous.subtype_mk (continuous_id.div ?_ fun z => ?_) _
  · exact Complex.continuous_ofReal.comp (continuous_const.max continuous_norm)
  · exact Complex.ofReal_ne_zero.2 (lt_of_lt_of_le one_pos (le_max_left _ _)).ne'

theorem ret_of_mem {z : ℂ} (h : ‖z‖ ≤ 1) : (ret z : ℂ) = z := by
  show z / (max 1 ‖z‖ : ℝ) = z
  rw [max_eq_left h]
  simp

def dense : Set Dom := Classical.choose (exists_countable_dense Dom)

theorem dense_countable : dense.Countable := (Classical.choose_spec (exists_countable_dense Dom)).1

theorem dense_dense : Dense dense := (Classical.choose_spec (exists_countable_dense Dom)).2

/-- The code of a normalized map of the ring of modulus `s x` onto the region of the chart `f` without the curve
`c x`. -/
structure AnnGood (c : X → Curve) (s : X → ℝ) (x : X) (f : Maps) (κ : Code) : Prop where
  pos : 0 < s x
  apart : ∀ z : Ball, ‖(z : ℂ)‖ = 1 → f z ∉ (c x).trace
  holo : DifferentiableOn ℂ (kfun κ (s x)) (ann (Real.exp (-s x)))
  inj : Function.Injective κ
  maps : ∀ p, ‖κ p‖ < 1 ∧ f (ret (κ p)) ∉ (c x).trace
  outer : ∀ m : ℕ, ∃ n : ℕ, ∀ p ∈ dense, (p.1 : ℝ) < 1 / (n + 2) → 1 - 1 / (m + 1) ≤ ‖κ p‖
  inner : ∀ m : ℕ, ∃ n : ℕ, ∀ p ∈ dense, 1 - 1 / (n + 2) < (p.1 : ℝ) →
    infDist (f (ret (κ p))) (c x).trace ≤ 1 / (m + 1)
  base : ∀ m : ℕ, ∃ n : ℕ, ∀ p ∈ dense, (p.1 : ℝ) < 1 / (n + 2) → ‖(p.2 : ℂ) - 1‖ < 1 / (n + 2) →
    ‖κ p - 1‖ ≤ 1 / (m + 1)
  arc : ∀ j : ℕ, ∃ m n : ℕ, ∀ p ∈ dense, (p.1 : ℝ) < 1 / (n + 2) → 1 / (j + 2) < ‖(p.2 : ℂ) - 1‖ →
    1 / (m + 1) ≤ ‖κ p - 1‖

theorem of_dense {U : Set Dom} (hU : IsOpen U) {T : Set Dom} (hT : IsClosed T) (h : ∀ p ∈ dense, p ∈ U → p ∈ T)
    {p : Dom} (hp : p ∈ U) : p ∈ T :=
  closure_minimal (fun q hq => h q hq.2 hq.1) hT (dense_dense.open_subset_closure_inter hU hp)

theorem trace_compact (d : Curve) : IsCompact d.trace ∧ d.trace.Nonempty := by
  constructor
  · have : d.trace = range d.rep := by
      ext y
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨⟨t, ht⟩, by simp [Curve.run, ht]⟩
      · rintro ⟨t, rfl⟩
        exact ⟨t, t.2, by simp [Curve.run, t.2]⟩
    rw [this]
    exact isCompact_range d.rep.continuous
  · exact ⟨d.run 0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩

/-- The set of disc points which the chart sends to the third curve. -/
def K (c : X → Curve) (x : X) (f : Maps) : Set ℂ := {z | z ∈ closedBall (0 : ℂ) 1 ∧ f (clamp z) ∈ (c x).trace}

theorem K_eq (c : X → Curve) (x : X) (f : Maps) :
    K c x f = Subtype.val '' ((fun w : Ball => f w) ⁻¹' (c x).trace) := by
  have e : ∀ w : Ball, clamp (w : ℂ) = w := fun w => Subtype.ext (clamp_of_mem w.2)
  ext z
  constructor
  · rintro ⟨hz, h⟩
    refine ⟨⟨z, hz⟩, ?_, rfl⟩
    have := e ⟨z, hz⟩
    simp only at this
    rwa [this] at h
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w.2, by rw [e]; exact hw⟩

theorem isCompact_K (c : X → Curve) (x : X) (f : Maps) : IsCompact (K c x f) := by
  rw [K_eq]
  exact (((trace_compact (c x)).1.isClosed.preimage f.continuous).isCompact).image continuous_subtype_val

theorem ringGood {x : X} {f : Maps} {κ : Code} (h : AnnGood c s x f κ) :
    ∃ ρ < 1, (∀ p ∈ K c x f, ‖p‖ ≤ ρ) ∧ RingGood (K c x f) (Real.exp (-s x)) (kfun κ (s x)) := by
  have hs := h.pos
  set r := Real.exp (-s x) with hr
  have hr1 : r < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hKb : ∃ ρ < 1, ∀ p ∈ K c x f, ‖p‖ ≤ ρ := by
    rcases (K c x f).eq_empty_or_nonempty with he | hne
    · exact ⟨0, one_pos, by simp [he]⟩
    obtain ⟨m, hm, hmax⟩ := (isCompact_K c x f).exists_isMaxOn hne continuous_norm.continuousOn
    refine ⟨‖m‖, lt_of_le_of_ne (mem_closedBall_zero_iff.1 hm.1) fun h1 => ?_, fun p hp => hmax hp⟩
    refine h.apart (clamp m) ?_ hm.2
    rw [clamp_of_mem hm.1]
    exact h1
  obtain ⟨ρ, hρ, hKρ⟩ := hKb
  refine ⟨ρ, hρ, hKρ, ?_⟩
  have hplace : ∀ z ∈ ann r, place (s x) z = (proj (-Real.log ‖z‖ / s x), Circle.exp z.arg) := fun _ _ => rfl
  have hu : ∀ z ∈ ann r, ((place (s x) z).1 : ℝ) = -Real.log ‖z‖ / s x := fun z hz =>
    proj_of_mem ((mem_ann_iff hs).1 hz).2
  -- near the outer edge the first coordinate is small
  have hsmall : ∀ t : ℝ, 0 < t → ∀ z ∈ ann r, Real.exp (-(s x * t)) < ‖z‖ → ((place (s x) z).1 : ℝ) < t := by
    intro t ht z hz h1
    have hz0 := norm_pos_iff.2 (ne_zero_of_mem_ann hs hz)
    have := (Real.lt_log_iff_exp_lt hz0).2 h1
    rw [hu z hz, div_lt_iff₀ hs, mul_comm t]
    linarith
  have hδ : ∀ t : ℝ, 0 < t → 0 < 1 - Real.exp (-(s x * t)) := fun t ht =>
    sub_pos.2 (Real.exp_lt_one_iff.2 (by have := mul_pos hs ht; linarith))
  have hcirc : ∀ z0 : ℂ, z0 ≠ 0 → ‖z0‖ = 1 →
      Tendsto (fun z => ((Circle.exp z.arg : Circle) : ℂ)) (𝓝 z0) (𝓝 z0) := by
    intro z0 h0 h1
    have hc : ContinuousAt (fun z : ℂ => z / (‖z‖ : ℂ)) z0 :=
      continuousAt_id.div (Complex.continuous_ofReal.continuousAt.comp continuousAt_id.norm)
        (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h0))
    have hv : z0 / (‖z0‖ : ℂ) = z0 := by rw [h1]; simp
    have ht : Tendsto (fun z : ℂ => z / (‖z‖ : ℂ)) (𝓝 z0) (𝓝 z0) := by
      have := hc.tendsto
      rwa [hv] at this
    exact ht.congr' ((eventually_ne_nhds h0).mono fun z hz => (circle_arg hz).symm)
  refine ⟨h.holo, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz w hw he
    have := h.inj he
    rw [← unplace_place hs hz, ← unplace_place hs hw, this]
  · intro z hz
    obtain ⟨h1, h2⟩ := h.maps (place (s x) z)
    refine ⟨mem_ball_zero_iff.2 h1, fun hK => h2 ?_⟩
    have e : ret (κ (place (s x) z)) = clamp (κ (place (s x) z)) := by
      apply Subtype.ext
      rw [ret_of_mem h1.le, clamp_of_mem (mem_closedBall_zero_iff.2 h1.le)]
    rw [e]
    exact hK.2
  · intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    obtain ⟨n, hn⟩ := h.outer m
    have hn0 : (0 : ℝ) < 1 / (n + 2) := by positivity
    refine ⟨_, hδ _ hn0, fun z hz h1 => ?_⟩
    rw [sub_sub_cancel] at h1
    have h2 := hsmall _ hn0 z hz h1
    have := of_dense (U := {p : Dom | (p.1 : ℝ) < 1 / (n + 2)}) (T := {p | 1 - 1 / (m + 1) ≤ ‖κ p‖})
      (isOpen_lt (continuous_subtype_val.comp continuous_fst) continuous_const)
      (isClosed_le continuous_const κ.continuous.norm) hn h2
    exact lt_of_lt_of_le (by linarith) this
  · intro ε hε
    have hKc : ∃ η > 0, ∀ w : Ball, infDist (f w) (c x).trace < η → ∃ p ∈ K c x f, ‖(w : ℂ) - p‖ < ε := by
      set C : Set Ball := {w | ∀ p ∈ K c x f, ε ≤ ‖(w : ℂ) - p‖} with hC
      have hCc : IsClosed C := by
        have : C = ⋂ p ∈ K c x f, {w : Ball | ε ≤ ‖(w : ℂ) - p‖} := by
          ext w
          simp [hC]
        rw [this]
        exact isClosed_biInter fun p _ =>
          isClosed_le continuous_const (continuous_subtype_val.sub continuous_const).norm
      have hg : Continuous fun w : Ball => infDist (f w) (c x).trace := (continuous_infDist_pt _).comp f.continuous
      rcases C.eq_empty_or_nonempty with he | hne
      · refine ⟨1, one_pos, fun w _ => ?_⟩
        have : w ∉ C := by rw [he]; exact notMem_empty _
        simpa [hC] using this
      obtain ⟨m, hm, hmin⟩ := hCc.isCompact.exists_isMinOn hne hg.continuousOn
      have hpos : 0 < infDist (f m) (c x).trace := by
        refine ((trace_compact (c x)).1.isClosed.notMem_iff_infDist_pos (trace_compact (c x)).2).1 fun hmt => ?_
        have hmK : (m : ℂ) ∈ K c x f := by
          refine ⟨m.2, ?_⟩
          have e : clamp (m : ℂ) = m := Subtype.ext (clamp_of_mem m.2)
          rwa [e]
        have := hm _ hmK
        simp at this
        linarith
      refine ⟨_, hpos, fun w hw => ?_⟩
      have : w ∉ C := fun hwC => absurd hw (not_lt.2 (hmin hwC))
      simpa [hC] using this
    obtain ⟨η, hη, hKη⟩ := hKc
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hη
    obtain ⟨n, hn⟩ := h.inner m
    have hn0 : (0 : ℝ) < 1 / (n + 2) := by positivity
    have hn1 : (1 : ℝ) / (n + 2) < 1 := by
      rw [div_lt_one (by positivity)]
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have hd : 0 < Real.exp (-(s x * (1 - 1 / (n + 2)))) - r := by
      refine sub_pos.2 (Real.exp_lt_exp.2 ?_)
      have : s x * (1 - 1 / (n + 2)) < s x * 1 := mul_lt_mul_of_pos_left (by linarith) hs
      linarith
    refine ⟨_, hd, fun z hz h1 => ?_⟩
    rw [add_sub_cancel] at h1
    have hz0 := norm_pos_iff.2 (ne_zero_of_mem_ann hs hz)
    have h2 : 1 - 1 / (n + 2) < ((place (s x) z).1 : ℝ) := by
      have := (Real.log_lt_iff_lt_exp hz0).2 h1
      rw [hu z hz, lt_div_iff₀ hs, mul_comm]
      linarith
    have h3 := of_dense (U := {p : Dom | 1 - 1 / (n + 2) < (p.1 : ℝ)})
      (T := {p | infDist (f (ret (κ p))) (c x).trace ≤ 1 / (m + 1)})
      (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_fst))
      (isClosed_le ((continuous_infDist_pt _).comp (f.continuous.comp (continuous_ret.comp κ.continuous)))
        continuous_const) hn h2
    have h4 := (h.maps (place (s x) z)).1
    obtain ⟨p, hp, hpd⟩ := hKη (ret (κ (place (s x) z))) (lt_of_le_of_lt h3 hm)
    rw [ret_of_mem h4.le] at hpd
    exact ⟨p, hp, hpd⟩
  · rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    obtain ⟨n, hn⟩ := h.base m
    have hn0 : (0 : ℝ) < 1 / (n + 2) := by positivity
    have h1 : ∀ᶠ z in 𝓝 (1 : ℂ), Real.exp (-(s x * (1 / (n + 2)))) < ‖z‖ := by
      refine continuous_norm.continuousAt.eventually (lt_mem_nhds ?_)
      show _ < ‖(1 : ℂ)‖
      rw [norm_one]
      exact sub_pos.1 (hδ _ hn0)
    have h2 : ∀ᶠ z in 𝓝 (1 : ℂ), ‖((Circle.exp z.arg : Circle) : ℂ) - 1‖ < 1 / (n + 2) := by
      have := Metric.tendsto_nhds.1 (hcirc 1 one_ne_zero norm_one) _ hn0
      simpa only [dist_eq_norm] using this
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (h1.and h2), self_mem_nhdsWithin] with z hz hzA
    have h3 := of_dense (U := {p : Dom | (p.1 : ℝ) < 1 / (n + 2) ∧ ‖(p.2 : ℂ) - 1‖ < 1 / (n + 2)})
      (T := {p | ‖κ p - 1‖ ≤ 1 / (m + 1)})
      ((isOpen_lt (continuous_subtype_val.comp continuous_fst) continuous_const).inter
        (isOpen_lt ((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm continuous_const))
      (isClosed_le (κ.continuous.sub continuous_const).norm continuous_const)
      (fun p hp h => hn p hp h.1 h.2) (p := place (s x) z) ⟨hsmall _ hn0 z hzA hz.1, hz.2⟩
    rw [dist_eq_norm]
    exact lt_of_le_of_lt h3 hm
  · intro c0 hc0 hne ht
    have hc00 : c0 ≠ 0 := norm_ne_zero_iff.1 (by rw [hc0]; exact one_ne_zero)
    have hd : 0 < ‖c0 - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hd
    have hj2 : (1 : ℝ) / (j + 2) < ‖c0 - 1‖ :=
      lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by linarith)) hj
    obtain ⟨m, n, hmn⟩ := h.arc j
    have hn0 : (0 : ℝ) < 1 / (n + 2) := by positivity
    have hm0 : (0 : ℝ) < 1 / (m + 1) := by positivity
    have hne' : (𝓝[{z : ℂ | r < ‖z‖ ∧ ‖z‖ < 1}] c0).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]
      intro ε hε
      set t := min (ε / 2) ((1 - r) / 2) with htt
      have ht0 : 0 < t := lt_min (half_pos hε) (by linarith)
      have ht1 : t ≤ ε / 2 := min_le_left _ _
      have ht2 : t ≤ (1 - r) / 2 := min_le_right _ _
      have hr0 : 0 < r := Real.exp_pos _
      have hn1 : ‖((1 - t : ℝ) : ℂ) * c0‖ = 1 - t := by
        rw [norm_mul, hc0, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      refine ⟨((1 - t : ℝ) : ℂ) * c0, ⟨by rw [hn1]; linarith, by rw [hn1]; linarith⟩, ?_⟩
      have : c0 - ((1 - t : ℝ) : ℂ) * c0 = (t : ℂ) * c0 := by push_cast; ring
      rw [dist_eq_norm, this, norm_mul, hc0, mul_one, Complex.norm_real, Real.norm_of_nonneg ht0.le]
      linarith
    have h1 : ∀ᶠ z in 𝓝 c0, Real.exp (-(s x * (1 / (n + 2)))) < ‖z‖ := by
      refine continuous_norm.continuousAt.eventually (lt_mem_nhds ?_)
      show _ < ‖c0‖
      rw [hc0]
      exact sub_pos.1 (hδ _ hn0)
    have h2 : ∀ᶠ z in 𝓝 c0, 1 / (j + 2) < ‖((Circle.exp z.arg : Circle) : ℂ) - 1‖ :=
      ((hcirc c0 hc00 hc0).sub_const 1).norm.eventually (lt_mem_nhds hj2)
    have h3 : ∀ᶠ z in 𝓝[ann r] c0, ‖kfun κ (s x) z - 1‖ < 1 / (m + 1) := by
      have := Metric.tendsto_nhds.1 ht _ hm0
      simpa only [dist_eq_norm] using this
    obtain ⟨z, ⟨hz, hzA⟩, hz3⟩ :=
      (((eventually_nhdsWithin_of_eventually_nhds (h1.and h2)).and self_mem_nhdsWithin).and h3).exists
    have h4 := of_dense (U := {p : Dom | (p.1 : ℝ) < 1 / (n + 2) ∧ 1 / (j + 2) < ‖(p.2 : ℂ) - 1‖})
      (T := {p | 1 / (m + 1) ≤ ‖κ p - 1‖})
      ((isOpen_lt (continuous_subtype_val.comp continuous_fst) continuous_const).inter
        (isOpen_lt continuous_const ((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm))
      (isClosed_le continuous_const (κ.continuous.sub continuous_const).norm)
      (fun p hp h => hmn p hp h.1 h.2) (p := place (s x) z) ⟨hsmall _ hn0 z hzA hz.1, hz.2⟩
    exact absurd hz3 (not_lt.2 h4)

theorem annGood_unique {x : X} {f : Maps} {κ κ' : Code} (h : AnnGood c s x f κ) (h' : AnnGood c s x f κ') :
    κ = κ' := by
  obtain ⟨ρ, hρ, hKρ, hr⟩ := ringGood h
  obtain ⟨-, -, -, hr'⟩ := ringGood h'
  have hs := h.pos
  have he := hr.unique (isCompact_K c x f).isClosed hρ hKρ (Real.exp_pos _)
    (Real.exp_lt_one_iff.2 (by linarith)) hr'
  refine ContinuousMap.ext fun p => ?_
  obtain ⟨hm, hp⟩ := unplace_spec hs p
  have := he hm
  simpa only [kfun, hp] using this

/-! ### Measurability -/

theorem measurable_dist_trace {Y : Type*} [MeasurableSpace Y] {d : Y → Curve} (hd : Measurable d) {g : Y → Sph}
    (hg : Measurable g) : Measurable fun y => infDist (g y) (d y).trace := by
  set t : ℕ → unitInterval := denseSeq unitInterval with ht
  have he : ∀ y, infDist (g y) (d y).trace = ⨅ n, dist (g y) ((d y).run (t n)) := by
    intro y
    have hcont : Continuous fun u : unitInterval => (d y).run u := by
      have : (fun u : unitInterval => (d y).run u) = (d y).rep := funext fun u => by simp [Curve.run, u.2]
      rw [this]
      exact (d y).rep.continuous
    have hbdd : BddBelow (range fun n => dist (g y) ((d y).run (t n))) :=
      ⟨0, by rintro _ ⟨n, rfl⟩; exact dist_nonneg⟩
    refine le_antisymm (le_ciInf fun n => infDist_le_dist_of_mem ⟨_, (t n).2, rfl⟩) ?_
    refine (le_infDist (trace_compact (d y)).2).2 fun w hw => ?_
    obtain ⟨u, hu, rfl⟩ := hw
    have hcl : IsClosed {u : unitInterval | (⨅ n, dist (g y) ((d y).run (t n))) ≤ dist (g y) ((d y).run u)} :=
      isClosed_le continuous_const (continuous_const.dist hcont)
    have key : ∀ v : unitInterval, (⨅ n, dist (g y) ((d y).run (t n))) ≤ dist (g y) ((d y).run v) := by
      intro v
      exact (denseRange_denseSeq unitInterval).induction_on v hcl fun n => ciInf_le hbdd n
    exact key ⟨u, hu⟩
  simp only [he]
  exact Measurable.iInf fun n => hg.dist
    (measurable_run.comp (hd.prodMk (measurable_const (a := (t n : ℝ)))))

variable (a b c s) in
/-- The graph of the two maps. -/
def Graph : Set (X × Maps × Code) :=
  {q | pole ∈ cut a b q.1 ∧ DiskGood a b q.1 q.2.1 ∧ AnnGood c s q.1 q.2.1 q.2.2}

theorem measurableSet_graph (ha : Measurable a) (hb : Measurable b) (hc : Measurable c) (hs : Measurable s) :
    MeasurableSet (Graph a b c s) := by
  have : CompleteSpace Sph := complete_of_compact
  have := maps_standard
  have hf : Measurable fun q : X × Maps × Code => q.2.1 := measurable_snd.fst
  have hκ : Measurable fun q : X × Maps × Code => q.2.2 := measurable_snd.snd
  have hdisk : MeasurableSet {q : X × Maps × Code | pole ∈ cut a b q.1 ∧ DiskGood a b q.1 q.2.1} :=
    (measurable_fst.prodMk hf) (measurableSet_good ha hb)
  have hκp : ∀ p : Dom, Measurable fun q : X × Maps × Code => q.2.2 p := fun p =>
    (ContinuousEvalConst.continuous_eval_const p).measurable.comp hκ
  have hfw : Measurable fun q : Maps × Ball => q.1 q.2 := continuous_eval.measurable
  have hfr : ∀ p : Dom, Measurable fun q : X × Maps × Code => q.2.1 (ret (q.2.2 p)) := fun p =>
    hfw.comp (hf.prodMk (continuous_ret.measurable.comp (hκp p)))
  have hcx : Measurable fun q : X × Maps × Code => c q.1 := hc.comp measurable_fst
  have hdist : ∀ p : Dom, Measurable fun q : X × Maps × Code =>
      infDist (q.2.1 (ret (q.2.2 p))) (c q.1).trace := fun p => measurable_dist_trace hcx (hfr p)
  have hsx : Measurable fun q : X × Maps × Code => s q.1 := hs.comp measurable_fst
  have hapart : MeasurableSet {q : X × Maps × Code |
      ∀ z : Ball, ‖(z : ℂ)‖ = 1 → q.2.1 z ∉ (c q.1).trace} := by
    set S : Set Ball := {z | ‖(z : ℂ)‖ = 1} with hS
    have : CompactSpace S := isCompact_iff_compactSpace.1
      (isClosed_eq continuous_subtype_val.norm continuous_const).isCompact
    have hz := measurableSet_exists_zero (X := X × Maps × Code) (K := S)
      (g := fun q z => infDist (q.2.1 (z : Ball)) (c q.1).trace)
      (fun q => (continuous_infDist_pt _).comp (q.2.1.continuous.comp continuous_subtype_val))
      (fun z => measurable_dist_trace hcx
        ((ContinuousEvalConst.continuous_eval_const (z : Ball)).measurable.comp hf))
      (fun _ _ => infDist_nonneg)
    refine (congrArg MeasurableSet ?_).mp hz.compl
    ext q
    have hm : ∀ z : Ball, infDist (q.2.1 z) (c q.1).trace = 0 ↔ q.2.1 z ∈ (c q.1).trace := fun z =>
      ((trace_compact (c q.1)).1.isClosed.mem_iff_infDist_zero (trace_compact (c q.1)).2).symm
    simp only [mem_compl_iff, mem_setOf_eq, not_exists, hm]
    exact ⟨fun h z hz => h ⟨z, hz⟩, fun h z => h z z.2⟩
  have hholo : MeasurableSet {q : X × Maps × Code |
      0 < s q.1 ∧ DifferentiableOn ℂ (kfun q.2.2 (s q.1)) (ann (Real.exp (-s q.1)))} :=
    (hsx.prodMk hκ) measurableSet_holo
  have hcompact : ∀ n : ℕ, IsCompact {p : Dom | (p.1 : ℝ) ∈ Icc (1 / ((n : ℝ) + 3)) (1 - 1 / ((n : ℝ) + 3))} := by
    intro n
    have h1 : IsCompact (Subtype.val ⁻¹' Icc (1 / ((n : ℝ) + 3)) (1 - 1 / (n + 3)) : Set (Ioo (0 : ℝ) 1)) := by
      refine Topology.IsInducing.subtypeVal.isCompact_preimage' isCompact_Icc fun u hu => ?_
      have h0 : (0 : ℝ) < 1 / (n + 3) := by positivity
      rw [Subtype.range_coe]
      exact ⟨h0.trans_le hu.1, lt_of_le_of_lt hu.2 (by linarith)⟩
    have : {p : Dom | (p.1 : ℝ) ∈ Icc (1 / ((n : ℝ) + 3)) (1 - 1 / ((n : ℝ) + 3))}
        = (Subtype.val ⁻¹' Icc (1 / ((n : ℝ) + 3)) (1 - 1 / (n + 3))) ×ˢ univ := by
      ext p
      simp
    rw [this]
    exact h1.prod isCompact_univ
  have hcover : ∀ p : Dom, ∀ᶠ n : ℕ in atTop, (p.1 : ℝ) ∈ Icc (1 / ((n : ℝ) + 3)) (1 - 1 / ((n : ℝ) + 3)) := by
    intro p
    have h : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 3)) atTop (𝓝 0) := by
      refine ((tendsto_add_atTop_iff_nat 2).2 tendsto_one_div_add_atTop_nhds_zero_nat).congr fun n => ?_
      push_cast
      ring_nf
    filter_upwards [h.eventually (gt_mem_nhds p.1.2.1),
      h.eventually (gt_mem_nhds (sub_pos.2 p.1.2.2))] with n h1 h2
    exact ⟨h1.le, by linarith⟩
  have hinj : MeasurableSet {q : X × Maps × Code | Function.Injective q.2.2} := by
    have hpair : ∀ n : ℕ, MeasurableSet {q : X × Maps × Code | ∃ pp : Dom × Dom,
        ((pp.1.1 : ℝ) ∈ Icc (1 / ((n : ℝ) + 3)) (1 - 1 / ((n : ℝ) + 3)) ∧
          (pp.2.1 : ℝ) ∈ Icc (1 / ((n : ℝ) + 3)) (1 - 1 / ((n : ℝ) + 3)) ∧ 1 / (n + 1) ≤ dist pp.1 pp.2) ∧
        q.2.2 pp.1 = q.2.2 pp.2} := by
      intro n
      set P : Set (Dom × Dom) := {pp | (pp.1.1 : ℝ) ∈ Icc (1 / ((n : ℝ) + 3)) (1 - 1 / ((n : ℝ) + 3)) ∧
          (pp.2.1 : ℝ) ∈ Icc (1 / ((n : ℝ) + 3)) (1 - 1 / ((n : ℝ) + 3)) ∧ 1 / (n + 1) ≤ dist pp.1 pp.2} with hP
      have : CompactSpace P := by
        refine isCompact_iff_compactSpace.1 ?_
        have : P = ({p : Dom | (p.1 : ℝ) ∈ Icc (1 / ((n : ℝ) + 3)) (1 - 1 / ((n : ℝ) + 3))} ×ˢ
            {p : Dom | (p.1 : ℝ) ∈ Icc (1 / ((n : ℝ) + 3)) (1 - 1 / ((n : ℝ) + 3))}) ∩ {pp | 1 / (n + 1) ≤ dist pp.1 pp.2} := by
          ext pp
          simp [hP, and_assoc]
        rw [this]
        exact ((hcompact n).prod (hcompact n)).inter_right (isClosed_le continuous_const continuous_dist)
      have hz := measurableSet_exists_zero (X := X × Maps × Code) (K := P)
        (g := fun q pp => dist (q.2.2 (pp : Dom × Dom).1) (q.2.2 (pp : Dom × Dom).2))
        (fun q => (q.2.2.continuous.comp (continuous_fst.comp continuous_subtype_val)).dist
          (q.2.2.continuous.comp (continuous_snd.comp continuous_subtype_val)))
        (fun pp => (hκp _).dist (hκp _)) (fun _ _ => dist_nonneg)
      refine (congrArg MeasurableSet ?_).mp hz
      ext q
      simp only [mem_setOf_eq, dist_eq_zero]
      exact ⟨fun ⟨pp, h⟩ => ⟨pp.1, pp.2, h⟩, fun ⟨pp, h1, h2⟩ => ⟨⟨pp, h1⟩, h2⟩⟩
    refine (congrArg MeasurableSet ?_).mp (MeasurableSet.iUnion hpair).compl
    ext q
    simp only [mem_compl_iff, mem_iUnion, mem_setOf_eq, not_exists, not_and]
    constructor
    · intro h p p' he
      by_contra hne
      have hd : 0 < dist p p' := dist_pos.2 hne
      have h1 : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) ≤ dist p p' :=
        (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hd)).mono fun _ h => h.le
      obtain ⟨n, hn1, hn2, hn3⟩ := (h1.and ((hcover p).and (hcover p'))).exists
      exact h n (p, p') ⟨hn2, hn3, hn1⟩ he
    · intro h n pp hpp he
      have := h he
      rw [this, dist_self] at hpp
      exact absurd hpp.2.2 (not_le.2 (by positivity))
  have hmaps : MeasurableSet {q : X × Maps × Code |
      ∀ p, ‖q.2.2 p‖ < 1 ∧ q.2.1 (ret (q.2.2 p)) ∉ (c q.1).trace} := by
    have hbad : ∀ n : ℕ, MeasurableSet {q : X × Maps × Code | ∃ p : Dom,
        (p.1 : ℝ) ∈ Icc (1 / ((n : ℝ) + 3)) (1 - 1 / ((n : ℝ) + 3)) ∧
        max 0 (min (1 - ‖q.2.2 p‖) (infDist (q.2.1 (ret (q.2.2 p))) (c q.1).trace)) = 0} := by
      intro n
      set P : Set Dom := {p | (p.1 : ℝ) ∈ Icc (1 / ((n : ℝ) + 3)) (1 - 1 / ((n : ℝ) + 3))} with hP
      have : CompactSpace P := isCompact_iff_compactSpace.1 (hcompact n)
      have hz := measurableSet_exists_zero (X := X × Maps × Code) (K := P)
        (g := fun q p => max 0 (min (1 - ‖q.2.2 (p : Dom)‖)
          (infDist (q.2.1 (ret (q.2.2 (p : Dom)))) (c q.1).trace)))
        (fun q => continuous_const.max ((continuous_const.sub
          (q.2.2.continuous.comp continuous_subtype_val).norm).min ((continuous_infDist_pt _).comp
          (q.2.1.continuous.comp (continuous_ret.comp (q.2.2.continuous.comp continuous_subtype_val))))))
        (fun p => measurable_const.max ((measurable_const.sub (hκp _).norm).min (hdist _)))
        (fun _ _ => le_max_left _ _)
      refine (congrArg MeasurableSet ?_).mp hz
      ext q
      exact ⟨fun ⟨p, h⟩ => ⟨p.1, p.2, h⟩, fun ⟨p, h1, h2⟩ => ⟨⟨p, h1⟩, h2⟩⟩
    refine (congrArg MeasurableSet ?_).mp (MeasurableSet.iUnion hbad).compl
    ext q
    have key : ∀ p : Dom, max 0 (min (1 - ‖q.2.2 p‖) (infDist (q.2.1 (ret (q.2.2 p))) (c q.1).trace)) = 0 ↔
        ¬(‖q.2.2 p‖ < 1 ∧ q.2.1 (ret (q.2.2 p)) ∉ (c q.1).trace) := by
      intro p
      have hm : infDist (q.2.1 (ret (q.2.2 p))) (c q.1).trace = 0 ↔ q.2.1 (ret (q.2.2 p)) ∈ (c q.1).trace :=
        ((trace_compact (c q.1)).1.isClosed.mem_iff_infDist_zero (trace_compact (c q.1)).2).symm
      rw [max_eq_left_iff, min_le_iff, sub_nonpos, not_and_or, not_lt, not_not, ← hm]
      exact or_congr Iff.rfl ⟨fun h => le_antisymm h infDist_nonneg, fun h => h.le⟩
    simp only [mem_compl_iff, mem_iUnion, mem_setOf_eq, not_exists]
    constructor
    · intro h p
      obtain ⟨n, hn⟩ := (hcover p).exists
      by_contra hb
      exact h n p ⟨hn, (key p).2 hb⟩
    · intro h n p hm
      exact (key p).1 hm.2 (h p)
  have hD : ∀ {P : Dom → Set (X × Maps × Code)}, (∀ p, MeasurableSet (P p)) →
      MeasurableSet {q | ∀ p ∈ dense, q ∈ P p} := by
    intro P hP
    have : {q | ∀ p ∈ dense, q ∈ P p} = ⋂ p ∈ dense, P p := by
      ext q
      simp
    rw [this]
    exact MeasurableSet.biInter dense_countable fun p _ => hP p
  have himp : ∀ (A : Prop) (P : X × Maps × Code → Prop), MeasurableSet {q | P q} →
      MeasurableSet {q | A → P q} := by
    intro A P hP
    by_cases h : A
    · simpa [h] using hP
    · simp [h]
  have houter : MeasurableSet {q : X × Maps × Code |
      ∀ m : ℕ, ∃ n : ℕ, ∀ p ∈ dense, (p.1 : ℝ) < 1 / (n + 2) → 1 - 1 / (m + 1) ≤ ‖q.2.2 p‖} := by
    refine (congrArg MeasurableSet ?_).mp (MeasurableSet.iInter fun m : ℕ => MeasurableSet.iUnion fun n : ℕ =>
      hD (P := fun p => {q : X × Maps × Code | (p.1 : ℝ) < 1 / (n + 2) → 1 - 1 / (m + 1) ≤ ‖q.2.2 p‖})
        (fun p => himp _ _ (measurableSet_le measurable_const (hκp p).norm)))
    ext q
    simp only [mem_iInter, mem_iUnion, mem_setOf_eq]
  have hinner : MeasurableSet {q : X × Maps × Code |
      ∀ m : ℕ, ∃ n : ℕ, ∀ p ∈ dense, 1 - 1 / (n + 2) < (p.1 : ℝ) → infDist (q.2.1 (ret (q.2.2 p))) (c q.1).trace ≤ 1 / (m + 1)} := by
    refine (congrArg MeasurableSet ?_).mp (MeasurableSet.iInter fun m : ℕ => MeasurableSet.iUnion fun n : ℕ =>
      hD (P := fun p => {q : X × Maps × Code | 1 - 1 / (n + 2) < (p.1 : ℝ) → infDist (q.2.1 (ret (q.2.2 p))) (c q.1).trace ≤ 1 / (m + 1)})
        (fun p => himp _ _ (measurableSet_le (hdist p) measurable_const)))
    ext q
    simp only [mem_iInter, mem_iUnion, mem_setOf_eq]
  have hbase : MeasurableSet {q : X × Maps × Code |
      ∀ m : ℕ, ∃ n : ℕ, ∀ p ∈ dense, (p.1 : ℝ) < 1 / (n + 2) → ‖(p.2 : ℂ) - 1‖ < 1 / (n + 2) → ‖q.2.2 p - 1‖ ≤ 1 / (m + 1)} := by
    refine (congrArg MeasurableSet ?_).mp (MeasurableSet.iInter fun m : ℕ => MeasurableSet.iUnion fun n : ℕ =>
      hD (P := fun p => {q : X × Maps × Code | (p.1 : ℝ) < 1 / (n + 2) → ‖(p.2 : ℂ) - 1‖ < 1 / (n + 2) → ‖q.2.2 p - 1‖ ≤ 1 / (m + 1)})
        (fun p => himp _ _ (himp _ _ (measurableSet_le ((hκp p).sub measurable_const).norm measurable_const))))
    ext q
    simp only [mem_iInter, mem_iUnion, mem_setOf_eq]
  have harc : MeasurableSet {q : X × Maps × Code |
      ∀ j : ℕ, ∃ m n : ℕ, ∀ p ∈ dense, (p.1 : ℝ) < 1 / (n + 2) → 1 / (j + 2) < ‖(p.2 : ℂ) - 1‖ → 1 / (m + 1) ≤ ‖q.2.2 p - 1‖} := by
    refine (congrArg MeasurableSet ?_).mp (MeasurableSet.iInter fun j : ℕ => MeasurableSet.iUnion fun m : ℕ => MeasurableSet.iUnion fun n : ℕ =>
      hD (P := fun p => {q : X × Maps × Code | (p.1 : ℝ) < 1 / (n + 2) → 1 / (j + 2) < ‖(p.2 : ℂ) - 1‖ → 1 / (m + 1) ≤ ‖q.2.2 p - 1‖})
        (fun p => himp _ _ (himp _ _ (measurableSet_le measurable_const ((hκp p).sub measurable_const).norm))))
    ext q
    simp only [mem_iInter, mem_iUnion, mem_setOf_eq]
  have e : Graph a b c s =
      {q | pole ∈ cut a b q.1 ∧ DiskGood a b q.1 q.2.1} ∩
      {q | ∀ z : Ball, ‖(z : ℂ)‖ = 1 → q.2.1 z ∉ (c q.1).trace} ∩
      {q | 0 < s q.1 ∧ DifferentiableOn ℂ (kfun q.2.2 (s q.1)) (ann (Real.exp (-s q.1)))} ∩
      {q | Function.Injective q.2.2} ∩
      {q | ∀ p, ‖q.2.2 p‖ < 1 ∧ q.2.1 (ret (q.2.2 p)) ∉ (c q.1).trace} ∩
      {q | ∀ m : ℕ, ∃ n : ℕ, ∀ p ∈ dense, (p.1 : ℝ) < 1 / (n + 2) → 1 - 1 / (m + 1) ≤ ‖q.2.2 p‖} ∩
      {q | ∀ m : ℕ, ∃ n : ℕ, ∀ p ∈ dense, 1 - 1 / (n + 2) < (p.1 : ℝ) →
        infDist (q.2.1 (ret (q.2.2 p))) (c q.1).trace ≤ 1 / (m + 1)} ∩
      {q | ∀ m : ℕ, ∃ n : ℕ, ∀ p ∈ dense, (p.1 : ℝ) < 1 / (n + 2) → ‖(p.2 : ℂ) - 1‖ < 1 / (n + 2) →
        ‖q.2.2 p - 1‖ ≤ 1 / (m + 1)} ∩
      {q | ∀ j : ℕ, ∃ m n : ℕ, ∀ p ∈ dense, (p.1 : ℝ) < 1 / (n + 2) → 1 / (j + 2) < ‖(p.2 : ℂ) - 1‖ →
        1 / (m + 1) ≤ ‖q.2.2 p - 1‖} := by
    ext q
    simp only [Graph, mem_inter_iff, mem_setOf_eq]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3.apart⟩, ⟨h3.pos, h3.holo⟩⟩, h3.inj⟩, h3.maps⟩, h3.outer⟩, h3.inner⟩, h3.base⟩,
        h3.arc⟩
    · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩
      exact ⟨h1, h2, ⟨h4, h3, h5, h6, h7, h8, h9, h10, h11⟩⟩
  rw [e]
  exact ((((((((hdisk.inter hapart).inter hholo).inter hinj).inter hmaps).inter houter).inter hinner).inter
    hbase).inter harc)

/-- The right edge of the ring map depends measurably on the curves and the modulus. -/
theorem exists_edge_code [StandardBorelSpace X] (ha : Measurable a) (hb : Measurable b) (hc : Measurable c)
    (hs : Measurable s) : ∃ θ : X × ℝ → ℝ, Measurable θ ∧ ∀ x (f : Maps) (κ : Code), (x, f, κ) ∈ Graph a b c s →
      ∀ y, θ (x, y) = N79_1Edge.edgeApprox (sfun κ (s x)) (s x) y := by
  have := maps_standard
  have := code_standard
  have hG := measurableSet_graph ha hb hc hs
  have : StandardBorelSpace (Graph a b c s) := hG.standardBorel
  have hinj : Function.Injective fun q : Graph a b c s => q.1.1 := by
    rintro ⟨⟨x, f, κ⟩, h⟩ ⟨⟨x', f', κ'⟩, h'⟩ he
    have hx : x = x' := he
    subst hx
    have hf := diskGood_unique h.1 h.2.1 h'.2.1
    subst hf
    have hk := annGood_unique h.2.2 h'.2.2
    subst hk
    rfl
  have hemb : MeasurableEmbedding fun q : Graph a b c s => q.1.1 :=
    (measurable_fst.comp measurable_subtype_coe).measurableEmbedding hinj
  have hprod := hemb.prodMap (MeasurableEmbedding.id : MeasurableEmbedding (id : ℝ → ℝ))
  have hE : Measurable fun q : Graph a b c s × ℝ =>
      N79_1Edge.edgeApprox (sfun q.1.1.2.2 (s q.1.1.1)) (s q.1.1.1) q.2 := by
    have hsx : Measurable fun q : Graph a b c s × ℝ => s q.1.1.1 :=
      hs.comp (measurable_fst.comp (measurable_subtype_coe.comp measurable_fst))
    have hκ : Measurable fun q : Graph a b c s × ℝ => q.1.1.2.2 :=
      measurable_snd.comp (measurable_snd.comp (measurable_subtype_coe.comp measurable_fst))
    have hF : ∀ w : Graph a b c s × ℝ → ℂ, Measurable w →
        Measurable fun q => sfun q.1.1.2.2 (s q.1.1.1) (w q) := by
      intro w hw
      have hev : Measurable fun p : Code × Dom => p.1 p.2 := continuous_eval.measurable
      have hproj : Measurable proj := by
        classical
        have h := Measurable.dite (s := Ioo (0 : ℝ) 1) (f := fun u : Ioo (0 : ℝ) 1 => u)
          (g := fun _ : ((Ioo (0 : ℝ) 1)ᶜ : Set ℝ) => (⟨1 / 2, by norm_num, by norm_num⟩ : Ioo (0 : ℝ) 1))
          measurable_id measurable_const measurableSet_Ioo
        unfold proj
        convert h
      exact hev.comp (hκ.prodMk ((hproj.comp (measurable_const.sub ((Complex.measurable_re.comp hw).div hsx))).prodMk
        (Circle.exp.continuous.measurable.comp (Complex.measurable_im.comp hw))))
    have hbase : ∀ m : ℕ, Measurable fun q : Graph a b c s × ℝ => (N79_1Edge.base (s q.1.1.1) m : ℂ) := fun m =>
      Complex.measurable_ofReal.comp (hsx.mul_const _)
    have hL : ∀ (m : ℕ) (w : Graph a b c s × ℝ → ℂ), Measurable w →
        Measurable fun q => N79_1Edge.Lsum (sfun q.1.1.2.2 (s q.1.1.1)) (s q.1.1.1) (w q) m := by
      intro m w hw
      unfold N79_1Edge.Lsum
      refine (Complex.measurable_log.comp (hF _ (hbase m))).add (Finset.measurable_sum _ fun j _ => ?_)
      exact Complex.measurable_log.comp
        ((hF _ ((hbase m).add (measurable_const.mul (hw.sub (hbase m))))).div
          (hF _ ((hbase m).add (measurable_const.mul (hw.sub (hbase m))))))
    unfold N79_1Edge.edgeApprox
    refine (StronglyMeasurable.limUnder fun n => ?_).measurable
    have hw : Measurable fun q : Graph a b c s × ℝ => (N79_1Edge.base (s q.1.1.1) n : ℂ) + q.2 * Complex.I :=
      (hbase n).add ((Complex.measurable_ofReal.comp measurable_snd).mul_const _)
    exact (Complex.measurable_im.comp
      (StronglyMeasurable.limUnder fun m => (hL m _ hw).stronglyMeasurable).measurable).stronglyMeasurable
  refine ⟨Function.extend (Prod.map (fun q : Graph a b c s => q.1.1) id)
    (fun q => N79_1Edge.edgeApprox (sfun q.1.1.2.2 (s q.1.1.1)) (s q.1.1.1) q.2) (fun _ => 0),
    hprod.measurable_extend hE measurable_const, fun x f κ h y => ?_⟩
  exact hprod.injective.extend_apply _ _ (⟨(x, f, κ), h⟩, y)

end

end IGBlueprint.Lib.N79_1RingCode

end File_N79_1RingCode

section File_N79_1RingMarked

/-! A disc chart of the region cut off by two curves, together with a normalized map of the ring onto the region
left by a third curve, gives a point of the Borel graph of the codes, and its right edge is read from that code. -/

namespace IGBlueprint.Lib.N79_1RingMarked

open MeasureTheory Set Metric Filter TopologicalSpace IGBlueprint IGBlueprint.Lib.N79_1Cross
  IGBlueprint.Lib.N79_1Disk IGBlueprint.Lib.N79_1Ring IGBlueprint.Lib.N79_1RingCode IGBlueprint.Lib.N79_1Edge
open scoped Topology Real

attribute [local instance] sph_borel IGBlueprint.Lib.CurveBorel.sphMetric
  IGBlueprint.Lib.CurveBorel.sph_secondCountable

noncomputable section

/-- Rational polynomials approximate any polynomial on the closed unit disc. -/
theorem exists_poly_sum (n : ℕ) : ∀ (u : ℕ → ℂ) (ε : ℝ), 0 < ε → ∃ l : List (ℚ × ℚ),
    ∀ z : ℂ, ‖z‖ ≤ 1 → ‖∑ k ∈ Finset.range n, z ^ k * u k - poly l z‖ ≤ ε := by
  induction n with
  | zero => exact fun u ε hε => ⟨[], fun z _ => by simpa [poly] using hε.le⟩
  | succ n ih =>
    intro u ε hε
    obtain ⟨l, hl⟩ := ih (fun k => u (k + 1)) (ε / 2) (half_pos hε)
    obtain ⟨q1, h1a, h1b⟩ := exists_rat_btwn (show (u 0).re - ε / 4 < (u 0).re + ε / 4 by linarith)
    obtain ⟨q2, h2a, h2b⟩ := exists_rat_btwn (show (u 0).im - ε / 4 < (u 0).im + ε / 4 by linarith)
    refine ⟨(q1, q2) :: l, fun z hz => ?_⟩
    set c : ℂ := ((q1 : ℝ) : ℂ) + ((q2 : ℝ) : ℂ) * Complex.I with hc
    have h0 : ‖u 0 - c‖ ≤ ε / 2 := by
      have h1 : |(u 0 - c).re| ≤ ε / 4 := by
        have : (u 0 - c).re = (u 0).re - q1 := by simp [hc]
        rw [this, abs_le]
        constructor <;> linarith
      have h2 : |(u 0 - c).im| ≤ ε / 4 := by
        have : (u 0 - c).im = (u 0).im - q2 := by simp [hc]
        rw [this, abs_le]
        constructor <;> linarith
      exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)
    have hs : ∑ k ∈ Finset.range (n + 1), z ^ k * u k - poly ((q1, q2) :: l) z
        = (u 0 - c) + z * (∑ k ∈ Finset.range n, z ^ k * u (k + 1) - poly l z) := by
      rw [Finset.sum_range_succ', mul_sub, Finset.mul_sum]
      have : ∑ k ∈ Finset.range n, z ^ (k + 1) * u (k + 1)
          = ∑ k ∈ Finset.range n, z * (z ^ k * u (k + 1)) :=
        Finset.sum_congr rfl fun k _ => by ring
      rw [this, poly, pow_zero, one_mul, hc]
      ring
    rw [hs]
    refine (norm_add_le _ _).trans ?_
    have : ‖z * (∑ k ∈ Finset.range n, z ^ k * u (k + 1) - poly l z)‖ ≤ ε / 2 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hz).trans (hl z hz)
    linarith

/-- A function holomorphic in the unit disc is a limit of rational polynomials on each smaller closed disc. -/
theorem exists_poly_approx {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 1)) {C : Set ℂ} (hC : IsCompact C)
    (hCb : C ⊆ ball 0 1) {ε : ℝ} (hε : 0 < ε) : ∃ l : List (ℚ × ℚ), ∀ z ∈ C, ‖g z - poly l z‖ ≤ ε := by
  rcases C.eq_empty_or_nonempty with rfl | hne
  · exact ⟨[], by simp⟩
  obtain ⟨z1, hz1, hmax⟩ := hC.exists_isMaxOn hne continuous_norm.continuousOn
  have h1 : ‖z1‖ < 1 := mem_ball_zero_iff.1 (hCb hz1)
  set ρ : NNReal := ⟨(‖z1‖ + 1) / 2, by positivity⟩ with hρ
  set ρ' : NNReal := ⟨(‖z1‖ + 3) / 4, by positivity⟩ with hρ'
  have hρv : (ρ : ℝ) = (‖z1‖ + 1) / 2 := rfl
  have hρv' : (ρ' : ℝ) = (‖z1‖ + 3) / 4 := rfl
  have hlt : ρ < ρ' := by
    rw [← NNReal.coe_lt_coe, hρv, hρv']
    linarith
  have hρ0 : 0 < ρ' := by
    rw [← NNReal.coe_pos, hρv']
    positivity
  have hd : DifferentiableOn ℂ g (closedBall 0 ρ') :=
    hg.mono fun z hz => by
      rw [mem_closedBall_zero_iff, hρv'] at hz
      rw [mem_ball_zero_iff]
      linarith
  have hp := hd.hasFPowerSeriesOnBall hρ0
  set p := cauchyPowerSeries g 0 ρ' with hpd
  have hu := hp.tendstoUniformlyOn (r' := ρ) (ENNReal.coe_lt_coe.2 hlt)
  have hev := Metric.tendstoUniformlyOn_iff.1 hu (ε / 2) (half_pos hε)
  obtain ⟨n, hn⟩ := hev.exists
  obtain ⟨l, hl⟩ := exists_poly_sum n p.coeff (ε / 2) (half_pos hε)
  refine ⟨l, fun z hz => ?_⟩
  have hzn : ‖z‖ ≤ ‖z1‖ := hmax hz
  have hzb : z ∈ ball (0 : ℂ) ρ := by
    rw [mem_ball_zero_iff, hρv]
    linarith
  have h2 := hn z hzb
  rw [zero_add, dist_eq_norm] at h2
  have h3 : p.partialSum n z = ∑ k ∈ Finset.range n, z ^ k * p.coeff k := by
    unfold FormalMultilinearSeries.partialSum
    exact Finset.sum_congr rfl fun k _ => by
      rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul]
  rw [h3] at h2
  have h4 := hl z (hzn.trans h1.le)
  have := norm_sub_le_norm_sub_add_norm_sub (g z) (∑ k ∈ Finset.range n, z ^ k * p.coeff k) (poly l z)
  linarith

/-- A continuous bijection of the ring onto the disc without a compact set, holomorphic and tending to 1 at 1,
sends the outer edge to the circle and the inner edge to the compact set. -/
theorem edges {r : ℝ} (hr0 : 0 < r) (hr : r < 1) {K : Set ℂ} (hK : IsCompact K) (hKne : K.Nonempty)
    (hKb : K ⊆ ball 0 1) {k : ℂ → ℂ} (hk : DifferentiableOn ℂ k (ann r)) (hi : InjOn k (ann r))
    (him : k '' ann r = ball 0 1 \ K) (hbase : Tendsto k (𝓝[ann r] 1) (𝓝 1)) :
    (∀ ε > 0, ∃ δ > 0, ∀ z ∈ ann r, 1 - δ < ‖z‖ → 1 - ε < ‖k z‖) ∧
      ∀ ε > 0, ∃ δ > 0, ∀ z ∈ ann r, ‖z‖ < r + δ → ∃ p ∈ K, ‖k z - p‖ < ε := by
  obtain ⟨m, hm, hmax⟩ := hK.exists_isMaxOn hKne continuous_norm.continuousOn
  have hm1 : ‖m‖ < 1 := mem_ball_zero_iff.1 (hKb hm)
  set g := Function.invFunOn k (ann r) with hg
  have hgc : ContinuousOn g (ball 0 1 \ K) :=
    him ▸ (differentiableOn_invFunOn (isOpen_ann r) hk hi).continuousOn
  have hgk : ∀ z ∈ ann r, g (k z) = z := fun z hz => hi.leftInvOn_invFunOn hz
  have hcomp : ∀ Q : Set ℂ, IsCompact Q → Q ⊆ ball 0 1 \ K → ∀ δ₀ > 0, ∃ δ, 0 < δ ∧ δ ≤ δ₀ ∧
      ∀ z ∈ ann r, k z ∈ Q → z ∈ mid r δ := by
    intro Q hQ hQs δ₀ hδ₀
    have hc : IsCompact (g '' Q) := hQ.image_of_continuousOn (hgc.mono hQs)
    have hsub : g '' Q ⊆ ann r := by
      rintro _ ⟨w, hw, rfl⟩
      have : w ∈ k '' ann r := him ▸ hQs hw
      exact Function.invFunOn_mem this
    obtain ⟨δ, hδ, hle, h⟩ := subset_mid hr hc hsub hδ₀
    exact ⟨δ, hδ, hle, fun z hz hzQ => h ⟨k z, hzQ, hgk z hz⟩⟩
  have hsplit : ∀ η : ℝ, ‖m‖ < η → η < 1 → ∀ δ₀ > 0, ∃ δ, 0 < δ ∧ δ ≤ δ₀ ∧
      (∀ z ∈ ann r, 1 - δ < ‖z‖ → η < ‖k z‖) ∧ ∀ z ∈ ann r, ‖z‖ < r + δ → ‖k z‖ < η := by
    intro η hmη hη δ₀ hδ₀
    have hη0 : 0 < η := lt_of_le_of_lt (norm_nonneg _) hmη
    have hS : IsCompact (sphere (0 : ℂ) η) := isCompact_sphere _ _
    have hSs : sphere (0 : ℂ) η ⊆ ball 0 1 \ K := by
      intro w hw
      rw [mem_sphere_zero_iff_norm] at hw
      refine ⟨mem_ball_zero_iff.2 (hw ▸ hη), fun hwK => ?_⟩
      have h1 : ‖w‖ ≤ ‖m‖ := hmax hwK
      linarith
    obtain ⟨δ, hδ, hle, hmid⟩ := hcomp _ hS hSs (min δ₀ ((1 - r) / 3))
      (lt_min hδ₀ (by linarith))
    have hδr : δ ≤ (1 - r) / 3 := hle.trans (min_le_right _ _)
    refine ⟨δ, hδ, hle.trans (min_le_left _ _), ?_⟩
    set Co : Set ℂ := {z | 1 - δ < ‖z‖ ∧ ‖z‖ < 1} with hCo
    set Ci : Set ℂ := {z | r < ‖z‖ ∧ ‖z‖ < r + δ} with hCi
    have hCoA : Co ⊆ ann r := fun z hz => ⟨by linarith [hz.1], hz.2⟩
    have hCiA : Ci ⊆ ann r := fun z hz => ⟨hz.1, by linarith [hz.2]⟩
    have hsplit' : ∀ S : Set ℂ, IsPreconnected S → S ⊆ ann r → (∀ z ∈ S, z ∉ mid r δ) →
        (∀ z ∈ S, ‖k z‖ < η) ∨ ∀ z ∈ S, η < ‖k z‖ := by
      intro S hS hSA hSm
      have hc : IsPreconnected (k '' S) := hS.image k (hk.continuousOn.mono hSA)
      have hd : Disjoint {w : ℂ | ‖w‖ < η} {w : ℂ | η < ‖w‖} :=
        disjoint_left.2 fun w (h1 : ‖w‖ < η) (h2 : η < ‖w‖) => lt_irrefl _ (h1.trans h2)
      have hcov : k '' S ⊆ {w : ℂ | ‖w‖ < η} ∪ {w : ℂ | η < ‖w‖} := by
        rintro _ ⟨z, hz, rfl⟩
        rcases lt_trichotomy ‖k z‖ η with h | h | h
        · exact Or.inl h
        · exact absurd (hmid z (hSA hz) (mem_sphere_zero_iff_norm.2 h)) (hSm z hz)
        · exact Or.inr h
      rcases hc.subset_or_subset (isOpen_lt continuous_norm continuous_const)
        (isOpen_lt continuous_const continuous_norm) hd hcov with h | h
      · exact Or.inl fun z hz => h ⟨z, hz, rfl⟩
      · exact Or.inr fun z hz => h ⟨z, hz, rfl⟩
    have hout : ∀ z ∈ Co, η < ‖k z‖ := by
      rcases hsplit' Co (isPreconnected_ring (by linarith)) hCoA
        (fun z hz hzm => absurd hz.1 (not_lt.2 hzm.2)) with h | h
      · exfalso
        have := neBot_one hr
        have h1 : ∀ᶠ z in 𝓝[ann r] (1 : ℂ), η < ‖k z‖ :=
          hbase.norm.eventually (lt_mem_nhds (by rw [norm_one]; exact hη))
        have h2 : ∀ᶠ z in 𝓝[ann r] (1 : ℂ), 1 - δ < ‖z‖ :=
          eventually_nhdsWithin_of_eventually_nhds
            (continuous_norm.continuousAt.eventually (lt_mem_nhds (show _ < ‖(1 : ℂ)‖ by rw [norm_one]; linarith)))
        obtain ⟨z, ⟨hz1, hz2⟩, hzA⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
        exact absurd hz1 (not_lt.2 (h z ⟨hz2, hzA.2⟩).le)
      · exact h
    have hin : ∀ z ∈ Ci, ‖k z‖ < η := by
      rcases hsplit' Ci (isPreconnected_ring hr0.le) hCiA
        (fun z hz hzm => absurd hz.2 (not_lt.2 hzm.1)) with h | h
      · exact h
      exfalso
      have hc : IsCompact (k '' mid r δ) :=
        (isCompact_mid r δ hδ).image_of_continuousOn (hk.continuousOn.mono (mid_subset hδ))
      have hsub : ball (0 : ℂ) η \ K ⊆ k '' mid r δ := by
        rintro w ⟨hw, hwK⟩
        rw [mem_ball_zero_iff] at hw
        have : w ∈ k '' ann r := him ▸ ⟨mem_ball_zero_iff.2 (hw.trans hη), hwK⟩
        obtain ⟨z, hz, rfl⟩ := this
        refine ⟨z, ?_, rfl⟩
        by_contra hzm
        have h1 : ¬1 - δ < ‖z‖ := fun h1 => absurd (hout z ⟨h1, hz.2⟩) (not_lt.2 hw.le)
        have h2 : ¬‖z‖ < r + δ := fun h2 => absurd (h z ⟨hz.1, h2⟩) (not_lt.2 hw.le)
        exact hzm ⟨not_lt.1 h2, not_lt.1 h1⟩
      obtain ⟨p, hp, hpmax⟩ := hK.exists_isMaxOn hKne Complex.continuous_re.continuousOn
      have hpη : ‖p‖ < η := lt_of_le_of_lt (hmax hp) hmη
      have hcl : p ∈ closure (ball (0 : ℂ) η \ K) := by
        rw [Metric.mem_closure_iff]
        intro ε hε
        set t := min (ε / 2) ((η - ‖p‖) / 2) with ht
        have ht0 : 0 < t := lt_min (half_pos hε) (by linarith)
        have ht1 : t ≤ ε / 2 := min_le_left _ _
        have ht2 : t ≤ (η - ‖p‖) / 2 := min_le_right _ _
        have htn : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg ht0.le]
        refine ⟨p + t, ⟨?_, fun hpK => ?_⟩, ?_⟩
        · rw [mem_ball_zero_iff]
          have := norm_add_le p (t : ℂ)
          rw [htn] at this
          linarith
        · have : (p + (t : ℂ)).re ≤ p.re := hpmax hpK
          rw [Complex.add_re, Complex.ofReal_re] at this
          linarith
        · rw [dist_eq_norm, show p - (p + (t : ℂ)) = -(t : ℂ) by ring, norm_neg, htn]
          linarith
      have := closure_minimal hsub hc.isClosed hcl
      obtain ⟨z, hz, rfl⟩ := this
      have : k z ∈ ball 0 1 \ K := him ▸ mem_image_of_mem k (mid_subset hδ hz)
      exact this.2 hp
    exact ⟨fun z hz h => hout z ⟨h, hz.2⟩, fun z hz h => hin z ⟨hz.1, h⟩⟩
  constructor
  · intro ε hε
    set η := max (1 - ε) ((‖m‖ + 1) / 2) with hη
    have h1 : ‖m‖ < η := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have h2 : η < 1 := max_lt (by linarith) (by linarith)
    obtain ⟨δ, hδ, -, ho, -⟩ := hsplit η h1 h2 1 one_pos
    exact ⟨δ, hδ, fun z hz h => lt_of_le_of_lt (le_max_left _ _) (ho z hz h)⟩
  · intro ε hε
    set η := (‖m‖ + 1) / 2 with hη
    have h1 : ‖m‖ < η := by rw [hη]; linarith
    have h2 : η < 1 := by rw [hη]; linarith
    set Q : Set ℂ := closedBall 0 η ∩ {w | ∀ p ∈ K, ε ≤ ‖w - p‖} with hQ
    have hQc : IsCompact Q := by
      refine (isCompact_closedBall _ _).inter_right ?_
      have : {w : ℂ | ∀ p ∈ K, ε ≤ ‖w - p‖} = ⋂ p ∈ K, {w : ℂ | ε ≤ ‖w - p‖} := by
        ext w
        simp
      rw [this]
      exact isClosed_biInter fun p _ => isClosed_le continuous_const (continuous_id.sub continuous_const).norm
    have hQs : Q ⊆ ball 0 1 \ K := by
      rintro w ⟨hw, hwf⟩
      rw [mem_closedBall_zero_iff] at hw
      refine ⟨mem_ball_zero_iff.2 (lt_of_le_of_lt hw h2), fun hwK => ?_⟩
      have := hwf w hwK
      rw [sub_self, norm_zero] at this
      linarith
    obtain ⟨d, hd, -, hmid⟩ := hcomp Q hQc hQs 1 one_pos
    obtain ⟨δ, hδ, hle, -, hin⟩ := hsplit η h1 h2 d hd
    refine ⟨δ, hδ, fun z hz h => ?_⟩
    by_contra hcon
    have hQz : k z ∈ Q := by
      refine ⟨mem_closedBall_zero_iff.2 (hin z hz h).le, fun p hp => ?_⟩
      exact not_lt.1 fun h' => hcon ⟨p, hp, h'⟩
    exact absurd h (not_lt.2 ((add_le_add_right hle r).trans (hmid z hz hQz).1))

theorem edge_congr {F G : ℂ → ℂ} {s : ℝ} (h : EqOn F G (strip s)) (y : ℝ) : edge F s y = edge G s y := by
  have : lift F s = lift G s := by
    unfold lift
    congr 1
    funext ζ
    have : (∀ w ∈ strip s, Complex.exp (ζ w) = F w) = ∀ w ∈ strip s, Complex.exp (ζ w) = G w :=
      propext (forall₂_congr fun w hw => by rw [h hw])
    rw [this]
  unfold edge
  rw [this]

/-- The data of a marked cut give a point of the graph, and the right edge is read from its code. -/
theorem exists_code {X : Type*} (a b c : X → Curve) (s : X → ℝ) (x : X) (D m : SphereMap)
    (hp : pole ∈ cut a b x) (hD0 : D (pt 0) = pt 0) (hD : Extended D disc (region a b x))
    (hre : 0 < (deriv (localCoord D) 0).re) (him0 : (deriv (localCoord D) 0).im = 0) (hs : 0 < s x)
    (h0 : pt 0 ∈ (connectedComponentIn (c x).traceᶜ pole)ᶜ)
    (hfill : (connectedComponentIn (c x).traceᶜ pole)ᶜ ⊆ region a b x)
    (hfc : IsCompact (connectedComponentIn (c x).traceᶜ pole)ᶜ)
    (hm : Extended m (pt '' ann (Real.exp (-s x))) (region a b x \ (connectedComponentIn (c x).traceᶜ pole)ᶜ))
    (hbase : Tendsto (fun w : ℂ => localCoord (InverseOn D disc) (value (m (pt (Complex.exp (w - s x))))))
      (𝓝[strip (s x)] (s x : ℂ)) (𝓝 1))
    (hfits : ∀ y ∈ Ioo 0 (2 * π), ∃ a' ∈ Ioo 0 (2 * π),
      Tendsto (fun w : ℂ => localCoord (InverseOn D disc) (value (m (pt (Complex.exp (w - s x))))))
        (𝓝[strip (s x)] ((s x : ℂ) + y * Complex.I)) (𝓝 (cis a'))) :
    ∃ (f : Maps) (κ : Code), (x, f, κ) ∈ Graph a b c s ∧ (∀ y, edgeApprox (sfun κ (s x)) (s x) y =
      edge (fun w : ℂ => localCoord (InverseOn D disc) (value (m (pt (Complex.exp (w - s x)))))) (s x) y) ∧
      ∀ w ∈ strip (s x), value (m (pt (Complex.exp (w - s x)))) = value (f (ret (sfun κ (s x) w))) := by
  set r := Real.exp (-s x) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.2 (by linarith)
  set U := connectedComponentIn (c x).traceᶜ pole with hU
  have hDisc : disc = pt '' ball (0 : ℂ) 1 := by
    unfold disc
    congr 1
  have hpr : pole ∉ region a b x := fun h => (connectedComponentIn_subset _ _ h) hp
  have hfinite : ∀ q ∈ region a b x, pt (value q) = q := by
    intro q hq
    induction q using OnePoint.rec with
    | infty => exact (hpr hq).elim
    | coe w => rfl
  have hstub : (c x).trace ⊆ Uᶜ := fun q hq hqU => (connectedComponentIn_subset _ _ hqU) hq
  obtain ⟨⟨-, hRreg, hbij, hDc, hDd⟩, hDcl⟩ := hD
  obtain ⟨⟨-, -, hmbij, -, hmd⟩, -⟩ := hm
  -- the chart in the finite coordinate
  set g : ℂ → ℂ := localCoord D with hg
  set R : Set ℂ := pt ⁻¹' region a b x with hR
  have hmemD : ∀ z ∈ ball (0 : ℂ) 1, pt z ∈ disc := fun z hz => hDisc ▸ mem_image_of_mem pt hz
  have hDR : ∀ z ∈ ball (0 : ℂ) 1, D (pt z) ∈ region a b x := fun z hz => hbij.mapsTo (hmemD z hz)
  have hptg : ∀ z ∈ ball (0 : ℂ) 1, pt (g z) = D (pt z) := fun z hz => hfinite _ (hDR z hz)
  have hgd : DifferentiableOn ℂ g (ball 0 1) := fun z hz =>
    (hDd z (hmemD z hz) fun h => hpr (h ▸ hDR z hz)).differentiableWithinAt
  have hgi : InjOn g (ball 0 1) := by
    intro z hz w hw h
    have : D (pt z) = D (pt w) := by rw [← hptg z hz, ← hptg w hw, h]
    exact OnePoint.coe_injective (hbij.injOn (hmemD z hz) (hmemD w hw) this)
  have hgim : g '' ball 0 1 = R := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      show pt (g z) ∈ region a b x
      rw [hptg z hz]
      exact hDR z hz
    · intro hw
      obtain ⟨q, hq, hqw⟩ := hbij.surjOn hw
      rw [hDisc] at hq
      obtain ⟨z, hz, rfl⟩ := hq
      refine ⟨z, hz, ?_⟩
      show value (D (pt z)) = w
      rw [hqw]
      rfl
  -- the closed disc map
  have hclos : ∀ w : Ball, pt (w : ℂ) ∈ closure disc := by
    intro w
    have : (w : ℂ) ∈ closure (ball (0 : ℂ) 1) := by
      rw [closure_ball _ one_ne_zero]
      exact w.2
    rw [hDisc]
    exact image_closure_subset_closure_image continuous_pt (mem_image_of_mem pt this)
  set f : Maps := ⟨fun w => D (pt (w : ℂ)),
    hDcl.comp_continuous (continuous_pt.comp continuous_subtype_val) hclos⟩ with hf
  have hfv : ∀ w : Ball, f w = D (pt (w : ℂ)) := fun _ => rfl
  have hfc' : ∀ z : ℂ, ‖z‖ ≤ 1 → f (clamp z) = D (pt z) := fun z hz => by
    rw [hfv, clamp_of_mem (mem_closedBall_zero_iff.2 hz)]
  have hfval : ∀ z ∈ ball (0 : ℂ) 1, fval f z = g z := by
    intro z hz
    unfold fval
    rw [hfc' z (mem_ball_zero_iff.1 hz).le]
    rfl
  have hedge : ∀ z : Ball, ‖(z : ℂ)‖ = 1 → f z ∉ region a b x := by
    intro z hz hzr
    have hzR : value (f z) ∈ R := by
      show pt (value (f z)) ∈ region a b x
      rw [hfinite _ hzr]
      exact hzr
    rw [← hgim] at hzR
    obtain ⟨w, hw, hwz⟩ := hzR
    have hfw : f z = D (pt w) := by rw [← hfinite _ hzr, ← hwz, hptg w hw]
    -- points near `z` are sent near `f z`, so by points near `w`
    obtain ⟨d, hd, hdb⟩ : ∃ d > 0, ball w d ⊆ ball (0 : ℂ) 1 ∧ (z : ℂ) ∉ closedBall w d := by
      have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
      refine ⟨(1 - ‖w‖) / 2, by linarith, fun v hv => ?_, fun h => ?_⟩
      · rw [mem_ball, dist_eq_norm] at hv
        rw [mem_ball_zero_iff]
        have := norm_le_norm_add_norm_sub' v w
        linarith
      · rw [mem_closedBall, dist_eq_norm] at h
        have := norm_le_norm_add_norm_sub' (z : ℂ) w
        linarith
    have ho : IsOpen (g '' ball w d) := isOpen_image_of_injOn isOpen_ball hgd hgi isOpen_ball hdb.1
    have hopen : IsOpen (pt '' (g '' ball w d)) := OnePoint.isOpenEmbedding_coe.isOpenMap _ ho
    have hmemz : f z ∈ pt '' (g '' ball w d) := by
      refine ⟨g w, mem_image_of_mem g (mem_ball_self hd), ?_⟩
      rw [hptg w hw, hfw]
    have hev : ∀ᶠ v : Ball in 𝓝 z, f v ∈ pt '' (g '' ball w d) ∧ (v : ℂ) ∉ closedBall w d :=
      (f.continuous.continuousAt.eventually (hopen.mem_nhds hmemz)).and
        (continuous_subtype_val.continuousAt.eventually (isClosed_closedBall.isOpen_compl.mem_nhds hdb.2))
    obtain ⟨e, he, heb⟩ := Metric.eventually_nhds_iff.1 hev
    set t := min (e / 2) (1 / 2) with ht
    have ht0 : 0 < t := lt_min (half_pos he) (by norm_num)
    have ht1 : t ≤ e / 2 := min_le_left _ _
    have ht2 : t ≤ 1 / 2 := min_le_right _ _
    set v : ℂ := ((1 - t : ℝ) : ℂ) * z with hv
    have hvn : ‖v‖ = 1 - t := by
      rw [hv, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), hz, mul_one]
    have hvb : v ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, hvn]
      linarith
    have hvd : dist (⟨v, ball_subset_closedBall hvb⟩ : Ball) z < e := by
      rw [Subtype.dist_eq, dist_eq_norm]
      have : v - z = -((t : ℂ) * z) := by rw [hv]; push_cast; ring
      rw [this, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le, hz, mul_one]
      linarith
    obtain ⟨⟨q, ⟨u, hu, huq⟩, hqv⟩, hvw⟩ := heb hvd
    have h1 : D (pt u) = D (pt v) := by
      rw [← hptg u (hdb.1 hu), huq, hqv]
      rfl
    have h2 : u = v := OnePoint.coe_injective (hbij.injOn (hmemD u (hdb.1 hu)) (hmemD v hvb) h1)
    exact hvw (ball_subset_closedBall (h2 ▸ hu))
  have hdisk : DiskGood a b x f := by
    refine ⟨?_, ?_, hedge, ?_, ?_, ?_⟩
    · rw [hfc' 0 (by simp), hD0]
    · intro z hz
      exact connectedComponentIn_subset _ _ (hDR z (mem_ball_zero_iff.2 hz))
    · intro z w hz hw h
      have := hbij.injOn (hmemD z (mem_ball_zero_iff.2 hz)) (hmemD w (mem_ball_zero_iff.2 hw)) h
      exact Subtype.ext (OnePoint.coe_injective this)
    · intro i hi n
      obtain ⟨l, hl⟩ := exists_poly_approx hgd (isCompact_closedBall (centre i) (i.2 : ℝ)) hi
        (ε := 1 / (n + 1)) (by positivity)
      refine ⟨l, fun z _ => ?_⟩
      rw [hfval _ (hi z.2)]
      exact hl _ z.2
    · refine ⟨deriv g 0, ?_, hre, him0⟩
      have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
      have hg0 : g 0 = 0 := by
        show value (D (pt 0)) = 0
        rw [hD0]
        rfl
      have hDa : HasDerivAt g (deriv g 0) 0 := (hgd.differentiableAt (isOpen_ball.mem_nhds h00)).hasDerivAt
      have h2 : ∀ n : ℕ, ((n : ℂ) + 2) ≠ 0 := fun n => by
        have : ((n + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
        exact_mod_cast this
      have hmem : ∀ n : ℕ, (1 / ((n : ℂ) + 2)) ∈ ball (0 : ℂ) 1 := by
        intro n
        rw [mem_ball_zero_iff, norm_div, norm_one]
        have : ‖(n : ℂ) + 2‖ = (n : ℝ) + 2 := by
          have h : (n : ℂ) + 2 = ((n + 2 : ℕ) : ℂ) := by push_cast; ring
          rw [h, Complex.norm_natCast]
          push_cast
          ring
        rw [this, div_lt_one (by positivity)]
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      have ht : Tendsto (fun n : ℕ => 1 / ((n : ℂ) + 2)) atTop (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => one_div_ne_zero (h2 n)⟩
        refine ((tendsto_add_atTop_iff_nat 1).2 tendsto_one_div_add_atTop_nhds_zero_nat).congr fun n => ?_
        push_cast
        ring_nf
      refine (hDa.tendsto_slope.comp ht).congr fun n => ?_
      have := h2 n
      rw [hfval _ (hmem n)]
      simp only [Function.comp, slope_def_field, hg0, sub_zero]
      field_simp
  -- the ring map in disc coordinates
  set gi := Function.invFunOn g (ball (0 : ℂ) 1) with hgid
  have hgid' : DifferentiableOn ℂ gi R := hgim ▸ differentiableOn_invFunOn isOpen_ball hgd hgi
  have hgi1 : ∀ w ∈ R, gi w ∈ ball (0 : ℂ) 1 ∧ g (gi w) = w := fun w hw => by
    rw [← hgim] at hw
    exact ⟨Function.invFunOn_mem hw, Function.invFunOn_eq hw⟩
  set mm : ℂ → ℂ := fun z => value (m (pt z)) with hmm
  set k : ℂ → ℂ := fun z => localCoord (InverseOn D disc) (value (m (pt z))) with hk
  have hmemA : ∀ z ∈ ann r, pt z ∈ pt '' ann r := fun z hz => mem_image_of_mem pt hz
  have hmR : ∀ z ∈ ann r, m (pt z) ∈ region a b x \ Uᶜ := fun z hz => hmbij.mapsTo (hmemA z hz)
  have hptm : ∀ z ∈ ann r, pt (mm z) = m (pt z) := fun z hz => hfinite _ (hmR z hz).1
  have hmmR : ∀ z ∈ ann r, mm z ∈ R := fun z hz => by
    show pt (mm z) ∈ region a b x
    rw [hptm z hz]
    exact (hmR z hz).1
  have hkg : ∀ z ∈ ann r, k z = gi (mm z) := by
    intro z hz
    obtain ⟨hw1, hw2⟩ := hgi1 _ (hmmR z hz)
    have hex : ∃ q, q ∈ disc ∧ D q = m (pt z) :=
      ⟨pt (gi (mm z)), hmemD _ hw1, by rw [← hptg _ hw1, hw2, hptm z hz]⟩
    have hsp : InverseOn D disc (m (pt z)) ∈ disc ∧ D (InverseOn D disc (m (pt z))) = m (pt z) :=
      Classical.epsilon_spec hex
    have he : InverseOn D disc (m (pt z)) = pt (gi (mm z)) :=
      hbij.injOn hsp.1 (hmemD _ hw1) (by rw [hsp.2, ← hptg _ hw1, hw2, hptm z hz])
    show value (InverseOn D disc (pt (mm z))) = gi (mm z)
    rw [hptm z hz, he]
    rfl
  have hkb : ∀ z ∈ ann r, k z ∈ ball (0 : ℂ) 1 := fun z hz => hkg z hz ▸ (hgi1 _ (hmmR z hz)).1
  have hDk : ∀ z ∈ ann r, D (pt (k z)) = m (pt z) := fun z hz => by
    rw [← hptg _ (hkb z hz), hkg z hz, (hgi1 _ (hmmR z hz)).2, hptm z hz]
  have hmmd : DifferentiableOn ℂ mm (ann r) := fun z hz =>
    (hmd z (hmemA z hz) fun h => hpr (h ▸ (hmR z hz).1)).differentiableWithinAt
  have hkd : DifferentiableOn ℂ k (ann r) := (hgid'.comp hmmd hmmR).congr hkg
  have hki : InjOn k (ann r) := by
    intro z hz w hw h
    have : m (pt z) = m (pt w) := by rw [← hDk z hz, ← hDk w hw, h]
    exact OnePoint.coe_injective (hmbij.injOn (hmemA z hz) (hmemA w hw) this)
  set K : Set ℂ := {z | z ∈ ball (0 : ℂ) 1 ∧ D (pt z) ∈ Uᶜ} with hKd
  have hKc : IsCompact K := by
    have h1 : IsCompact (pt ⁻¹' Uᶜ) := by
      refine OnePoint.isOpenEmbedding_coe.isInducing.isCompact_preimage' hfc fun q hq => ?_
      exact ⟨value q, hfinite _ (hfill hq)⟩
    have h2 : K = gi '' (pt ⁻¹' Uᶜ) := by
      ext z
      constructor
      · rintro ⟨hz, hzU⟩
        refine ⟨g z, ?_, hgi.leftInvOn_invFunOn hz⟩
        show pt (g z) ∈ Uᶜ
        rwa [hptg z hz]
      · rintro ⟨w, hw, rfl⟩
        have hwR : w ∈ R := hfill hw
        obtain ⟨h3, h4⟩ := hgi1 w hwR
        refine ⟨h3, ?_⟩
        rw [← hptg _ h3, h4]
        exact hw
    rw [h2]
    exact h1.image_of_continuousOn (hgid'.continuousOn.mono fun w hw => hfill hw)
  have hKne : K.Nonempty := ⟨0, mem_ball_self one_pos, by rw [hD0]; exact h0⟩
  have hKb : K ⊆ ball 0 1 := fun z hz => hz.1
  have hkim : k '' ann r = ball 0 1 \ K := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨hkb z hz, fun h => (hmR z hz).2 ?_⟩
      rw [← hDk z hz]
      exact h.2
    · rintro ⟨hw, hwK⟩
      have : D (pt w) ∈ region a b x \ Uᶜ := ⟨hDR w hw, fun h => hwK ⟨hw, h⟩⟩
      obtain ⟨q, ⟨z, hz, rfl⟩, hq⟩ := hmbij.surjOn this
      refine ⟨z, hz, ?_⟩
      have h1 : D (pt (k z)) = D (pt w) := by rw [hDk z hz, hq]
      exact OnePoint.coe_injective (hbij.injOn (hmemD _ (hkb z hz)) (hmemD w hw) h1)
  -- approach to a point of the outer circle
  have hlim : ∀ (y : ℝ) (v : ℂ),
      Tendsto (fun w : ℂ => k (Complex.exp (w - s x))) (𝓝[strip (s x)] ((s x : ℂ) + y * Complex.I)) (𝓝 v) →
      Tendsto k (𝓝[ann r] (Complex.exp (y * Complex.I))) (𝓝 v) := by
    intro y v h
    set e := Complex.exp (y * Complex.I) with he
    have he0 : e ≠ 0 := Complex.exp_ne_zero _
    have hen : ‖e‖ = 1 := by rw [he, Complex.norm_exp_ofReal_mul_I]
    set φ : ℂ → ℂ := fun z => (s x : ℂ) + y * Complex.I + Complex.log (z / e) with hφ
    have hφc : Tendsto φ (𝓝 e) (𝓝 ((s x : ℂ) + y * Complex.I)) := by
      have h1 : ContinuousAt (fun z : ℂ => Complex.log (z / e)) e :=
        (continuousAt_id.div_const e).clog (by rw [id, div_self he0]; exact Complex.one_mem_slitPlane)
      have := (h1.tendsto).const_add ((s x : ℂ) + y * Complex.I)
      rwa [div_self he0, Complex.log_one, add_zero] at this
    have hexp : ∀ z : ℂ, z ≠ 0 → Complex.exp (φ z - s x) = z := by
      intro z hz
      have : φ z - s x = y * Complex.I + Complex.log (z / e) := by rw [hφ]; ring
      rw [this, Complex.exp_add, Complex.exp_log (div_ne_zero hz he0), ← he, mul_div_cancel₀ _ he0]
    have hz0 : ∀ z ∈ ann r, z ≠ 0 := fun z hz => ne_zero_of_mem_ann hs hz
    have hφm : ∀ z ∈ ann r, φ z ∈ strip (s x) := by
      intro z hz
      have h1 : (φ z).re = s x + Real.log ‖z‖ := by
        have : ‖z / e‖ = ‖z‖ := by rw [norm_div, hen, div_one]
        simp [hφ, Complex.log_re, hen]
      have hzn : 0 < ‖z‖ := norm_pos_iff.2 (hz0 z hz)
      have h2 : -s x < Real.log ‖z‖ := (Real.lt_log_iff_exp_lt hzn).2 hz.1
      have h3 : Real.log ‖z‖ < 0 := (Real.log_neg_iff hzn).2 hz.2
      show _ ∈ Ioo 0 (s x)
      rw [h1]
      exact ⟨by linarith, by linarith⟩
    have ht : Tendsto φ (𝓝[ann r] e) (𝓝[strip (s x)] ((s x : ℂ) + y * Complex.I)) :=
      tendsto_nhdsWithin_iff.2 ⟨hφc.mono_left nhdsWithin_le_nhds, mem_of_superset self_mem_nhdsWithin hφm⟩
    refine (h.comp ht).congr' (mem_of_superset self_mem_nhdsWithin fun z hz => ?_)
    show k (Complex.exp (φ z - s x)) = k z
    rw [hexp z (hz0 z hz)]
  have hk1 : Tendsto k (𝓝[ann r] 1) (𝓝 1) := by
    have h := hlim 0 1 (by simpa using hbase)
    simpa using h
  obtain ⟨hout, hin⟩ := edges hr0 hr1 hKc hKne hKb hkd hki hkim hk1
  -- the code
  have hun : Continuous (unplace (s x)) :=
    (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul
      (continuous_subtype_val.comp continuous_fst)))).mul (continuous_subtype_val.comp continuous_snd)
  have hunA : ∀ p, unplace (s x) p ∈ ann r := fun p => (unplace_spec hs p).1
  set κ : Code := ⟨fun p => k (unplace (s x) p), hkd.continuousOn.comp_continuous hun hunA⟩ with hκ
  have hκv : ∀ p, κ p = k (unplace (s x) p) := fun _ => rfl
  have hkf : EqOn (kfun κ (s x)) k (ann r) := fun z hz => by
    show k (unplace (s x) (place (s x) z)) = k z
    rw [unplace_place hs hz]
  have hsmall : ∀ δ > 0, ∃ n : ℕ, ∀ p : Dom, (p.1 : ℝ) < 1 / (n + 2) → 1 - δ < ‖unplace (s x) p‖ := by
    intro δ hδ
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < δ / s x from div_pos hδ hs)
    refine ⟨n, fun p hp => ?_⟩
    rw [norm_unplace]
    have h1 : (p.1 : ℝ) < δ / s x :=
      hp.trans (lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by linarith)) hn)
    rw [lt_div_iff₀ hs] at h1
    have := Real.add_one_le_exp (-s x * p.1)
    linarith
  have hsmall' : ∀ δ > 0, ∃ n : ℕ, ∀ p : Dom, 1 - 1 / (n + 2) < (p.1 : ℝ) → ‖unplace (s x) p‖ < r + δ := by
    intro δ hδ
    have hc : Tendsto (fun t : ℝ => Real.exp (-s x * (1 - t))) (𝓝 0) (𝓝 r) := by
      have : Continuous fun t : ℝ => Real.exp (-s x * (1 - t)) := by fun_prop
      have h := this.tendsto 0
      rwa [sub_zero, mul_one] at h
    obtain ⟨d, hd, hdb⟩ := Metric.tendsto_nhds_nhds.1 hc δ hδ
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hd
    refine ⟨n, fun p hp => ?_⟩
    have h2 : (1 : ℝ) / (n + 2) < d :=
      lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by linarith)) hn
    have h3 : (0 : ℝ) < 1 / (n + 2) := by positivity
    have := hdb (x := 1 / (n + 2)) (by rwa [Real.dist_eq, sub_zero, abs_of_pos h3])
    rw [Real.dist_eq] at this
    have h4 := (abs_lt.1 this).2
    rw [norm_unplace]
    have : Real.exp (-s x * p.1) ≤ Real.exp (-s x * (1 - 1 / (n + 2))) := by
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_left hp.le hs.le
      linarith
    linarith
  have hnear : ∀ p : Dom, ∀ e : ℂ, ‖unplace (s x) p - e‖ ≤ 1 - ‖unplace (s x) p‖ + ‖(p.2 : ℂ) - e‖ := by
    intro p e
    have h1 : ‖unplace (s x) p - (p.2 : ℂ)‖ = 1 - ‖unplace (s x) p‖ := by
      have h2 : ‖unplace (s x) p‖ < 1 := (hunA p).2
      have : unplace (s x) p - (p.2 : ℂ) = ((‖unplace (s x) p‖ - 1 : ℝ) : ℂ) * (p.2 : ℂ) := by
        rw [norm_unplace, unplace]
        push_cast
        ring
      rw [this, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonpos (by linarith)]
      ring
    have := norm_sub_le_norm_sub_add_norm_sub (unplace (s x) p) (p.2 : ℂ) e
    linarith
  have hfk : ∀ p, f (ret (κ p)) = m (pt (unplace (s x) p)) := by
    intro p
    have h1 : ‖κ p‖ < 1 := by
      rw [hκv]
      exact mem_ball_zero_iff.1 (hkb _ (hunA p))
    rw [hfv, ret_of_mem h1.le, hκv, hDk _ (hunA p)]
  have hann : AnnGood c s x f κ := by
    refine ⟨hs, fun z hz h => hedge z hz (hfill (hstub h)), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hkd.congr hkf
    · intro p q h
      have := hki (hunA p) (hunA q) h
      rw [← (unplace_spec hs p).2, ← (unplace_spec hs q).2, this]
    · intro p
      refine ⟨?_, fun h => ?_⟩
      · rw [hκv]
        exact mem_ball_zero_iff.1 (hkb _ (hunA p))
      · rw [hfk] at h
        exact (hmR _ (hunA p)).2 (hstub h)
    · intro n
      obtain ⟨δ, hδ, h⟩ := hout (1 / (n + 1)) (by positivity)
      obtain ⟨j, hj⟩ := hsmall δ hδ
      exact ⟨j, fun p _ hp => (h _ (hunA p) (hj p hp)).le⟩
    · intro n
      -- near `K` the chart is near the third curve
      have hT : ∃ η > 0, ∀ z ∈ ball (0 : ℂ) 1 \ K, ∀ q ∈ K, ‖z - q‖ < η →
          infDist (D (pt z)) (c x).trace ≤ 1 / (n + 1) := by
        set T : Set Ball := {w | (w : ℂ) ∈ closure (ball (0 : ℂ) 1 \ K) ∧ 1 / (n + 1) ≤ infDist (f w) (c x).trace}
          with hTd
        have hTc : IsCompact T := by
          refine IsClosed.isCompact (IsClosed.inter (isClosed_closure.preimage continuous_subtype_val) ?_)
          exact isClosed_le continuous_const ((continuous_infDist_pt _).comp f.continuous)
        have hTK : ∀ w ∈ T, (w : ℂ) ∉ K := by
          rintro w ⟨hwcl, hwd⟩ hwK
          have hwb : (w : ℂ) ∈ ball (0 : ℂ) 1 := hwK.1
          have hfw : f w = pt (g w) := by rw [hfv, hptg _ hwb]
          have hns : f w ∉ (c x).trace := fun h => by
            rw [infDist_zero_of_mem h] at hwd
            exact absurd hwd (not_le.2 (by positivity))
          have h1 : (pt ⁻¹' (c x).traceᶜ) ∈ 𝓝 (g w) := by
            refine continuous_pt.continuousAt.preimage_mem_nhds ?_
            exact (trace_compact (c x)).1.isClosed.isOpen_compl.mem_nhds (hfw ▸ hns)
          obtain ⟨d, hd, hdb⟩ := Metric.mem_nhds_iff.1 h1
          have h2 : ∀ᶠ z in 𝓝 (w : ℂ), g z ∈ ball (g w) d ∧ z ∈ ball (0 : ℂ) 1 := by
            refine Eventually.and ?_ (isOpen_ball.mem_nhds hwb)
            exact (hgd.differentiableAt (isOpen_ball.mem_nhds hwb)).continuousAt.eventually (ball_mem_nhds _ hd)
          obtain ⟨z, hzA, hz2, hz3⟩ := ((mem_closure_iff_frequently.1 hwcl).and_eventually h2).exists
          have hzU : D (pt z) ∈ U := by
            by_contra h
            exact hzA.2 ⟨hz3, h⟩
          have hball : IsPreconnected (pt '' ball (g w) d) :=
            (convex_ball (g w) d).isPreconnected.image _ continuous_pt.continuousOn
          have hsub : pt '' ball (g w) d ⊆ (c x).traceᶜ := by
            rintro _ ⟨v, hv, rfl⟩
            exact hdb hv
          have hzm : D (pt z) ∈ pt '' ball (g w) d := ⟨g z, hz2, hptg z hz3⟩
          have h3 := hball.subset_connectedComponentIn hzm hsub
          rw [← connectedComponentIn_eq hzU] at h3
          have : f w ∈ U := h3 ⟨g w, mem_ball_self hd, hfw.symm⟩
          rw [hfv] at this
          exact hwK.2 this
        rcases T.eq_empty_or_nonempty with he | hne
        · refine ⟨1, one_pos, fun z hz q _ _ => ?_⟩
          have hzc : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz.1
          have : (⟨z, hzc⟩ : Ball) ∉ T := by rw [he]; exact notMem_empty _
          exact le_of_lt (not_le.1 fun h => this ⟨subset_closure hz, h⟩)
        have hTv : IsCompact (Subtype.val '' T) := hTc.image continuous_subtype_val
        obtain ⟨η, hη, hηd⟩ : ∃ η > 0, ∀ v ∈ Subtype.val '' T, ∀ q ∈ K, η ≤ ‖v - q‖ := by
          have hpos : ∀ v ∈ Subtype.val '' T, 0 < infDist v K := by
            rintro _ ⟨w, hw, rfl⟩
            exact (hKc.isClosed.notMem_iff_infDist_pos hKne).1 (hTK w hw)
          obtain ⟨v0, hv0, hmin⟩ := hTv.exists_isMinOn (hne.image _) (continuous_infDist_pt K).continuousOn
          refine ⟨_, hpos v0 hv0, fun v hv q hq => ?_⟩
          rw [← dist_eq_norm]
          exact (show infDist v0 K ≤ infDist v K from hmin hv).trans (infDist_le_dist_of_mem hq)
        refine ⟨η, hη, fun z hz q hq hzq => ?_⟩
        have hzc : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz.1
        refine le_of_lt (not_le.1 fun h => ?_)
        have hzT : (⟨z, hzc⟩ : Ball) ∈ T := ⟨subset_closure hz, h⟩
        exact absurd hzq (not_lt.2 (hηd z ⟨_, hzT, rfl⟩ q hq))
      obtain ⟨η, hη, hηd⟩ := hT
      obtain ⟨δ, hδ, h⟩ := hin η hη
      obtain ⟨j, hj⟩ := hsmall' δ hδ
      refine ⟨j, fun p _ hp => ?_⟩
      obtain ⟨q, hq, hqd⟩ := h _ (hunA p) (hj p hp)
      have h1 := hηd (k (unplace (s x) p)) (hkim ▸ mem_image_of_mem k (hunA p)) q hq hqd
      rw [hDk _ (hunA p)] at h1
      rwa [hfk]
    · intro n
      have h1 := Metric.tendsto_nhdsWithin_nhds.1 hk1 (1 / (n + 1)) (by positivity)
      obtain ⟨δ, hδ, h⟩ := h1
      obtain ⟨j1, hj1⟩ := hsmall (δ / 2) (half_pos hδ)
      obtain ⟨j2, hj2⟩ := exists_nat_one_div_lt (half_pos hδ)
      refine ⟨max j1 j2, fun p _ hp1 hp2 => ?_⟩
      have hle : ∀ j ≤ max j1 j2, (1 : ℝ) / ((max j1 j2 : ℕ) + 2) ≤ 1 / (j + 2) := fun j hj =>
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hj 2)
      have h2 := hj1 p (hp1.trans_le (hle _ (le_max_left _ _)))
      have h3 : ‖(p.2 : ℂ) - 1‖ < δ / 2 :=
        (hp2.trans_le (hle _ (le_max_right _ _))).trans
          (lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by linarith)) hj2)
      have h4 := hnear p 1
      have h5 : dist (unplace (s x) p) 1 < δ := by
        rw [dist_eq_norm]
        linarith
      have := h (hunA p) h5
      rw [dist_eq_norm] at this
      exact this.le
    · intro j
      by_contra hcon
      push Not at hcon
      choose p _ hp1 hp2 hp3 using fun n : ℕ => hcon n n
      obtain ⟨e, -, φ, hφ, he⟩ := isCompact_univ.tendsto_subseq (x := fun n => ((p n).2 : Circle))
        fun _ => mem_univ _
      have hec : Tendsto (fun n => (((p (φ n)).2 : Circle) : ℂ)) atTop (𝓝 (e : ℂ)) :=
        (continuous_subtype_val.tendsto e).comp he
      have hen : ‖(e : ℂ)‖ = 1 := Circle.norm_coe e
      have he1 : 1 / ((j : ℝ) + 2) ≤ ‖(e : ℂ) - 1‖ :=
        ge_of_tendsto' (hec.sub_const 1).norm fun n => (hp2 (φ n)).le
      have hne1 : (e : ℂ) ≠ 1 := fun h => by
        rw [h, sub_self, norm_zero] at he1
        exact absurd he1 (not_le.2 (by positivity))
      -- the height of `e` on the right edge
      set y := toIocMod Real.two_pi_pos 0 (e : ℂ).arg with hy
      have hye : Complex.exp (y * Complex.I) = e := by
        have h1 : Circle.exp y = e := by
          have : Circle.exp y = Circle.exp (e : ℂ).arg := by
            rw [Circle.exp_eq_exp]
            refine ⟨-toIocDiv Real.two_pi_pos 0 (e : ℂ).arg, ?_⟩
            rw [hy, toIocMod, zsmul_eq_mul]
            push_cast
            ring
          rw [this, Circle.exp_arg]
        rw [← Circle.coe_exp, h1]
      have hyI : y ∈ Ioo 0 (2 * π) := by
        have h1 := toIocMod_mem_Ioc Real.two_pi_pos 0 (e : ℂ).arg
        rw [zero_add, ← hy] at h1
        refine ⟨h1.1, lt_of_le_of_ne h1.2 fun h => hne1 ?_⟩
        rw [← hye, h]
        push_cast
        exact Complex.exp_two_pi_mul_I
      obtain ⟨a', ha', hta⟩ := hfits y hyI
      have h1 := hlim y (cis a') hta
      rw [hye] at h1
      have hsn : Tendsto (fun n : ℕ => unplace (s x) (p (φ n))) atTop (𝓝[ann r] (e : ℂ)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => hunA _⟩
        have hu0 : Tendsto (fun n : ℕ => ((p (φ n)).1 : ℝ)) atTop (𝓝 0) :=
          squeeze_zero (fun n => (p (φ n)).1.2.1.le) (fun n => (hp1 (φ n)).le)
            (((tendsto_add_atTop_iff_nat 1).2 tendsto_one_div_add_atTop_nhds_zero_nat).comp
              hφ.tendsto_atTop |>.congr fun n => by simp only [Function.comp]; push_cast; ring_nf)
        have hr' : Tendsto (fun n : ℕ => ((Real.exp (-s x * (p (φ n)).1) : ℝ) : ℂ)) atTop (𝓝 1) := by
          have := ((Complex.continuous_ofReal.comp Real.continuous_exp).tendsto (-s x * 0)).comp
            (hu0.const_mul (-s x))
          rw [mul_zero, Function.comp_apply, Real.exp_zero, Complex.ofReal_one] at this
          exact this
        have := hr'.mul hec
        rwa [one_mul] at this
      have h2 : Tendsto (fun n => κ (p (φ n))) atTop (𝓝 1) := by
        refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
          (fun n => (hp3 (φ n)).le) ?_)
        exact (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop).congr fun n => rfl
      have h3 : cis a' = 1 := tendsto_nhds_unique (h1.comp hsn) h2
      have h4 : Circle.exp a' = 1 := Circle.ext (by rw [Circle.coe_exp]; exact h3)
      obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 h4
      have h5 : (0 : ℝ) < n := by
        have := ha'.1
        rw [hn] at this
        exact pos_of_mul_pos_left this Real.two_pi_pos.le
      have h6 : (n : ℝ) < 1 := by
        have := ha'.2
        rw [hn] at this
        exact lt_of_mul_lt_mul_right (by rwa [one_mul]) Real.two_pi_pos.le
      have h7 : (0 : ℤ) < n := by exact_mod_cast h5
      have h8 : n < (1 : ℤ) := by exact_mod_cast h6
      omega
  refine ⟨f, κ, ⟨hp, hdisk, hann⟩, ?_⟩
  set F : ℂ → ℂ := fun w => k (Complex.exp (w - s x)) with hF
  have hmemF : ∀ w ∈ strip (s x), Complex.exp (w - s x) ∈ ann r := by
    intro w hw
    have h1 : ‖Complex.exp (w - s x)‖ = Real.exp (w.re - s x) := by
      rw [Complex.norm_exp, Complex.sub_re, Complex.ofReal_re]
    refine ⟨?_, ?_⟩
    · rw [h1]
      exact Real.exp_lt_exp.2 (by linarith [hw.1])
    · rw [h1]
      exact Real.exp_lt_one_iff.2 (by linarith [hw.2])
  have heq : EqOn (sfun κ (s x)) F (strip (s x)) := fun w hw => by
    rw [sfun_eq hs]
    exact hkf (hmemF w hw)
  have hval : ∀ w ∈ strip (s x), value (m (pt (Complex.exp (w - s x)))) =
      value (f (ret (sfun κ (s x) w))) := by
    intro w hw
    have h1 : ‖k (Complex.exp (w - s x))‖ ≤ 1 := (mem_ball_zero_iff.1 (hkb _ (hmemF w hw))).le
    rw [show sfun κ (s x) w = k (Complex.exp (w - s x)) from heq hw, hfv, ret_of_mem h1, hDk _ (hmemF w hw)]
  refine ⟨fun y => ?_, hval⟩
  have hFd : DifferentiableOn ℂ F (strip (s x)) :=
    hkd.comp ((differentiableOn_id.sub_const _).cexp) hmemF
  have hF0 : ∀ w ∈ strip (s x), F w ≠ 0 := by
    intro w hw h
    have h1 : k (Complex.exp (w - s x)) ∈ ball (0 : ℂ) 1 \ K := hkim ▸ mem_image_of_mem k (hmemF w hw)
    have h2 : (0 : ℂ) ∈ K := ⟨mem_ball_self one_pos, by rw [hD0]; exact h0⟩
    exact h1.2 (by rw [show k (Complex.exp (w - s x)) = 0 from h]; exact h2)
  have hF1 : Tendsto F (𝓝[strip (s x)] (s x : ℂ)) (𝓝 1) := hbase
  have hFl : ∀ y : ℝ, ∃ v : ℂ, v ≠ 0 ∧
      Tendsto F (𝓝[strip (s x)] ((s x : ℂ) + y * Complex.I)) (𝓝 v) := by
    intro y
    set y0 := toIcoMod Real.two_pi_pos 0 y with hy0
    set n := toIcoDiv Real.two_pi_pos 0 y with hn
    have hy : y = y0 + n * (2 * π) := by
      rw [hy0, hn, toIcoMod, zsmul_eq_mul]
      ring
    have hper : ∀ v : ℂ, Tendsto F (𝓝[strip (s x)] ((s x : ℂ) + y0 * Complex.I)) (𝓝 v) →
        Tendsto F (𝓝[strip (s x)] ((s x : ℂ) + y * Complex.I)) (𝓝 v) := by
      intro v h
      set T : ℂ := (n : ℂ) * (2 * π * Complex.I) with hT
      have hTre : T.re = 0 := by simp [hT]
      have ht : Tendsto (fun w => w - T) (𝓝[strip (s x)] ((s x : ℂ) + y * Complex.I))
          (𝓝[strip (s x)] ((s x : ℂ) + y0 * Complex.I)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, mem_of_superset self_mem_nhdsWithin fun w hw => ?_⟩
        · have e : (s x : ℂ) + y0 * Complex.I = ((s x : ℂ) + y * Complex.I) - T := by
            rw [hy, hT]
            push_cast
            ring
          rw [e]
          exact ((continuous_sub_right T).tendsto _).mono_left nhdsWithin_le_nhds
        · show (w - T).re ∈ Ioo 0 (s x)
          rw [Complex.sub_re, hTre, sub_zero]
          exact hw
      refine (h.comp ht).congr fun w => ?_
      show k (Complex.exp (w - T - s x)) = k (Complex.exp (w - s x))
      rw [show w - T - (s x : ℂ) = (w - s x) - T by ring, Complex.exp_sub, hT,
        Complex.exp_int_mul_two_pi_mul_I, div_one]
    have h1 := toIcoMod_mem_Ico Real.two_pi_pos 0 y
    rw [zero_add, ← hy0] at h1
    rcases h1.1.eq_or_lt with h | h
    · refine ⟨1, one_ne_zero, hper 1 ?_⟩
      rw [← h]
      simpa using hF1
    · obtain ⟨a', -, hta⟩ := hfits y0 ⟨h, h1.2⟩
      exact ⟨cis a', Complex.exp_ne_zero _, hper _ hta⟩
  have hsd : DifferentiableOn ℂ (sfun κ (s x)) (strip (s x)) := hFd.congr heq
  have hcongr : ∀ (v q : ℂ), Tendsto F (𝓝[strip (s x)] q) (𝓝 v) →
      Tendsto (sfun κ (s x)) (𝓝[strip (s x)] q) (𝓝 v) := fun v q h =>
    h.congr' (mem_of_superset self_mem_nhdsWithin fun w hw => (heq hw).symm)
  rw [← edge_eq_approx hs hsd (fun w hw => heq hw ▸ hF0 w hw) (hcongr _ _ hF1)
    (fun y => by
      obtain ⟨v, hv, h⟩ := hFl y
      exact ⟨v, hv, hcongr _ _ h⟩) y]
  exact edge_congr heq y

end

/-- A normalized disk chart of the region left by two curves is a point of the good codes. -/
theorem exists_disk_code {X : Type*} [MeasurableSpace X] (a b : X → Curve) (x : X) (D : SphereMap)
    (hp : pole ∈ cut a b x) (hD0 : D (pt 0) = pt 0) (hD : Extended D disc (region a b x))
    (hre : 0 < (deriv (localCoord D) 0).re) (him0 : (deriv (localCoord D) 0).im = 0) :
    ∃ f : Maps, DiskGood a b x f ∧ ∀ w : N79_1Disk.Ball, f w = D (pt (w : ℂ)) := by
  have hDisc : disc = pt '' ball (0 : ℂ) 1 := by
    unfold disc
    congr 1
  have hpr : pole ∉ region a b x := fun h => (connectedComponentIn_subset _ _ h) hp
  have hfinite : ∀ q ∈ region a b x, pt (value q) = q := by
    intro q hq
    induction q using OnePoint.rec with
    | infty => exact (hpr hq).elim
    | coe w => rfl
  obtain ⟨⟨-, hRreg, hbij, hDc, hDd⟩, hDcl⟩ := hD
  -- the chart in the finite coordinate
  set g : ℂ → ℂ := localCoord D with hg
  set R : Set ℂ := pt ⁻¹' region a b x with hR
  have hmemD : ∀ z ∈ ball (0 : ℂ) 1, pt z ∈ disc := fun z hz => hDisc ▸ mem_image_of_mem pt hz
  have hDR : ∀ z ∈ ball (0 : ℂ) 1, D (pt z) ∈ region a b x := fun z hz => hbij.mapsTo (hmemD z hz)
  have hptg : ∀ z ∈ ball (0 : ℂ) 1, pt (g z) = D (pt z) := fun z hz => hfinite _ (hDR z hz)
  have hgd : DifferentiableOn ℂ g (ball 0 1) := fun z hz =>
    (hDd z (hmemD z hz) fun h => hpr (h ▸ hDR z hz)).differentiableWithinAt
  have hgi : InjOn g (ball 0 1) := by
    intro z hz w hw h
    have : D (pt z) = D (pt w) := by rw [← hptg z hz, ← hptg w hw, h]
    exact OnePoint.coe_injective (hbij.injOn (hmemD z hz) (hmemD w hw) this)
  have hgim : g '' ball 0 1 = R := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      show pt (g z) ∈ region a b x
      rw [hptg z hz]
      exact hDR z hz
    · intro hw
      obtain ⟨q, hq, hqw⟩ := hbij.surjOn hw
      rw [hDisc] at hq
      obtain ⟨z, hz, rfl⟩ := hq
      refine ⟨z, hz, ?_⟩
      show value (D (pt z)) = w
      rw [hqw]
      rfl
  -- the closed disc map
  have hclos : ∀ w : Ball, pt (w : ℂ) ∈ closure disc := by
    intro w
    have : (w : ℂ) ∈ closure (ball (0 : ℂ) 1) := by
      rw [closure_ball _ one_ne_zero]
      exact w.2
    rw [hDisc]
    exact image_closure_subset_closure_image continuous_pt (mem_image_of_mem pt this)
  set f : Maps := ⟨fun w => D (pt (w : ℂ)),
    hDcl.comp_continuous (continuous_pt.comp continuous_subtype_val) hclos⟩ with hf
  have hfv : ∀ w : Ball, f w = D (pt (w : ℂ)) := fun _ => rfl
  have hfc' : ∀ z : ℂ, ‖z‖ ≤ 1 → f (clamp z) = D (pt z) := fun z hz => by
    rw [hfv, clamp_of_mem (mem_closedBall_zero_iff.2 hz)]
  have hfval : ∀ z ∈ ball (0 : ℂ) 1, fval f z = g z := by
    intro z hz
    unfold fval
    rw [hfc' z (mem_ball_zero_iff.1 hz).le]
    rfl
  have hedge : ∀ z : Ball, ‖(z : ℂ)‖ = 1 → f z ∉ region a b x := by
    intro z hz hzr
    have hzR : value (f z) ∈ R := by
      show pt (value (f z)) ∈ region a b x
      rw [hfinite _ hzr]
      exact hzr
    rw [← hgim] at hzR
    obtain ⟨w, hw, hwz⟩ := hzR
    have hfw : f z = D (pt w) := by rw [← hfinite _ hzr, ← hwz, hptg w hw]
    -- points near `z` are sent near `f z`, so by points near `w`
    obtain ⟨d, hd, hdb⟩ : ∃ d > 0, ball w d ⊆ ball (0 : ℂ) 1 ∧ (z : ℂ) ∉ closedBall w d := by
      have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
      refine ⟨(1 - ‖w‖) / 2, by linarith, fun v hv => ?_, fun h => ?_⟩
      · rw [mem_ball, dist_eq_norm] at hv
        rw [mem_ball_zero_iff]
        have := norm_le_norm_add_norm_sub' v w
        linarith
      · rw [mem_closedBall, dist_eq_norm] at h
        have := norm_le_norm_add_norm_sub' (z : ℂ) w
        linarith
    have ho : IsOpen (g '' ball w d) := isOpen_image_of_injOn isOpen_ball hgd hgi isOpen_ball hdb.1
    have hopen : IsOpen (pt '' (g '' ball w d)) := OnePoint.isOpenEmbedding_coe.isOpenMap _ ho
    have hmemz : f z ∈ pt '' (g '' ball w d) := by
      refine ⟨g w, mem_image_of_mem g (mem_ball_self hd), ?_⟩
      rw [hptg w hw, hfw]
    have hev : ∀ᶠ v : Ball in 𝓝 z, f v ∈ pt '' (g '' ball w d) ∧ (v : ℂ) ∉ closedBall w d :=
      (f.continuous.continuousAt.eventually (hopen.mem_nhds hmemz)).and
        (continuous_subtype_val.continuousAt.eventually (isClosed_closedBall.isOpen_compl.mem_nhds hdb.2))
    obtain ⟨e, he, heb⟩ := Metric.eventually_nhds_iff.1 hev
    set t := min (e / 2) (1 / 2) with ht
    have ht0 : 0 < t := lt_min (half_pos he) (by norm_num)
    have ht1 : t ≤ e / 2 := min_le_left _ _
    have ht2 : t ≤ 1 / 2 := min_le_right _ _
    set v : ℂ := ((1 - t : ℝ) : ℂ) * z with hv
    have hvn : ‖v‖ = 1 - t := by
      rw [hv, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), hz, mul_one]
    have hvb : v ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, hvn]
      linarith
    have hvd : dist (⟨v, ball_subset_closedBall hvb⟩ : Ball) z < e := by
      rw [Subtype.dist_eq, dist_eq_norm]
      have : v - z = -((t : ℂ) * z) := by rw [hv]; push_cast; ring
      rw [this, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le, hz, mul_one]
      linarith
    obtain ⟨⟨q, ⟨u, hu, huq⟩, hqv⟩, hvw⟩ := heb hvd
    have h1 : D (pt u) = D (pt v) := by
      rw [← hptg u (hdb.1 hu), huq, hqv]
      rfl
    have h2 : u = v := OnePoint.coe_injective (hbij.injOn (hmemD u (hdb.1 hu)) (hmemD v hvb) h1)
    exact hvw (ball_subset_closedBall (h2 ▸ hu))
  have hdisk : DiskGood a b x f := by
    refine ⟨?_, ?_, hedge, ?_, ?_, ?_⟩
    · rw [hfc' 0 (by simp), hD0]
    · intro z hz
      exact connectedComponentIn_subset _ _ (hDR z (mem_ball_zero_iff.2 hz))
    · intro z w hz hw h
      have := hbij.injOn (hmemD z (mem_ball_zero_iff.2 hz)) (hmemD w (mem_ball_zero_iff.2 hw)) h
      exact Subtype.ext (OnePoint.coe_injective this)
    · intro i hi n
      obtain ⟨l, hl⟩ := exists_poly_approx hgd (isCompact_closedBall (centre i) (i.2 : ℝ)) hi
        (ε := 1 / (n + 1)) (by positivity)
      refine ⟨l, fun z _ => ?_⟩
      rw [hfval _ (hi z.2)]
      exact hl _ z.2
    · refine ⟨deriv g 0, ?_, hre, him0⟩
      have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
      have hg0 : g 0 = 0 := by
        show value (D (pt 0)) = 0
        rw [hD0]
        rfl
      have hDa : HasDerivAt g (deriv g 0) 0 := (hgd.differentiableAt (isOpen_ball.mem_nhds h00)).hasDerivAt
      have h2 : ∀ n : ℕ, ((n : ℂ) + 2) ≠ 0 := fun n => by
        have : ((n + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
        exact_mod_cast this
      have hmem : ∀ n : ℕ, (1 / ((n : ℂ) + 2)) ∈ ball (0 : ℂ) 1 := by
        intro n
        rw [mem_ball_zero_iff, norm_div, norm_one]
        have : ‖(n : ℂ) + 2‖ = (n : ℝ) + 2 := by
          have h : (n : ℂ) + 2 = ((n + 2 : ℕ) : ℂ) := by push_cast; ring
          rw [h, Complex.norm_natCast]
          push_cast
          ring
        rw [this, div_lt_one (by positivity)]
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      have ht : Tendsto (fun n : ℕ => 1 / ((n : ℂ) + 2)) atTop (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => one_div_ne_zero (h2 n)⟩
        refine ((tendsto_add_atTop_iff_nat 1).2 tendsto_one_div_add_atTop_nhds_zero_nat).congr fun n => ?_
        push_cast
        ring_nf
      refine (hDa.tendsto_slope.comp ht).congr fun n => ?_
      have := h2 n
      rw [hfval _ (hmem n)]
      simp only [Function.comp, slope_def_field, hg0, sub_zero]
      field_simp
  exact ⟨f, hdisk, hfv⟩

end IGBlueprint.Lib.N79_1RingMarked

end File_N79_1RingMarked

/-! ## The logarithm of a marked cut is measurable in the pair (cut, point) -/

section File_LogPointMeas

namespace IGBlueprint.CutPoint

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Metric Filter TopologicalSpace IGBlueprint IGBlueprint.Lib
  IGBlueprint.Lib.N79_1Cross IGBlueprint.Lib.N79_1Disk IGBlueprint.Lib.N79_1RingCode
open scoped NNReal ENNReal Real Classical Topology

attribute [local instance] sph_borel IGBlueprint.Lib.CurveBorel.sphMetric IGBlueprint.Lib.CurveBorel.sph_secondCountable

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

theorem measurable_value : Measurable (value : Sph → ℂ) := by
  refine measurable_of_continuousOn_compl_singleton (OnePoint.infty : Sph) ?_
  intro p hp
  induction p using OnePoint.rec with
  | infty => exact (hp rfl).elim
  | coe z => exact (OnePoint.continuousAt_coe.2 (show ContinuousAt (fun z : ℂ => z) z from
      continuousAt_id)).continuousWithinAt

/-- The value of the disk map at the coded point depends measurably on the parameter and the point. -/
theorem exists_point_code {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {a b c : X → Curve} {s : X → ℝ}
    (ha : Measurable a) (hb : Measurable b) (hc : Measurable c) (hs : Measurable s) :
    ∃ θ : X × ℂ → ℂ, Measurable θ ∧ ∀ x (f : Maps) (κ : Code), (x, f, κ) ∈ Graph a b c s →
      ∀ w, θ (x, w) = value (f (ret (sfun κ (s x) w))) := by
  have := maps_standard
  have := code_standard
  have hG := measurableSet_graph ha hb hc hs
  have : StandardBorelSpace (Graph a b c s) := hG.standardBorel
  have hinj : Function.Injective fun q : Graph a b c s => q.1.1 := by
    rintro ⟨⟨x, f, κ⟩, h⟩ ⟨⟨x', f', κ'⟩, h'⟩ he
    have hx : x = x' := he
    subst hx
    have hf := diskGood_unique h.1 h.2.1 h'.2.1
    subst hf
    have hk := annGood_unique h.2.2 h'.2.2
    subst hk
    rfl
  have hemb : MeasurableEmbedding fun q : Graph a b c s => q.1.1 :=
    (measurable_fst.comp measurable_subtype_coe).measurableEmbedding hinj
  have hprod := hemb.prodMap (MeasurableEmbedding.id : MeasurableEmbedding (id : ℂ → ℂ))
  have hE : Measurable fun q : Graph a b c s × ℂ =>
      value (q.1.1.2.1 (ret (sfun q.1.1.2.2 (s q.1.1.1) q.2))) := by
    have hsx : Measurable fun q : Graph a b c s × ℂ => s q.1.1.1 :=
      hs.comp (measurable_fst.comp (measurable_subtype_coe.comp measurable_fst))
    have hκ : Measurable fun q : Graph a b c s × ℂ => q.1.1.2.2 :=
      measurable_snd.comp (measurable_snd.comp (measurable_subtype_coe.comp measurable_fst))
    have hf : Measurable fun q : Graph a b c s × ℂ => q.1.1.2.1 :=
      measurable_fst.comp (measurable_snd.comp (measurable_subtype_coe.comp measurable_fst))
    have hsfun : Measurable fun q : Graph a b c s × ℂ => sfun q.1.1.2.2 (s q.1.1.1) q.2 := by
      have hev : Measurable fun p : Code × Dom => p.1 p.2 := continuous_eval.measurable
      have hproj : Measurable proj := by
        classical
        have h := Measurable.dite (s := Ioo (0 : ℝ) 1) (f := fun u : Ioo (0 : ℝ) 1 => u)
          (g := fun _ : ((Ioo (0 : ℝ) 1)ᶜ : Set ℝ) => (⟨1 / 2, by norm_num, by norm_num⟩ : Ioo (0 : ℝ) 1))
          measurable_id measurable_const measurableSet_Ioo
        unfold proj
        convert h
      exact hev.comp (hκ.prodMk ((hproj.comp (measurable_const.sub
        ((Complex.measurable_re.comp measurable_snd).div hsx))).prodMk
        (Circle.exp.continuous.measurable.comp (Complex.measurable_im.comp measurable_snd))))
    have hev : Measurable fun p : Maps × N79_1Disk.Ball => p.1 p.2 := continuous_eval.measurable
    exact measurable_value.comp (hev.comp (hf.prodMk (continuous_ret.measurable.comp hsfun)))
  refine ⟨Function.extend (Prod.map (fun q : Graph a b c s => q.1.1) id)
    (fun q => value (q.1.1.2.1 (ret (sfun q.1.1.2.2 (s q.1.1.1) q.2)))) (fun _ => 0),
    hprod.measurable_extend hE measurable_const, fun x f κ h w => ?_⟩
  exact hprod.injective.extend_apply _ _ (⟨(x, f, κ), h⟩, w)

/-- The tip line starts at the seed, so the seed is in the hull of the stub. -/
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

/-- The logarithm of a marked cut is read from a measurable function of the pair (cut, point). -/
theorem logPoint_measurable : ∃ Λ : AnnularCut × ℂ → ℂ, Measurable Λ ∧
    ∀ J : AnnularCut, J.marked → ∀ w ∈ J.openStrip, value (J.logPoint w) = Λ (J, w) := by
  have := cut_standard
  have h1 : Measurable (fun I : AnnularCut => (I.outer, I.stub, I.time, I.modulus, I.driver, I.force)) :=
    comap_measurable _
  have h2 : Measurable (fun M : OuterObservation =>
      (M.paths, M.receiverEnds, M.jumps, M.offsets, M.seeds, M.spots)) := comap_measurable _
  have hp : Measurable (fun I : AnnularCut => I.outer.paths) := h2.fst.comp h1.fst
  obtain ⟨θ, hθ, h⟩ := exists_point_code (X := AnnularCut) (a := fun I => I.outer.paths.1)
    (b := fun I => I.outer.paths.2) (c := fun I => I.stub) (s := fun I => I.modulus) hp.fst hp.snd h1.snd.fst
    h1.snd.snd.snd.fst
  refine ⟨θ, hθ, fun J hJ w hw => ?_⟩
  obtain ⟨hgood, hfill, hfc, hs, hm, -, -, -, hfits⟩ := id hJ
  obtain ⟨hg1, -, h0, hD, hre, him, -⟩ := hgood
  have hpole : pole ∈ N79_1Disk.cut (fun I : AnnularCut => I.outer.paths.1) (fun I => I.outer.paths.2) J :=
    Or.inl ⟨1, ⟨zero_le_one, le_rfl⟩, hg1⟩
  obtain ⟨f, κ, hG, -, hval⟩ := IGBlueprint.Lib.N79_1RingMarked.exists_code (fun I : AnnularCut => I.outer.paths.1)
    (fun I => I.outer.paths.2) (fun I => I.stub) (fun I => I.modulus) J J.outer.diskChart J.map hpole h0 hD
    hre him hs (zero_mem_fill J hJ) hfill hfc hm hfits.1 hfits.2.2
  rw [h J f κ hG w]
  exact hval w hw

end IGBlueprint.CutPoint

end File_LogPointMeas

/-! ## The exterior map of the stub, read measurably -/

section File_CutExterior

namespace IGBlueprint.CutPoint

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Metric Filter TopologicalSpace IGBlueprint IGBlueprint.Lib
  IGBlueprint.Lib.N79_1Cross IGBlueprint.Lib.N79_1Disk IGBlueprint.Lib.N79_1RingCode
open scoped NNReal ENNReal Real Classical Topology

attribute [local instance] sph_borel IGBlueprint.Lib.CurveBorel.sphMetric IGBlueprint.Lib.CurveBorel.sph_secondCountable

noncomputable section

/-- The inverted stub: it cuts off the image of the exterior domain. -/
def flipStub (J : AnnularCut) : Curve := J.stub.map invert

theorem measurable_flipStub : Measurable flipStub := by
  have h1 : Measurable (fun I : AnnularCut => (I.outer, I.stub, I.time, I.modulus, I.driver, I.force)) :=
    comap_measurable _
  exact (IGBlueprint.Lib.N61_1.measurable_cmap IGBlueprint.Lib.SphereTopology.continuous_invert).comp h1.snd.fst

/-- The disk coordinate of a point of the exterior of the stub is a measurable function of the cut and the point. -/
theorem exists_exterior_code : ∃ Θ : AnnularCut × ℂ → ℂ, Measurable Θ ∧
    ∀ (J : AnnularCut) (f : Maps) (u z : ℂ), pole ∈ cut flipStub flipStub J → DiskGood flipStub flipStub J f →
      ‖u‖ < 1 → f (ret u) = invert (pt z) → Θ (J, z) = u := by
  have := cut_standard
  have := maps_standard
  set G : Set (AnnularCut × Maps × ℂ × ℂ) := {q | (pole ∈ cut flipStub flipStub q.1 ∧
    DiskGood flipStub flipStub q.1 q.2.1) ∧ ‖q.2.2.2‖ < 1 ∧ q.2.1 (ret q.2.2.2) = invert (pt q.2.2.1)} with hGdef
  have hG : MeasurableSet G := by
    have h1 : MeasurableSet {q : AnnularCut × Maps × ℂ × ℂ | pole ∈ cut flipStub flipStub q.1 ∧
        DiskGood flipStub flipStub q.1 q.2.1} :=
      (show Measurable fun q : AnnularCut × Maps × ℂ × ℂ => (q.1, q.2.1) from
        measurable_fst.prodMk (measurable_fst.comp measurable_snd))
        (measurableSet_good measurable_flipStub measurable_flipStub)
    have h2 : MeasurableSet {q : AnnularCut × Maps × ℂ × ℂ | ‖q.2.2.2‖ < 1} :=
      measurableSet_lt (measurable_snd.comp (measurable_snd.comp measurable_snd)).norm measurable_const
    have hf : Measurable fun q : AnnularCut × Maps × ℂ × ℂ => q.2.1 := measurable_fst.comp measurable_snd
    have hu : Measurable fun q : AnnularCut × Maps × ℂ × ℂ => ret q.2.2.2 :=
      continuous_ret.measurable.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
    have hev : Measurable fun p : Maps × N79_1Disk.Ball => p.1 p.2 := continuous_eval.measurable
    have h3 : Measurable fun q : AnnularCut × Maps × ℂ × ℂ => q.2.1 (ret q.2.2.2) := hev.comp (hf.prodMk hu)
    have h4 : Measurable fun q : AnnularCut × Maps × ℂ × ℂ => invert (pt q.2.2.1) :=
      (IGBlueprint.Lib.SphereTopology.continuous_invert.comp continuous_pt).measurable.comp
        (measurable_fst.comp (measurable_snd.comp measurable_snd))
    have h5 : MeasurableSet {q : AnnularCut × Maps × ℂ × ℂ | q.2.1 (ret q.2.2.2) = invert (pt q.2.2.1)} :=
      (h3.prodMk h4) isClosed_diagonal.measurableSet
    exact h1.inter (h2.inter h5)
  have : StandardBorelSpace G := hG.standardBorel
  have hinj : Function.Injective fun q : G => (q.1.1, q.1.2.2.1) := by
    rintro ⟨⟨J, f, z, u⟩, h⟩ ⟨⟨J', f', z', u'⟩, h'⟩ he
    obtain ⟨hJ, hz⟩ := Prod.mk.inj he
    dsimp only at hJ hz
    subst hJ
    subst hz
    have hf : f = f' := diskGood_unique h.1.1 h.1.2 h'.1.2
    subst hf
    have hu : ‖u‖ < 1 := h.2.1
    have hu' : ‖u'‖ < 1 := h'.2.1
    have h1 : f (ret u) = f (ret u') := h.2.2.trans h'.2.2.symm
    have h2 := h.1.2.inj (ret u) (ret u') (by rw [ret_of_mem hu.le]; exact hu)
      (by rw [ret_of_mem hu'.le]; exact hu') h1
    have h3 : u = u' := by
      have := congrArg (fun v : N79_1Disk.Ball => (v : ℂ)) h2
      simpa only [ret_of_mem hu.le, ret_of_mem hu'.le] using this
    subst h3
    rfl
  have hemb : MeasurableEmbedding fun q : G => (q.1.1, q.1.2.2.1) :=
    ((measurable_fst.comp measurable_subtype_coe).prodMk (measurable_fst.comp (measurable_snd.comp
      (measurable_snd.comp measurable_subtype_coe)))).measurableEmbedding hinj
  have hE : Measurable fun q : G => q.1.2.2.2 :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_subtype_coe))
  refine ⟨Function.extend (fun q : G => (q.1.1, q.1.2.2.1)) (fun q => q.1.2.2.2) (fun _ => 0),
    hemb.measurable_extend hE measurable_const, fun J f u z hp hf hu he => ?_⟩
  exact hemb.injective.extend_apply _ _ ⟨(J, f, z, u), ⟨hp, hf⟩, hu, he⟩

theorem value_invert (p : Sph) : value (invert p) = (value p)⁻¹ := by
  induction p using OnePoint.rec with
  | infty =>
    show value (pt 0) = (0 : ℂ)⁻¹
    rw [inv_zero]
    rfl
  | coe w =>
    show value (invert (pt w)) = w⁻¹
    by_cases hw : w = 0
    · rw [hw, IGBlueprint.Lib.SphereTopology.invert_pt_zero, inv_zero]
      rfl
    · rw [IGBlueprint.Lib.SphereTopology.invert_pt_of_ne hw]
      rfl

theorem disc_eq_ball : disc = pt '' ball (0 : ℂ) 1 := by
  unfold disc
  congr 1

/-- A generated ray, seen from the cut whose stub is its prefix: the inverted exterior map is a normalized disk chart
of the region cut off by the inverted stub. -/
theorem exterior_disk (J : AnnularCut) (e : PlaneRay) (he : e.generated) (hs : J.stub = e.prefixTo J.time) :
    pole ∈ cut flipStub flipStub J ∧ J.stub.trace = pt '' e.trace J.time ∧
    BijOn (e.inv J.time) disc (unboundedComp (e.trace J.time)) ∧
    DifferentiableOn ℂ (localCoord (invert ∘ e.inv J.time)) (ball (0 : ℂ) 1) ∧
    ∃ f : Maps, DiskGood flipStub flipStub J f ∧
      ∀ u : ℂ, ‖u‖ < 1 → f (ret u) = invert (e.inv J.time (pt u)) := by
  set K := e.trace J.time with hK
  set F := e.inv J.time with hF
  have hrec : reciprocalDisk K J.time F := ((he J.time).2.2.2 J.time le_rfl).2.1.1
  obtain ⟨⟨⟨hU, hV, hbij, hFc, hFd⟩, hFcl⟩, hF0, hFder⟩ := hrec
  have htr : J.stub.trace = pt '' K := by
    rw [hs]
    exact IGBlueprint.Lib.N27_1.PrefixState.trace_prefixTo he _
  have h0K : (0 : ℂ) ∈ K := mem_insert _ _
  have hflip : (flipStub J).trace = invert '' (pt '' K) := by
    rw [flipStub, IGBlueprint.Lib.N7_1C.trace_map _ IGBlueprint.Lib.SphereTopology.continuous_invert, htr]
  have hcut : cut flipStub flipStub J = invert '' (pt '' K) := by
    show (flipStub J).trace ∪ (flipStub J).trace = _
    rw [union_self, hflip]
  have hpole : pole ∈ cut flipStub flipStub J := by
    rw [hcut]
    exact ⟨pt 0, mem_image_of_mem pt h0K, IGBlueprint.Lib.SphereTopology.invert_pt_zero⟩
  have hreg : region flipStub flipStub J = invert '' unboundedComp K := by
    have hx : pole ∈ (pt '' K)ᶜ := by
      rintro ⟨w, -, hw⟩
      exact OnePoint.coe_ne_infty w hw
    have hc : (invert '' (pt '' K))ᶜ = IGBlueprint.Lib.SphereTopology.invertHomeo '' (pt '' K)ᶜ :=
      (IGBlueprint.Lib.SphereTopology.invertHomeo.image_compl _).symm
    show connectedComponentIn (cut flipStub flipStub J)ᶜ (pt 0) = invert '' connectedComponentIn (pt '' K)ᶜ pole
    rw [hcut, hc]
    exact (IGBlueprint.Lib.SphereTopology.invertHomeo.image_connectedComponentIn hx).symm
  have hne : ∀ w ∈ ball (0 : ℂ) 1, F (pt w) ≠ pt 0 := by
    intro w hw h
    have hm : F (pt w) ∈ unboundedComp K := hbij.mapsTo (disc_eq_ball ▸ mem_image_of_mem pt hw)
    exact (connectedComponentIn_subset _ _ hm) (h ▸ mem_image_of_mem pt h0K)
  have hlc : localCoord (invert ∘ F) = fun w => (localCoord F w)⁻¹ := funext fun w => value_invert _
  have hmemD : ∀ w ∈ ball (0 : ℂ) 1, pt w ∈ disc := fun w hw => disc_eq_ball ▸ mem_image_of_mem pt hw
  have hDc : ContinuousOn (invert ∘ F) disc :=
    IGBlueprint.Lib.SphereTopology.continuous_invert.comp_continuousOn hFc
  have hoff : ∀ w ∈ ball (0 : ℂ) 1, w ≠ 0 → DifferentiableAt ℂ (localCoord (invert ∘ F)) w := by
    intro w hw hw0
    have hp : F (pt w) ≠ pole := by
      intro h
      have h0 : pt w = pt 0 := hbij.injOn (hmemD w hw) (hmemD 0 (mem_ball_self one_pos)) (h.trans hF0.symm)
      exact hw0 (OnePoint.coe_injective h0)
    have hv : localCoord F w ≠ 0 := by
      intro h
      apply hne w hw
      have h' : value (F (pt w)) = 0 := h
      have : ∀ q : Sph, q ≠ pole → value q = 0 → q = pt 0 := by
        intro q hq hq0
        induction q using OnePoint.rec with
        | infty => exact (hq rfl).elim
        | coe z =>
          have hz : z = 0 := hq0
          rw [hz]
          rfl
      exact this _ hp h'
    rw [hlc]
    exact (hFd w (hmemD w hw) hp).inv hv
  have hdiff : DifferentiableOn ℂ (localCoord (invert ∘ F)) (ball (0 : ℂ) 1) := by
    refine (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))).1 ⟨fun w hw => ?_, ?_⟩
    · exact (hoff w hw.1 hw.2).differentiableWithinAt
    · have hopen : IsOpen disc := hU.1
      have h1 : ContinuousAt (invert ∘ F) (pt 0) :=
        hDc.continuousAt (hopen.mem_nhds (hmemD 0 (mem_ball_self one_pos)))
      have h2 : ContinuousAt (fun w : ℂ => (invert ∘ F) (pt w)) 0 :=
        ContinuousAt.comp (g := invert ∘ F) (f := pt) h1 continuous_pt.continuousAt
      have h3 : (invert ∘ F) (pt 0) = pt 0 := by
        show invert (F (pt 0)) = pt 0
        rw [hF0]
        rfl
      have h4 : ContinuousAt value (pt 0) :=
        (OnePoint.continuousAt_coe.2 (show ContinuousAt (fun z : ℂ => z) 0 from continuousAt_id))
      exact ContinuousAt.comp (g := value) (f := fun w : ℂ => (invert ∘ F) (pt w)) (by rw [h3]; exact h4) h2
  have hD : Extended (invert ∘ F) disc (region flipStub flipStub J) := by
    rw [hreg]
    refine ⟨⟨hU, ⟨IGBlueprint.Lib.SphereTopology.invertHomeo.isOpenMap _ hV.1,
      hV.2.image _ IGBlueprint.Lib.SphereTopology.continuous_invert.continuousOn⟩, ?_, hDc, ?_⟩,
      IGBlueprint.Lib.SphereTopology.continuous_invert.comp_continuousOn hFcl⟩
    · exact (IGBlueprint.Lib.SphereTopology.invertHomeo.injective.injOn.bijOn_image).comp hbij
    · intro z hz _
      rw [disc_eq_ball] at hz
      obtain ⟨w, hw, hwz⟩ := hz
      have hwz' : w = z := OnePoint.coe_injective hwz
      exact hdiff.differentiableAt (isOpen_ball.mem_nhds (hwz' ▸ hw))
  have hD0 : (invert ∘ F) (pt 0) = pt 0 := by
    show invert (F (pt 0)) = pt 0
    rw [hF0]
    rfl
  have hre : 0 < (deriv (localCoord (invert ∘ F)) 0).re := by
    rw [hFder, Complex.ofReal_re]
    exact Real.exp_pos _
  have him : (deriv (localCoord (invert ∘ F)) 0).im = 0 := by
    rw [hFder, Complex.ofReal_im]
  obtain ⟨f, hf, hfv⟩ := IGBlueprint.Lib.N79_1RingMarked.exists_disk_code flipStub flipStub J (invert ∘ F) hpole
    hD0 hD hre him
  refine ⟨hpole, htr, hbij, hdiff, f, hf, fun u hu => ?_⟩
  rw [hfv, ret_of_mem hu.le]
  rfl

end

end IGBlueprint.CutPoint

end File_CutExterior

/-! ## The reference word of a cut -/

section File_CutWord

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace Metric IGBlueprint.Lib.CurveBorel
open scoped NNReal ENNReal Real Classical

attribute [local instance] IGBlueprint.Lib.N79_1Cross.sph_borel IGBlueprint.Lib.CurveBorel.sphMetric
  IGBlueprint.Lib.CurveBorel.sph_secondCountable

/-! ### copied word for word from s4, `QLinesRoot.lean` (cef98db4dcf6; unchanged in d02d1c0fe705) -/

namespace IGBlueprint.QLines

def ReadsTip (I : AnnularCut) (e : PlaneRay) : Prop :=
  Tendsto (fun w => value (e.j I.time (I.logPoint w))) (𝓝[I.openStrip] ((I.driver : ℂ) * Complex.I))
    (𝓝 (cis (e.w I.time)))

/-- a ray of which the stub is a prefix and which reads the tip at `driver` -/
def refRay (I : AnnularCut) : PlaneRay :=
  Classical.epsilon fun e : PlaneRay => e.generated ∧ I.stub = e.prefixTo I.time ∧ ReadsTip I e

/-- from the strip to the exterior disk of the stub -/
def stubMap (I : AnnularCut) (w : ℂ) : ℂ := value ((refRay I).j I.time (I.logPoint w))

/-- continuous argument of `stubMap`, equal to the driver's angle at the tip -/
def refArg (I : AnnularCut) : ℂ → ℝ :=
  Classical.epsilon fun a : ℂ → ℝ => ContinuousOn a I.openStrip ∧ (∀ w ∈ I.openStrip, ArgOf (a w) (stubMap I w)) ∧
    Tendsto a (𝓝[I.openStrip] ((I.driver : ℂ) * Complex.I)) (𝓝 ((refRay I).w I.time))

/-- the angle of the force point in the exterior disk -/
def refForce (I : AnnularCut) : ℝ := limUnder (𝓝[I.openStrip] ((I.force : ℂ) * Complex.I)) (refArg I)

/-- the word of the radial reference: the tip and the force point of the cut, read in the exterior disk -/
def refWord (p : PairParameters) (I : AnnularCut) : CircleWord :=
  CircleWord.reciprocal ((refRay I).w I.time) (refForce I) p.ρ

end IGBlueprint.QLines

/-! ### new words -/

namespace IGBlueprint.CutRoute

open IGBlueprint IGBlueprint.QLines

/-- `A` is the tip of the radial path `r` up to the time `t`, read back in the strip of `I` (s4's `RefPath` up to a
time instead of up to a level) -/
def RadialArc (I : AnnularCut) (r : Radial) (t : ℝ≥0) (A : Curve) : Prop :=
  0 < t ∧ ∃ Pt : ℝ≥0 → ℂ, ContinuousOn Pt (Icc 0 t) ∧ InjOn Pt (Icc 0 t) ∧
    (∀ u ≤ t, (Pt u).re ∈ Ico 0 I.modulus ∧ (0 < (Pt u).re → Pt u ∈ I.openStrip ∧ stubMap I (Pt u) = radialTip r.W u ∧
      refArg I (Pt u) = (IGBlueprint.Lib.N23_1.radialCoverTip r.W u).re)) ∧
    (∀ u ≤ t, ‖radialTip r.W u‖ < 1 → 0 < (Pt u).re) ∧
    Continuous (IGBlueprint.Lib.N23_1.radialCoverTip r.W) ∧ A = Curve.ofFun fun s => pt (Pt (s.toNNReal * t))

/-- `J` is the cut of modulus `s` obtained from `I` by growing along the radial path `r` up to the time `t` -/
def CutAt (I : AnnularCut) (s : ℝ) (r : Radial) (t : ℝ≥0) (J : AnnularCut) : Prop :=
  ∃ A : Curve, RadialArc I r t A ∧ J.outer = I.outer ∧ J.marked ∧ J.modulus = s ∧ J.time > I.time ∧
    I.stub.StrictPrefix J.stub ∧ J.stub = I.stub.join (A.map (I.logPoint ∘ value)) ∧ I.grownAlong A J

/-- `τ` is a stopping time of the radial reference of `I` at which the grown cut has modulus `s` -/
def CutTime (p : PairParameters) (I : AnnularCut) (s : ℝ) (τ : Radial → ℝ≥0) : Prop :=
  RecordStop (radial p.q 0 (refWord p I)) Radial.past τ ∧
    ∀ᵐ r ∂radial p.q 0 (refWord p I), (τ r : ℝ≥0∞) < r.life ∧ ∃ J : AnnularCut, CutAt I s r (τ r) J

/-- the value of `Radial.record`: the time, the past, the word at that time -/
abbrev StateRec : Type := ℝ≥0 × (Angle × (ℕ → Angle) × ℝ≥0∞) × CircleWord

/-- the same word with all lifts moved by `n` turns -/
def shiftWord (n : ℤ) (a : CircleWord) : CircleWord :=
  ⟨a.w + n * (2 * π), a.data.map fun x => (x.1 + n * (2 * π), x.2)⟩

/-- **CutJ.** The grown cut is a measurable function of the stopped record of the radial path, and its reference word
is, up to whole turns, a measurable function of the cut. (`refRay` is a choice, so `refWord` itself need not be
measurable.) -/
def CutJ (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, I.marked → I.separated → ∀ s ∈ Ioo 0 I.modulus, ∀ τ : Radial → ℝ≥0, CutTime p I s τ →
    ∃ (G : StateRec → AnnularCut) (W : AnnularCut → CircleWord), Measurable G ∧ Measurable W ∧
      ∀ᵐ r ∂radial p.q 0 (refWord p I), CutAt I s r (τ r) (G (r.record (refWord p I) (τ r))) ∧
        ((G (r.record (refWord p I) (τ r))).separated →
          ∃ n : ℤ, refWord p (G (r.record (refWord p I) (τ r))) =
            shiftWord n (W (G (r.record (refWord p I) (τ r)))))

/-! ### root: `CutJ` from four named parts -/

/-- The stub of the grown cut is a measurable function of the stopped record. -/
def CutStubMeas (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, I.marked → I.separated → ∀ s ∈ Ioo 0 I.modulus, ∀ τ : Radial → ℝ≥0, CutTime p I s τ →
    ∃ S : StateRec → Curve, Measurable S ∧
      ∀ᵐ r ∂radial p.q 0 (refWord p I), ∀ J : AnnularCut, CutAt I s r (τ r) J →
        J.stub = S (r.record (refWord p I) (τ r))

/-- The capacity of a prefix of a generated ray is a measurable function of the prefix. -/
def CapTimeMeas : Prop :=
  ∃ T : Curve → ℝ, Measurable T ∧ ∀ e : PlaneRay, e.generated → ∀ t : ℝ, T (e.prefixTo t) = t

/-- The driver and the force mark of a grown cut are measurable functions of the stopped record. -/
def CutMarksMeas (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, I.marked → I.separated → ∀ s ∈ Ioo 0 I.modulus, ∀ τ : Radial → ℝ≥0, CutTime p I s τ →
    ∃ D F : StateRec → ℝ, Measurable D ∧ Measurable F ∧
      ∀ᵐ r ∂radial p.q 0 (refWord p I), ∃ J : AnnularCut, CutAt I s r (τ r) J ∧
        J.driver = D (r.record (refWord p I) (τ r)) ∧ J.force = F (r.record (refWord p I) (τ r))

/-- The reference word of the grown cut is, up to whole turns, a measurable function of the cut. -/
def CutWordMeas (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, I.marked → I.separated → ∀ s ∈ Ioo 0 I.modulus, ∀ τ : Radial → ℝ≥0, CutTime p I s τ →
    ∃ W : AnnularCut → CircleWord, Measurable W ∧
      ∀ᵐ r ∂radial p.q 0 (refWord p I), ∀ J : AnnularCut, CutAt I s r (τ r) J → J.separated →
        ∃ n : ℤ, refWord p J = shiftWord n (W J)

/-! ### The words of the marked cuts -/

/-- A continuous function into the plane without zeros on the strip has a continuous argument, and one can ask it to
tend at a boundary point to any argument of the limit. -/
theorem exists_argument {m : ℝ} {g : ℂ → ℂ} (hg : ContinuousOn g {w : ℂ | w.re ∈ Ioo 0 m}) (hm : 0 < m)
    (h0 : ∀ w ∈ {w : ℂ | w.re ∈ Ioo 0 m}, g w ≠ 0) (y x : ℝ)
    (ht : Tendsto g (𝓝[{w : ℂ | w.re ∈ Ioo 0 m}] ((y : ℂ) * Complex.I)) (𝓝 (cis x))) :
    ∃ a : ℂ → ℝ, ContinuousOn a {w : ℂ | w.re ∈ Ioo 0 m} ∧ (∀ w ∈ {w : ℂ | w.re ∈ Ioo 0 m}, ArgOf (a w) (g w)) ∧
      Tendsto a (𝓝[{w : ℂ | w.re ∈ Ioo 0 m}] ((y : ℂ) * Complex.I)) (𝓝 x) := by
  set S : Set ℂ := {w : ℂ | w.re ∈ Ioo 0 m} with hS
  have hSc : Convex ℝ S := (convex_Ioo 0 m).linear_preimage Complex.reLm
  have hSo : IsOpen S := isOpen_Ioo.preimage Complex.continuous_re
  have hSne : S.Nonempty := ⟨((m / 2 : ℝ) : ℂ), by
    show ((m / 2 : ℝ) : ℂ).re ∈ Ioo 0 m
    rw [Complex.ofReal_re]
    exact ⟨by linarith, by linarith⟩⟩
  have : ContractibleSpace S := hSc.contractibleSpace hSne
  have : LocallyPathConnectedSpace S := hSo.locallyPathConnectedSpace
  -- the point of the circle
  have hn : ∀ w : S, ‖g w‖ ≠ 0 := fun w => norm_ne_zero_iff.2 (h0 w w.2)
  have hunit : ∀ w : S, g w / (‖g w‖ : ℂ) ∈ Metric.sphere (0 : ℂ) 1 := by
    intro w
    rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, norm_norm, div_self (hn w)]
  have hgS : Continuous fun w : S => g w := continuousOn_iff_continuous_restrict.1 hg
  let h : C(S, Circle) := ⟨fun w => ⟨g w / (‖g w‖ : ℂ), hunit w⟩, by
    refine Continuous.subtype_mk (hgS.div (Complex.continuous_ofReal.comp hgS.norm) fun w => ?_) _
    exact Complex.ofReal_ne_zero.2 (hn w)⟩
  obtain ⟨w0, hw0⟩ := hSne
  obtain ⟨t0, ht0⟩ := Circle.exp_surjective (h ⟨w0, hw0⟩)
  obtain ⟨A, ⟨-, hA⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts h ⟨w0, hw0⟩ t0 ht0
  have hAexp : ∀ w : S, cis (A w) = g w / (‖g w‖ : ℂ) := by
    intro w
    have := congrArg (fun z : Circle => (z : ℂ)) (congrFun hA w)
    exact this
  -- near the boundary point
  set p : ℂ := (y : ℂ) * Complex.I with hp
  have hx1 : cis x ≠ 0 := Complex.exp_ne_zero _
  set θ : ℂ → ℝ := fun w => Complex.arg (g w * cis (-x)) with hθ
  have hunit' : cis x * cis (-x) = 1 := by
    unfold cis
    rw [← Complex.exp_add]
    push_cast
    rw [show (x : ℂ) * Complex.I + -(x : ℂ) * Complex.I = 0 by ring, Complex.exp_zero]
  have hmul : Tendsto (fun w => g w * cis (-x)) (𝓝[S] p) (𝓝 1) := by
    have := ht.mul_const (cis (-x))
    rwa [hunit'] at this
  have hθt : Tendsto θ (𝓝[S] p) (𝓝 0) := by
    have h1 : ContinuousAt Complex.arg 1 := Complex.continuousAt_arg Complex.one_mem_slitPlane
    have := h1.tendsto.comp hmul
    rwa [Complex.arg_one] at this
  have hnear : ∀ᶠ w in 𝓝[S] p, 0 < (g w * cis (-x)).re := by
    have h1 : ∀ᶠ z in 𝓝 (1 : ℂ), 0 < z.re :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
    exact hmul.eventually h1
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 hnear
  set T : Set ℂ := ball p δ ∩ S with hT
  have hTc : Convex ℝ T := (convex_ball p δ).inter hSc
  have hTne : T.Nonempty := by
    have hpc : p ∈ closure S := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      set t : ℝ := min (ε / 2) (m / 2) with htd
      have ht0' : 0 < t := lt_min (half_pos hε) (half_pos hm)
      have htm : t < m := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hm)
      have hre : (p + (t : ℂ)).re = t := by simp [hp]
      refine ⟨p + (t : ℂ), ?_, ?_⟩
      · show (p + (t : ℂ)).re ∈ Ioo 0 m
        rw [hre]
        exact ⟨ht0', htm⟩
      · rw [dist_eq_norm, show p - (p + (t : ℂ)) = -(t : ℂ) by ring, norm_neg, Complex.norm_real,
          Real.norm_of_nonneg ht0'.le]
        exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
    obtain ⟨w, hwS, hwd⟩ := Metric.mem_closure_iff.1 hpc δ hδ
    exact ⟨w, by rwa [mem_ball, dist_comm], hwS⟩
  have hθc : ContinuousOn θ T := by
    intro w hw
    have hs : g w * cis (-x) ∈ Complex.slitPlane := Or.inl (hball hw)
    have h1 : ContinuousWithinAt (fun z => g z * cis (-x)) T w :=
      ((hg w hw.2).mono inter_subset_right).mul continuousWithinAt_const
    exact ContinuousAt.comp_continuousWithinAt (g := Complex.arg) (f := fun z => g z * cis (-x))
      (Complex.continuousAt_arg hs) h1
  have hθcis : ∀ w ∈ S, cis (x + θ w) = g w / (‖g w‖ : ℂ) := by
    intro w hw
    have hnw : (‖g w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hn ⟨w, hw⟩)
    have h1 := Complex.norm_mul_exp_arg_mul_I (g w * cis (-x))
    have h2 : ‖cis (-x)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    rw [norm_mul, h2, mul_one] at h1
    have h3 : cis (x + θ w) = cis x * cis (θ w) := by
      unfold cis
      rw [← Complex.exp_add]
      push_cast
      ring_nf
    have h4 : (‖g w‖ : ℂ) * cis (θ w) = g w * cis (-x) := h1
    rw [h3, eq_div_iff hnw]
    linear_combination cis x * h4 + g w * hunit'
  -- the difference of the two arguments is a whole number of turns, and the same everywhere
  set A' : ℂ → ℝ := fun w => if hw : w ∈ S then A ⟨w, hw⟩ else 0 with hA'
  have hA'S : ∀ w (hw : w ∈ S), A' w = A ⟨w, hw⟩ := fun w hw => dif_pos hw
  have hA'c : ContinuousOn A' S := by
    refine continuousOn_iff_continuous_restrict.2 (A.continuous.congr fun w => ?_)
    exact (hA'S w.1 w.2).symm
  set d : ℂ → ℝ := fun w => A' w - (x + θ w) with hd
  have hdc : ContinuousOn d T := (hA'c.mono inter_subset_right).sub (continuousOn_const.add hθc)
  have hdk : ∀ w ∈ T, ∃ k : ℤ, d w = k * (2 * π) := by
    intro w hw
    have h1 : cis (A' w) = cis (x + θ w) := by
      rw [hA'S w hw.2, hAexp ⟨w, hw.2⟩, hθcis w hw.2]
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
    refine ⟨k, ?_⟩
    have h2 := congrArg Complex.im hk
    have h3 : A' w = x + θ w + k * (2 * π) := by simpa using h2
    show A' w - (x + θ w) = k * (2 * π)
    linarith
  obtain ⟨w1, hw1⟩ := hTne
  obtain ⟨k, hk⟩ := hdk w1 hw1
  have hconst : ∀ w ∈ T, d w = k * (2 * π) := by
    intro w hw
    obtain ⟨l, hl⟩ := hdk w hw
    by_contra hne
    have hkl : l ≠ k := fun h => hne (by rw [hl, h])
    -- an intermediate value which is not a whole number of turns
    set c : ℝ := (min k l : ℤ) * (2 * π) + π with hc
    have hmin : (d w1 ≤ c ∧ c ≤ d w) ∨ (d w ≤ c ∧ c ≤ d w1) := by
      have hπ := Real.pi_pos
      rcases lt_or_gt_of_ne hkl with h | h
      · right
        have h1 : ((l : ℝ) + 1) ≤ k := by exact_mod_cast h
        rw [hc, min_eq_right h.le, hl, hk]
        constructor <;> nlinarith
      · left
        have h1 : ((k : ℝ) + 1) ≤ l := by exact_mod_cast h
        rw [hc, min_eq_left h.le, hl, hk]
        constructor <;> nlinarith
    have hex : c ∈ d '' T := by
      rcases hmin with h | h
      · exact hTc.isPreconnected.intermediate_value hw1 hw hdc ⟨h.1, h.2⟩
      · exact hTc.isPreconnected.intermediate_value hw hw1 hdc ⟨h.1, h.2⟩
    obtain ⟨v, hv, hvc⟩ := hex
    obtain ⟨j, hj⟩ := hdk v hv
    have h1 : (2 * (j : ℝ)) * π = (2 * ((min k l : ℤ) : ℝ) + 1) * π := by
      have := hj.symm.trans hvc
      rw [hc] at this
      linear_combination this
    have h2 := mul_right_cancel₀ Real.pi_ne_zero h1
    have h3 : 2 * j = 2 * min k l + 1 := by exact_mod_cast h2
    omega
  refine ⟨fun w => A' w - k * (2 * π), hA'c.sub continuousOn_const, fun w hw => ?_, ?_⟩
  · refine ⟨h0 w hw, ?_⟩
    have h1 : cis (A' w - k * (2 * π)) = cis (A' w) := by
      unfold cis
      rw [Complex.exp_eq_exp_iff_exists_int]
      exact ⟨-k, by push_cast; ring⟩
    show g w = (‖g w‖ : ℂ) * cis (A' w - k * (2 * π))
    rw [h1, hA'S w hw, hAexp ⟨w, hw⟩]
    have hnw : (‖g w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hn ⟨w, hw⟩)
    field_simp
  · have h1 : Tendsto (fun w => x + θ w) (𝓝[S] p) (𝓝 x) := by
      have := (tendsto_const_nhds (x := x)).add hθt
      rwa [add_zero] at this
    refine h1.congr' ?_
    have hmem : T ∈ 𝓝[S] p := by
      rw [hT]
      exact inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds p hδ)) self_mem_nhdsWithin
    filter_upwards [hmem] with w hw
    have := hconst w hw
    simp only [hd] at this
    linarith

/-- The increment of a continuous argument along a segment, read from the values of the function only. -/
def turnAlong (g : ℂ → ℂ) (p q : ℂ) : ℝ :=
  limUnder atTop fun N : ℕ => ∑ k ∈ Finset.range N,
    Complex.arg (g (p + ((((k + 1 : ℕ) : ℝ) / N : ℝ) : ℂ) * (q - p)) / g (p + (((k : ℝ) / N : ℝ) : ℂ) * (q - p)))

theorem turnAlong_eq {S : Set ℂ} (hS : Convex ℝ S) {g : ℂ → ℂ} {a : ℂ → ℝ} (ha : ContinuousOn a S)
    (hg : ∀ w ∈ S, ArgOf (a w) (g w)) {p q : ℂ} (hp : p ∈ S) (hq : q ∈ S) : turnAlong g p q = a q - a p := by
  set γ : ℝ → ℂ := fun t => p + (t : ℂ) * (q - p) with hγ
  have hγS : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ S := by
    intro t ht
    have := hS.add_smul_sub_mem hp hq ht
    simpa [hγ, Complex.real_smul] using this
  have hγc : Continuous γ := continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have huc : UniformContinuousOn (fun t => a (γ t)) (Icc (0 : ℝ) 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous (ha.comp hγc.continuousOn hγS)
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1 huc π Real.pi_pos
  have hev : ∀ᶠ N : ℕ in atTop, (∑ k ∈ Finset.range N,
      Complex.arg (g (γ (((k + 1 : ℕ) : ℝ) / N)) / g (γ ((k : ℝ) / N)))) = a q - a p := by
    obtain ⟨N0, hN0⟩ := exists_nat_gt (1 / δ)
    filter_upwards [eventually_ge_atTop (N0 + 1)] with N hN
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have h1N : 1 / (N : ℝ) < δ := by
      rw [div_lt_iff₀ hNpos]
      have h1 : 1 / δ < (N : ℝ) := hN0.trans_le (by exact_mod_cast (show N0 ≤ N by omega))
      rw [div_lt_iff₀ hδ] at h1
      linarith
    have hterm : ∀ k ∈ Finset.range N, Complex.arg (g (γ (((k + 1 : ℕ) : ℝ) / N)) / g (γ ((k : ℝ) / N)))
        = a (γ (((k + 1 : ℕ) : ℝ) / N)) - a (γ ((k : ℝ) / N)) := by
      intro k hk
      rw [Finset.mem_range] at hk
      have hk1 : (((k + 1 : ℕ) : ℝ) / N) ∈ Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one hNpos).2 (by exact_mod_cast (show k + 1 ≤ N by omega))⟩
      have hk0 : ((k : ℝ) / N) ∈ Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one hNpos).2 (by exact_mod_cast hk.le)⟩
      set u := γ (((k + 1 : ℕ) : ℝ) / N) with hu
      set v := γ ((k : ℝ) / N) with hv
      have huS : u ∈ S := hγS _ hk1
      have hvS : v ∈ S := hγS _ hk0
      have hsmall : |a u - a v| < π := by
        have := h _ hk1 _ hk0 (by
          rw [Real.dist_eq, show (((k + 1 : ℕ) : ℝ) / N) - (k : ℝ) / N = 1 / N by push_cast; ring,
            abs_of_pos (by positivity)]
          exact h1N)
        rwa [Real.dist_eq] at this
      obtain ⟨hu0, hue⟩ := hg u huS
      obtain ⟨hv0, hve⟩ := hg v hvS
      have hun : (0 : ℝ) < ‖g u‖ := norm_pos_iff.2 hu0
      have hvn : (0 : ℝ) < ‖g v‖ := norm_pos_iff.2 hv0
      have hquot : g u / g v = ((‖g u‖ / ‖g v‖ : ℝ) : ℂ) * cis (a u - a v) := by
        have h1 : cis (a u - a v) = cis (a u) / cis (a v) := by
          unfold cis
          rw [← Complex.exp_sub]
          push_cast
          ring_nf
        conv_lhs => rw [hue, hve]
        rw [h1, Complex.ofReal_div]
        exact mul_div_mul_comm _ _ _ _
      rw [hquot, Complex.arg_real_mul _ (div_pos hun hvn)]
      have hIoc : a u - a v ∈ Ioc (-π) π := ⟨(abs_lt.1 hsmall).1, (abs_lt.1 hsmall).2.le⟩
      unfold cis
      rw [Complex.arg_exp_mul_I, toIocMod_eq_self]
      exact ⟨hIoc.1, by linarith [hIoc.2]⟩
    rw [Finset.sum_congr rfl hterm]
    have htel := Finset.sum_range_sub (fun k : ℕ => a (γ ((k : ℝ) / N))) N
    rw [htel]
    have h1 : ((N : ℝ) / N) = 1 := div_self hNpos.ne'
    have h2 : γ 1 = q := by simp [hγ]
    have h3 : γ 0 = p := by simp [hγ]
    rw [h1, Nat.cast_zero, zero_div, h2, h3]
  exact (tendsto_const_nhds.congr' (hev.mono fun N hN => hN.symm)).limUnder_eq

theorem measurable_turnAlong {α : Type*} [MeasurableSpace α] {G : α × ℂ → ℂ} (hG : Measurable G) {P Q : α → ℂ}
    (hP : Measurable P) (hQ : Measurable Q) : Measurable fun x => turnAlong (fun w => G (x, w)) (P x) (Q x) := by
  refine StronglyMeasurable.measurable (StronglyMeasurable.limUnder fun N => ?_)
  refine Measurable.stronglyMeasurable (Finset.measurable_sum _ fun k _ => ?_)
  refine Complex.measurable_arg.comp (Measurable.div ?_ ?_)
  · exact hG.comp (measurable_id.prodMk (hP.add (measurable_const.mul (hQ.sub hP))))
  · exact hG.comp (measurable_id.prodMk (hP.add (measurable_const.mul (hQ.sub hP))))

/-- The limit of a function at a boundary point, when there is one, is detected on a dense sequence. -/
theorem exists_limit_iff {S : Set ℂ} (hS : IsOpen S) {a : ℂ → ℝ} (ha : ContinuousOn a S) {p : ℂ}
    (hp : p ∈ closure S) :
    (∃ L, Tendsto a (𝓝[S] p) (𝓝 L)) ↔
      ∀ k : ℕ, ∃ m : ℕ, ∀ i j : ℕ, denseSeq ℂ i ∈ S → denseSeq ℂ j ∈ S → ‖denseSeq ℂ i - p‖ < 1 / (m + 1) →
        ‖denseSeq ℂ j - p‖ < 1 / (m + 1) → |a (denseSeq ℂ j) - a (denseSeq ℂ i)| ≤ 1 / (k + 1) := by
  have hne : (𝓝[S] p).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hp
  constructor
  · rintro ⟨L, hL⟩ k
    have hk : (0 : ℝ) < 1 / (k + 1) / 2 := by positivity
    obtain ⟨δ, hδ, h⟩ := Metric.tendsto_nhdsWithin_nhds.1 hL _ hk
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
    refine ⟨m, fun i j hi hj hip hjp => ?_⟩
    have h1 := h hi (by rw [dist_eq_norm]; exact hip.trans hm)
    have h2 := h hj (by rw [dist_eq_norm]; exact hjp.trans hm)
    rw [Real.dist_eq] at h1 h2
    have h3 := abs_sub_le (a (denseSeq ℂ j)) L (a (denseSeq ℂ i))
    rw [abs_sub_comm L] at h3
    linarith
  · intro h
    have hc : Cauchy (map a (𝓝[S] p)) := by
      refine Metric.cauchy_iff.2 ⟨map_neBot, fun ε hε => ?_⟩
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      obtain ⟨m, hm⟩ := h k
      set U : Set ℂ := S ∩ ball p (1 / (m + 1)) with hU
      have hUo : IsOpen U := hS.inter isOpen_ball
      refine ⟨a '' U, ?_, ?_⟩
      · refine image_mem_map ?_
        exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds p (by positivity)))
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      have happ : ∀ z ∈ U, ∀ η > 0, ∃ i, denseSeq ℂ i ∈ U ∧ |a (denseSeq ℂ i) - a z| < η := by
        intro z hz η hη
        have hcz : ContinuousAt a z := ha.continuousAt (hS.mem_nhds hz.1)
        have h1 : U ∩ a ⁻¹' ball (a z) η ∈ 𝓝 z :=
          inter_mem (hUo.mem_nhds hz) (hcz.preimage_mem_nhds (ball_mem_nhds _ hη))
        obtain ⟨V, hVs, hVo, hzV⟩ := _root_.mem_nhds_iff.1 h1
        obtain ⟨i, hi⟩ := (denseRange_denseSeq ℂ).exists_mem_open hVo ⟨z, hzV⟩
        refine ⟨i, (hVs hi).1, ?_⟩
        have := (hVs hi).2
        rwa [mem_preimage, mem_ball, Real.dist_eq] at this
      rw [Real.dist_eq]
      refine lt_of_le_of_lt (le_of_forall_pos_le_add fun η hη => ?_) hk
      obtain ⟨i, hiU, hi⟩ := happ x hx (η / 2) (half_pos hη)
      obtain ⟨j, hjU, hj⟩ := happ y hy (η / 2) (half_pos hη)
      have hd : ∀ z ∈ U, ‖z - p‖ < 1 / (m + 1) := fun z hz => by
        rw [← dist_eq_norm]
        exact hz.2
      have h1 := hm j i hjU.1 hiU.1 (hd _ hjU) (hd _ hiU)
      have h2 := abs_sub_le (a x) (a (denseSeq ℂ i)) (a y)
      have h3 := abs_sub_le (a (denseSeq ℂ i)) (a (denseSeq ℂ j)) (a y)
      rw [abs_sub_comm (a x) (a (denseSeq ℂ i))] at h2
      linarith
    obtain ⟨L, hL⟩ := CompleteSpace.complete hc
    exact ⟨L, hL⟩

/-- The stub map of a marked cut: a measurable function of the pair (cut, point), continuous and without zeros on the
strip. -/
theorem stubMap_read : ∃ G : AnnularCut × ℂ → ℂ, Measurable G ∧ ∀ J : AnnularCut, J.marked →
    (∀ w ∈ J.openStrip, stubMap J w = G (J, w)) ∧ ContinuousOn (stubMap J) J.openStrip ∧
      (∀ w ∈ J.openStrip, stubMap J w ≠ 0) ∧
      Tendsto (stubMap J) (𝓝[J.openStrip] ((J.driver : ℂ) * Complex.I)) (𝓝 (cis ((refRay J).w J.time))) := by
  obtain ⟨Λ, hΛ, hΛe⟩ := IGBlueprint.CutPoint.logPoint_measurable
  obtain ⟨Θ, hΘ, hΘe⟩ := IGBlueprint.CutPoint.exists_exterior_code
  refine ⟨fun x => Θ (x.1, Λ x), hΘ.comp (measurable_fst.prodMk hΛ), fun J hJ => ?_⟩
  have hex : ∃ e : PlaneRay, e.generated ∧ J.stub = e.prefixTo J.time ∧ ReadsTip J e := by
    obtain ⟨e, h1, h2, h3⟩ := hJ.2.2.2.2.2.2.2.1
    exact ⟨e, h1, h2, h3⟩
  have href : (refRay J).generated ∧ J.stub = (refRay J).prefixTo J.time ∧ ReadsTip J (refRay J) :=
    Classical.epsilon_spec hex
  obtain ⟨hgen, hstub, htip⟩ := href
  set e := refRay J with he
  obtain ⟨hpole, htr, hbij, hdiff, f, hf, hfu⟩ := IGBlueprint.CutPoint.exterior_disk J e hgen hstub
  set F := e.inv J.time with hF
  set g : ℂ → ℂ := localCoord (invert ∘ F) with hg
  set gi := Function.invFunOn g (ball (0 : ℂ) 1) with hgi
  have hmemD : ∀ u ∈ ball (0 : ℂ) 1, pt u ∈ disc := fun u hu =>
    IGBlueprint.CutPoint.disc_eq_ball ▸ mem_image_of_mem pt hu
  have h0K : (0 : ℂ) ∈ e.trace J.time := mem_insert _ _
  have hfin : ∀ q ∈ unboundedComp (e.trace J.time), q ≠ pt 0 := by
    intro q hq h
    exact (connectedComponentIn_subset _ _ hq) (h ▸ mem_image_of_mem pt h0K)
  have hgv : ∀ u : ℂ, g u = (value (F (pt u)))⁻¹ := fun u => IGBlueprint.CutPoint.value_invert _
  have hinj : InjOn g (ball (0 : ℂ) 1) := by
    intro u hu v hv h
    rw [hgv, hgv, inv_inj] at h
    have hq : ∀ q r : Sph, q ≠ pt 0 → r ≠ pt 0 → value q = value r → q = r := by
      intro q r hq hr hqr
      induction q using OnePoint.rec with
      | infty =>
        induction r using OnePoint.rec with
        | infty => rfl
        | coe z =>
          have hz : z = 0 := hqr.symm
          exact (hr (by rw [hz]; rfl)).elim
      | coe z =>
        induction r using OnePoint.rec with
        | infty =>
          have hz : z = 0 := hqr
          exact (hq (by rw [hz]; rfl)).elim
        | coe z' =>
          have hz : z = z' := hqr
          rw [hz]
    have h1 := hq _ _ (hfin _ (hbij.mapsTo (hmemD u hu))) (hfin _ (hbij.mapsTo (hmemD v hv))) h
    exact OnePoint.coe_injective (hbij.injOn (hmemD u hu) (hmemD v hv) h1)
  have hgic : ContinuousOn gi (g '' ball 0 1) :=
    (IGBlueprint.Lib.N79_1Ring.differentiableOn_invFunOn isOpen_ball hdiff hinj).continuousOn
  -- a point of the strip
  have key : ∀ w ∈ J.openStrip, ∃ u ∈ ball (0 : ℂ) 1, J.logPoint w = pt (value (J.logPoint w)) ∧
      F (pt u) = J.logPoint w ∧ stubMap J w = u ∧ g u = (value (J.logPoint w))⁻¹ := by
    intro w hw
    have hring : Complex.exp (w - (J.modulus : ℂ)) ∈ AnnularCut.ring J.modulus := by
      have hn : ‖Complex.exp (w - (J.modulus : ℂ))‖ = Real.exp (w.re - J.modulus) := by
        rw [Complex.norm_exp, Complex.sub_re, Complex.ofReal_re]
      refine ⟨?_, ?_⟩
      · rw [hn]
        exact Real.exp_lt_exp.2 (by linarith [hw.1])
      · rw [hn]
        exact Real.exp_lt_one_iff.2 (by linarith [hw.2])
    have hreg : J.logPoint w ∈ J.region := by
      have hm := hJ.2.2.2.2.1
      exact hm.1.2.2.1.mapsTo (mem_image_of_mem pt hring)
    have hy : J.logPoint w ∈ unboundedComp (e.trace J.time) := by
      have h1 : J.logPoint w ∈ connectedComponentIn J.stub.traceᶜ pole := by
        have h2 := hreg.2
        unfold AnnularCut.fill at h2
        rwa [mem_compl_iff, not_not] at h2
      rwa [htr] at h1
    have hypole : J.logPoint w ≠ pole := by
      intro h
      have h1 : J.logPoint w ∈ J.outer.region := hreg.1
      have hg1 := hJ.1.1
      exact (connectedComponentIn_subset _ _ h1) (h ▸ Or.inl ⟨1, ⟨zero_le_one, le_rfl⟩, hg1⟩)
    have hyv : J.logPoint w = pt (value (J.logPoint w)) := by
      have : ∀ q : Sph, q ≠ pole → q = pt (value q) := by
        intro q hq
        induction q using OnePoint.rec with
        | infty => exact (hq rfl).elim
        | coe z => rfl
      exact this _ hypole
    have hj : (e.j J.time (J.logPoint w)) ∈ disc ∧ F (e.j J.time (J.logPoint w)) = J.logPoint w :=
      Classical.epsilon_spec (p := fun x => x ∈ disc ∧ F x = J.logPoint w) (hbij.surjOn hy)
    obtain ⟨hj1, hj2⟩ := hj
    have hj3 := hj1
    rw [IGBlueprint.CutPoint.disc_eq_ball] at hj3
    obtain ⟨u, hu, hue⟩ := hj3
    have hFu : F (pt u) = J.logPoint w := by rw [hue]; exact hj2
    have hsm : stubMap J w = u := by
      show value (e.j J.time (J.logPoint w)) = u
      rw [← hue]
      rfl
    refine ⟨u, hu, hyv, hFu, hsm, ?_⟩
    rw [hgv, hFu]
  have hval : ∀ w ∈ J.openStrip, stubMap J w = Θ (J, Λ (J, w)) := by
    intro w hw
    obtain ⟨u, hu, hyv, hFu, hsm, -⟩ := key w hw
    rw [hsm, ← hΛe J hJ w hw]
    symm
    refine hΘe J f u _ hpole hf (mem_ball_zero_iff.1 hu) ?_
    rw [hfu u (mem_ball_zero_iff.1 hu), hFu, ← hyv]
  refine ⟨hval, ?_, ?_, htip⟩
  · have hlogc : ContinuousOn J.logPoint J.openStrip := by
      have hm : ContinuousOn J.map (pt '' AnnularCut.ring J.modulus) := hJ.2.2.2.2.1.1.2.2.2.1
      have h1 : Continuous fun w : ℂ => pt (Complex.exp (w - (J.modulus : ℂ))) :=
        IGBlueprint.Lib.N79_1Cross.continuous_pt.comp (Complex.continuous_exp.comp (continuous_id.sub continuous_const))
      refine hm.comp h1.continuousOn fun w hw => mem_image_of_mem pt ?_
      have hn : ‖Complex.exp (w - (J.modulus : ℂ))‖ = Real.exp (w.re - J.modulus) := by
        rw [Complex.norm_exp, Complex.sub_re, Complex.ofReal_re]
      refine ⟨?_, ?_⟩
      · rw [hn]
        exact Real.exp_lt_exp.2 (by linarith [hw.1])
      · rw [hn]
        exact Real.exp_lt_one_iff.2 (by linarith [hw.2])
    have hvc : ContinuousOn (fun w => value (J.logPoint w)) J.openStrip := by
      intro w hw
      obtain ⟨u, -, hyv, -⟩ := key w hw
      have h1 : ContinuousAt value (J.logPoint w) := by
        rw [hyv]
        exact (OnePoint.continuousAt_coe.2 (show ContinuousAt (fun z : ℂ => z) _ from continuousAt_id))
      exact h1.comp_continuousWithinAt (hlogc w hw)
    have hne : ∀ w ∈ J.openStrip, value (J.logPoint w) ≠ 0 := by
      intro w hw h
      obtain ⟨u, hu, hyv, hFu, -, -⟩ := key w hw
      have h1 : J.logPoint w ≠ pt 0 := hfin _ (hFu ▸ hbij.mapsTo (hmemD u hu))
      exact h1 (hyv.trans (by rw [h]))
    have hcomp : ContinuousOn (fun w => gi (value (J.logPoint w))⁻¹) J.openStrip := by
      refine hgic.comp (hvc.inv₀ hne) fun w hw => ?_
      obtain ⟨u, hu, -, -, -, hgu⟩ := key w hw
      exact ⟨u, hu, hgu⟩
    refine hcomp.congr fun w hw => ?_
    obtain ⟨u, hu, -, -, hsm, hgu⟩ := key w hw
    show stubMap J w = gi (value (J.logPoint w))⁻¹
    rw [hsm, ← hgu]
    exact (hinj.leftInvOn_invFunOn hu).symm
  · intro w hw h
    obtain ⟨u, hu, hyv, hFu, hsm, hgu⟩ := key w hw
    have hu0 : u = 0 := hsm.symm.trans h
    have h1 : F (pt u) = pole := by
      rw [hu0]
      have hrec : reciprocalDisk (e.trace J.time) J.time F := ((hgen J.time).2.2.2 J.time le_rfl).2.1.1
      exact hrec.2.1
    have h2 : J.logPoint w = pole := hFu.symm.trans h1
    rw [h2] at hyv
    exact OnePoint.infty_ne_coe _ hyv

/-- The reference word of a marked cut is a measurable function of the cut. -/
theorem word_measurable (p : PairParameters) : ∃ W : AnnularCut → CircleWord, Measurable W ∧
    ∀ J : AnnularCut, J.marked → refWord p J = W J := by
  obtain ⟨G, hG, hGe⟩ := stubMap_read
  have h1 : Measurable (fun I : AnnularCut => (I.outer, I.stub, I.time, I.modulus, I.driver, I.force)) :=
    comap_measurable _
  have hmod : Measurable fun J : AnnularCut => J.modulus := h1.snd.snd.snd.fst
  have hdrv : Measurable fun J : AnnularCut => J.driver := h1.snd.snd.snd.snd.fst
  have hfrc : Measurable fun J : AnnularCut => J.force := h1.snd.snd.snd.snd.snd
  set c : AnnularCut → ℝ := fun J => min J.modulus 1 with hc
  have hcm : Measurable c := hmod.min measurable_const
  set tipSeq : ℕ → AnnularCut → ℂ := fun n J => ((c J / (n + 2) : ℝ) : ℂ) + (J.driver : ℂ) * Complex.I with htip
  set frcSeq : ℕ → AnnularCut → ℂ := fun n J => ((c J / (n + 2) : ℝ) : ℂ) + (J.force : ℂ) * Complex.I with hfrcq
  have hseq : ∀ (n : ℕ) (y : AnnularCut → ℝ), Measurable y →
      Measurable fun J : AnnularCut => ((c J / (n + 2) : ℝ) : ℂ) + (y J : ℂ) * Complex.I := fun n y hy =>
    (Complex.measurable_ofReal.comp (hcm.div_const _)).add ((Complex.measurable_ofReal.comp hy).mul_const _)
  have htm : ∀ n, Measurable (tipSeq n) := fun n => hseq n _ hdrv
  have hfm : ∀ n, Measurable (frcSeq n) := fun n => hseq n _ hfrc
  -- the tip
  set T : AnnularCut → ℂ := fun J => limUnder atTop fun n => G (J, tipSeq n J) with hT
  have hTm : Measurable T := StronglyMeasurable.measurable (StronglyMeasurable.limUnder fun n =>
    (hG.comp (measurable_id.prodMk (htm n))).stronglyMeasurable)
  set W1 : AnnularCut → ℝ := fun J => if Complex.arg (T J) < π then Complex.arg (T J) else -π with hW1
  have hargT : Measurable fun J => Complex.arg (T J) := Complex.measurable_arg.comp hTm
  have hW1m : Measurable W1 := Measurable.ite (measurableSet_lt hargT measurable_const) hargT measurable_const
  -- the force point
  set D : AnnularCut → ℂ → ℂ → ℝ := fun J a b => turnAlong (fun w => G (J, w)) a b with hDdef
  set C : AnnularCut → Prop := fun J => ∀ k : ℕ, ∃ m : ℕ, ∀ i j : ℕ, denseSeq ℂ i ∈ J.openStrip →
    denseSeq ℂ j ∈ J.openStrip → ‖denseSeq ℂ i - (J.force : ℂ) * Complex.I‖ < 1 / (m + 1) →
    ‖denseSeq ℂ j - (J.force : ℂ) * Complex.I‖ < 1 / (m + 1) →
    |D J (denseSeq ℂ i) (denseSeq ℂ j)| ≤ 1 / (k + 1) with hC
  have hCm : MeasurableSet {J | C J} := by
    have hmem : ∀ i : ℕ, MeasurableSet {J : AnnularCut | denseSeq ℂ i ∈ J.openStrip} := by
      intro i
      show MeasurableSet {J : AnnularCut | (denseSeq ℂ i).re ∈ Ioo 0 J.modulus}
      by_cases h : 0 < (denseSeq ℂ i).re
      · have : {J : AnnularCut | (denseSeq ℂ i).re ∈ Ioo 0 J.modulus} = {J | (denseSeq ℂ i).re < J.modulus} := by
          ext J
          exact ⟨fun hJ => hJ.2, fun hJ => ⟨h, hJ⟩⟩
        rw [this]
        exact measurableSet_lt measurable_const hmod
      · have : {J : AnnularCut | (denseSeq ℂ i).re ∈ Ioo 0 J.modulus} = ∅ := by
          ext J
          exact ⟨fun hJ => (h hJ.1).elim, fun hJ => hJ.elim⟩
        rw [this]
        exact MeasurableSet.empty
    have hnear : ∀ i m : ℕ, MeasurableSet {J : AnnularCut | ‖denseSeq ℂ i - (J.force : ℂ) * Complex.I‖ <
        1 / ((m : ℝ) + 1)} := fun i m => measurableSet_lt
      ((measurable_const.sub ((Complex.measurable_ofReal.comp hfrc).mul_const _)).norm) measurable_const
    have hsmall : ∀ i j k : ℕ, MeasurableSet {J : AnnularCut | |D J (denseSeq ℂ i) (denseSeq ℂ j)| ≤
        1 / ((k : ℝ) + 1)} := by
      intro i j k
      have hDm : Measurable fun J => D J (denseSeq ℂ i) (denseSeq ℂ j) :=
        measurable_turnAlong hG measurable_const measurable_const
      exact measurableSet_le (continuous_abs.measurable.comp hDm) measurable_const
    have : {J | C J} = ⋂ k : ℕ, ⋃ m : ℕ, ⋂ i : ℕ, ⋂ j : ℕ,
        ({J : AnnularCut | denseSeq ℂ i ∈ J.openStrip}ᶜ ∪ {J : AnnularCut | denseSeq ℂ j ∈ J.openStrip}ᶜ ∪
          {J : AnnularCut | ‖denseSeq ℂ i - (J.force : ℂ) * Complex.I‖ < 1 / ((m : ℝ) + 1)}ᶜ ∪
          {J : AnnularCut | ‖denseSeq ℂ j - (J.force : ℂ) * Complex.I‖ < 1 / ((m : ℝ) + 1)}ᶜ ∪
          {J : AnnularCut | |D J (denseSeq ℂ i) (denseSeq ℂ j)| ≤ 1 / ((k : ℝ) + 1)}) := by
      ext J
      simp only [hC, mem_setOf_eq, mem_iInter, mem_iUnion, mem_union, mem_compl_iff]
      refine forall_congr' fun k => exists_congr fun m => forall_congr' fun i => forall_congr' fun j => ?_
      tauto
    rw [this]
    exact MeasurableSet.iInter fun k => MeasurableSet.iUnion fun m => MeasurableSet.iInter fun i =>
      MeasurableSet.iInter fun j => ((((hmem i).compl.union (hmem j).compl).union (hnear i m).compl).union
        (hnear j m).compl).union (hsmall i j k)
  set c₀ : ℝ := Classical.epsilon (fun _ : ℝ => False) with hc₀
  set b : AnnularCut → ℝ := fun J => if C J then
    W1 J + limUnder atTop (fun n => D J (tipSeq n J) (tipSeq 0 J)) +
      limUnder atTop (fun n => D J (tipSeq 0 J) (frcSeq n J)) else c₀ with hb
  have hbm : Measurable b := by
    refine Measurable.ite hCm ((hW1m.add ?_).add ?_) measurable_const
    · exact StronglyMeasurable.measurable (StronglyMeasurable.limUnder fun n =>
        (measurable_turnAlong hG (htm n) (htm 0)).stronglyMeasurable)
    · exact StronglyMeasurable.measurable (StronglyMeasurable.limUnder fun n =>
        (measurable_turnAlong hG (htm 0) (hfm n)).stronglyMeasurable)
  refine ⟨fun J => CircleWord.reciprocal (W1 J) (b J) p.ρ,
    (IGBlueprint.Lib.N21_3.measurable_reciprocal p.ρ).comp (hW1m.prodMk hbm), fun J hJ => ?_⟩
  obtain ⟨hval, hcont, hne, htl⟩ := hGe J hJ
  have hs : 0 < J.modulus := hJ.2.2.2.1
  have hcpos : 0 < c J := lt_min hs one_pos
  have hSo : IsOpen J.openStrip := isOpen_Ioo.preimage Complex.continuous_re
  have hSc : Convex ℝ J.openStrip := (convex_Ioo 0 J.modulus).linear_preimage Complex.reLm
  have hmemseq : ∀ (n : ℕ) (y : ℝ), ((c J / (n + 2) : ℝ) : ℂ) + (y : ℂ) * Complex.I ∈ J.openStrip := by
    intro n y
    show (((c J / (n + 2) : ℝ) : ℂ) + (y : ℂ) * Complex.I).re ∈ Ioo 0 J.modulus
    have hre : (((c J / (n + 2) : ℝ) : ℂ) + (y : ℂ) * Complex.I).re = c J / (n + 2) := by
      rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im]
      ring
    rw [hre]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    refine ⟨by positivity, ?_⟩
    have h2 : c J / (n + 2) < c J := div_lt_self hcpos (by linarith)
    exact h2.trans_le (min_le_left _ _)
  have hlim : ∀ y : ℝ, Tendsto (fun n : ℕ => ((c J / (n + 2) : ℝ) : ℂ) + (y : ℂ) * Complex.I) atTop
      (𝓝[J.openStrip] ((y : ℂ) * Complex.I)) := by
    intro y
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => hmemseq n y⟩
    have h2 : Tendsto (fun n : ℕ => c J / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := c J)).div_atTop
        (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    have h3 := ((Complex.continuous_ofReal.tendsto 0).comp h2).add_const ((y : ℂ) * Complex.I)
    rwa [Complex.ofReal_zero, zero_add] at h3
  have hTJ : T J = cis ((refRay J).w J.time) := by
    have h2 : Tendsto (fun n => G (J, tipSeq n J)) atTop (𝓝 (cis ((refRay J).w J.time))) :=
      (htl.comp (hlim J.driver)).congr fun n => hval _ (hmemseq n J.driver)
    exact h2.limUnder_eq
  have hW1J : W1 J = (refRay J).w J.time := by
    set θ : ℝ := Complex.arg (cis ((refRay J).U J.time)) with hθ
    have hθm : θ ∈ Ioc (-π) π := Complex.arg_mem_Ioc _
    have hw : (refRay J).w J.time = -θ := rfl
    have hTθ : T J = cis (-θ) := by rw [hTJ, hw]
    show (if Complex.arg (T J) < π then Complex.arg (T J) else -π) = (refRay J).w J.time
    rw [hw, hTθ]
    by_cases h : θ = π
    · have h2 : cis (-θ) = -1 := by
        rw [h]
        unfold cis
        rw [show (((-π : ℝ)) : ℂ) * Complex.I = -((π : ℂ) * Complex.I) by push_cast; ring, Complex.exp_neg,
          Complex.exp_pi_mul_I]
        norm_num
      rw [h2, Complex.arg_neg_one, if_neg (lt_irrefl π), h]
    · have h2 : Complex.arg (cis (-θ)) = -θ := by
        unfold cis
        rw [Complex.arg_exp_mul_I, toIocMod_eq_self]
        refine ⟨?_, ?_⟩
        · have := lt_of_le_of_ne hθm.2 h
          linarith
        · have := hθm.1
          linarith [Real.pi_pos]
      rw [h2, if_pos]
      have := hθm.1
      linarith
  -- the continuous argument
  have hex : ∃ a : ℂ → ℝ, ContinuousOn a J.openStrip ∧ (∀ w ∈ J.openStrip, ArgOf (a w) (stubMap J w)) ∧
      Tendsto a (𝓝[J.openStrip] ((J.driver : ℂ) * Complex.I)) (𝓝 ((refRay J).w J.time)) :=
    exists_argument hcont hs hne _ _ htl
  have href : ContinuousOn (refArg J) J.openStrip ∧ (∀ w ∈ J.openStrip, ArgOf (refArg J w) (stubMap J w)) ∧
      Tendsto (refArg J) (𝓝[J.openStrip] ((J.driver : ℂ) * Complex.I)) (𝓝 ((refRay J).w J.time)) :=
    Classical.epsilon_spec hex
  obtain ⟨hac, haa, hat⟩ := href
  set a := refArg J with ha
  have hturn : ∀ x ∈ J.openStrip, ∀ y ∈ J.openStrip, D J x y = a y - a x := by
    intro x hx y hy
    refine turnAlong_eq hSc hac (fun w hw => ?_) hx hy
    rw [← hval w hw]
    exact haa w hw
  have hpcl : (J.force : ℂ) * Complex.I ∈ closure J.openStrip :=
    mem_closure_of_tendsto ((hlim J.force).mono_right nhdsWithin_le_nhds) (Eventually.of_forall fun n => hmemseq n J.force)
  have hCiff : C J ↔ ∃ L, Tendsto a (𝓝[J.openStrip] ((J.force : ℂ) * Complex.I)) (𝓝 L) := by
    rw [exists_limit_iff hSo hac hpcl]
    refine forall_congr' fun k => exists_congr fun m => forall_congr' fun i => forall_congr' fun j => ?_
    refine forall_congr' fun hi => forall_congr' fun hj => ?_
    rw [hturn _ hi _ hj]
  have hbJ : b J = refForce J := by
    by_cases hCJ : C J
    · obtain ⟨L, hL⟩ := hCiff.1 hCJ
      have hne' : (𝓝[J.openStrip] ((J.force : ℂ) * Complex.I)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hpcl
      have hF : refForce J = L := hL.limUnder_eq
      have h0 : tipSeq 0 J ∈ J.openStrip := hmemseq 0 J.driver
      have h2 : Tendsto (fun n => D J (tipSeq n J) (tipSeq 0 J)) atTop
          (𝓝 (a (tipSeq 0 J) - (refRay J).w J.time)) :=
        (tendsto_const_nhds.sub (hat.comp (hlim J.driver))).congr fun n =>
          (hturn _ (hmemseq n J.driver) _ h0).symm
      have h3 : Tendsto (fun n => D J (tipSeq 0 J) (frcSeq n J)) atTop (𝓝 (L - a (tipSeq 0 J))) :=
        ((hL.comp (hlim J.force)).sub tendsto_const_nhds).congr fun n =>
          (hturn _ h0 _ (hmemseq n J.force)).symm
      show (if C J then _ else c₀) = refForce J
      rw [if_pos hCJ, h2.limUnder_eq, h3.limUnder_eq, hW1J, hF]
      ring
    · show (if C J then _ else c₀) = refForce J
      rw [if_neg hCJ]
      have hfalse : (fun x : ℝ => map a (𝓝[J.openStrip] ((J.force : ℂ) * Complex.I)) ≤ 𝓝 x) = fun _ => False := by
        funext x
        exact propext ⟨fun h => hCJ (hCiff.2 ⟨x, h⟩), False.elim⟩
      show Classical.epsilon (fun _ : ℝ => False) =
        Classical.epsilon (fun x : ℝ => map a (𝓝[J.openStrip] ((J.force : ℂ) * Complex.I)) ≤ 𝓝 x)
      rw [hfalse]
  show CircleWord.reciprocal ((refRay J).w J.time) (refForce J) p.ρ = CircleWord.reciprocal (W1 J) (b J) p.ρ
  rw [hW1J, hbJ]

theorem cutWordMeas (p : PairParameters) (hp : p.good) : CutWordMeas p := by
  intro I _ _ s _ τ _
  obtain ⟨W, hW, h⟩ := word_measurable p
  refine ⟨W, hW, Eventually.of_forall fun r J hJ _ => ⟨0, ?_⟩⟩
  obtain ⟨A, -, -, hm, -⟩ := hJ
  rw [h J hm]
  simp [shiftWord]

end IGBlueprint.CutRoute

end

end File_CutWord

#print axioms IGBlueprint.CutRoute.cutWordMeas
