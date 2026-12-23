import IGBlueprint.S76LimitData
import IGBlueprint.S29ConesData
import IGBlueprint.S29BanksData
import IGBlueprint.S30AccessData
import IGBlueprint.S60ShoreData
import IGBlueprint.S77OrderedData
import IGBlueprint.Lib.N79_1Nest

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
set_option autoImplicit false
noncomputable section Nc_Root79
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Real

namespace IGBlueprint.QRoot
open AnnularCut

variable {p : PairParameters}

/-! ### The two halves of `follows` -/

/-- The interior clause of `follows`: near each interior point the line is a local flow line from a rational point. -/
def InteriorClause (p : PairParameters) (I : AnnularCut) (h : Fld I.window) (s : Bool) (A : Curve) : Prop :=
  ∀ t ∈ Ioo (0 : ℝ) 1, A.run t ∈ I.strip →
    ∃ (c z : ℂ) (δ η ε : ℚ) (a b : ℝ), ratPoint c ∧ ratPoint z ∧ δ < η ∧ η < ε ∧ 2*(ε : ℝ) < π ∧
      let V := win (Metric.ball c δ)
      let O := win (Metric.ball c η)
      let U := win (Metric.ball c ε)
      z ∈ points V ∧ onSphere U ⊆ I.strip ∧ 0 < a ∧ a < t ∧ t < b ∧ b < 1 ∧
        (A.part a b).subarc (I.localRay p s V O U z h)

/-- The second clause of `follows`: at the points on the left edge the line follows the edge lines. -/
def EdgeClause (p : PairParameters) (I : AnnularCut) (h : Fld I.window) (s : Bool) (A : Curve) : Prop :=
  ∀ t ∈ Ico (0 : ℝ) 1, A.run t ∈ I.base →
    ∃ (c ε : ℚ) (y a b : ℝ), 0 < ε ∧ 2*(ε : ℝ) < min π I.modulus ∧ |y-c| < ε ∧
      ((t = 0 ∧ a = 0 ∧ y = if s then I.force else I.driver) ∨
        (0 < a ∧ a < t ∧ ∃ x : ℚ, y = x)) ∧
      ((I.edgeSteps p c ε).word p.q (-y) (pathAngle p s)).ready ∧ t < b ∧ b < 1 ∧
        (A.part a b).subarc (I.edgeLine p s c ε y h)

theorem follows_iff (I : AnnularCut) (h : Fld I.window) (s : Bool) (A : Curve) :
    I.follows p h s A ↔ InteriorClause p I h s A ∧ EdgeClause p I h s A := Iff.rfl

/-- The line followed up to the real part `modulus - 1/(n+1)`. -/
def Stopped (I : AnnularCut) (s : Bool) (n : ℕ) (A : Curve) : Prop :=
  A.Simple ∧ A.start = I.start s ∧ A.finish ∈ I.strip ∧ A.trace ⊆ I.strip ∪ I.base ∧
    (∃ w, A.finish = pt w ∧ w.re = I.modulus - 1/((n:ℝ)+1)) ∧
    A.firstTime (pt '' {z : ℂ | z.re = I.modulus - 1/((n:ℝ)+1)}) = 1

/-- the line without the test of its landing -/
def LineData (I : AnnularCut) (A : Curve) : Prop :=
  A.Simple ∧ A.start = I.start false ∧ A.finish ∈ I.strip ∧ A.trace ⊆ I.strip ∪ I.base

/-- the first line continues the generated ray of the stub -/
def Driven (I : AnnularCut) (A : Curve) : Prop :=
  ∃ e : PlaneRay, e.generated ∧ I.stub = e.prefixTo I.time ∧
    ∃ t > I.time, I.stub.join (A.map (I.logPoint ∘ value)) = e.prefixTo t

/-! ### The pieces -/

/-- PIECE `LineExists`. NO SUPPLIER. For some property `IsLine` of the line which is built, a measurable choice of the
line up to each level, with everything in `lineBefore` except the interior clause. -/
def LineExists (p : PairParameters)
    (IsLine : (I : AnnularCut) → Fld I.window → Bool → Curve → Prop) : Prop :=
  ∀ I : AnnularCut, I.marked → I.separated → ∀ (s : Bool) (n : ℕ), 1/((n:ℝ)+1) < I.modulus →
    ∃ F : Fld I.window → Curve, Measurable F ∧ ∀ᵐ h ∂I.gaussian p,
      IsLine I h s (F h) ∧ Stopped I s n (F h) ∧ EdgeClause p I h s (F h)

/-- PIECE `Merge`. NO SUPPLIER. Flow lines of one angle merge (IG IV, Theorem 1.9): the line which is built follows,
near each interior point, the local flow line from a rational point. This is the interior clause of `graphAt`. -/
def Merge (p : PairParameters)
    (IsLine : (I : AnnularCut) → Fld I.window → Bool → Curve → Prop) : Prop :=
  ∀ I : AnnularCut, I.marked → I.separated → ∀ᵐ h ∂I.gaussian p,
    ∀ s A, IsLine I h s A → InteriorClause p I h s A

/-- PIECE `Nesting` (c1 rays; w1 edge lines and start; s1 angle and reading; w2 mean and bank). -/
def Nesting (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, I.marked → I.separated → ∀ᵐ h ∂I.gaussian p, ∀ s, I.NestInput p h s

/-- PIECE `Join` (c3, `QJoin.graphs_join`, compiled): the stopped lines, nested, give the two whole lines. -/
def Join (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, I.marked →
    (∀ (s : Bool) (n : ℕ), 1/((n:ℝ)+1) < I.modulus →
      ∃ F : Fld I.window → Curve, Measurable F ∧ ∀ᵐ h ∂I.gaussian p, I.lineBefore p h s (F h) ∧
        (∃ w, (F h).finish = pt w ∧ w.re = I.modulus - 1/((n:ℝ)+1)) ∧
        (F h).firstTime (pt '' {z : ℂ | z.re = I.modulus - 1/((n:ℝ)+1)}) = 1) →
    (∀ s, ∀ᵐ h ∂I.gaussian p, ∀ A B, I.lineBefore p h s A → I.lineBefore p h s B →
      A.Prefix B ∨ B.Prefix A) →
    ∃ A : Fld I.window → DirectedPair, I.twoGraphs p A

/-- PIECE `DrivenLines` (c3's piece D). -/
def DrivenLines (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, I.marked → I.separated → ∀ᵐ h ∂I.gaussian p,
    ∀ A, I.lineBefore p h false A → Driven I A

/-- PIECE `Grow` (s3, `grown_exists`, with one more predicate `P` carried from the lines to the piece). -/
def Grow : Prop :=
  ∀ I : AnnularCut, I.marked → I.separated → ∀ P : Curve → Prop,
    (∀ x < I.modulus, ∃ A : Curve, P A ∧ LineData I A ∧ Driven I A ∧
      ∃ t ∈ unitInterval, x ≤ (value (A.run t)).re) →
    ∀ s ∈ Ioo 0 I.modulus, ∃ A J, P A ∧ I.growthCut A s J

/-- PIECE `Determined` (c3's piece G, `growth_det`; c3 and s2). -/
def Determined (p : PairParameters) : Prop :=
  ∀ (I J J' : AnnularCut) (h : Fld I.window) (u : ℝ) (A A' : Curve), I.marked → I.separated →
    I.lineBefore p h false A → I.lineBefore p h false A' → Driven I A → Driven I A' →
    (A.Prefix A' ∨ A'.Prefix A) → I.growthCut A u J → I.growthCut A' u J' → J = J'

/-- PIECE `Select` (c3, the Borel description of `grownIn`): a grown cut which is a.e. unique is a.e. measurable. -/
def Select (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, I.marked → I.separated → ∀ s ∈ Ioo 0 I.modulus,
    (∀ᵐ h ∂I.gaussian p, ∃ J, I.grownIn p h s J ∧ ∀ J', I.grownIn p h s J' → J' = J) →
    ∃ F : Fld I.window → AnnularCut, AEMeasurable F (I.gaussian p) ∧
      ∀ᵐ h ∂I.gaussian p, I.grownIn p h s (F h)

/-- PIECE `Markov`. NO SUPPLIER (lem:matchkernel, second paragraph): given the grown cut, the field read on the
remaining window has the Gaussian law of that cut. -/
def Markov (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, I.marked → I.separated → ∀ s ∈ Ioo 0 I.modulus,
    ∀ F : Fld I.window → AnnularCut, AEMeasurable F (I.gaussian p) →
      (∀ᵐ h ∂I.gaussian p, I.grownIn p h s (F h)) →
      Conditional (I.gaussian p) F id
        (fun J R => HasLawOn R (restrictField J.window) (J.gaussian p))

/-- PIECE `Transport`. NO SUPPLIER (lem:matchkernel, second paragraph): the success test and the later growth of `I`
are those of the grown cut `J`, read on the remaining window. -/
def Transport (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, I.marked → I.separated → I.outer.matched p → ∀ s ∈ Ioo 0 I.modulus,
    ∀ K : AnnularCut → Measure (Fld I.window), Given (I.gaussian p) (I.unselectedGrowth p s) id K →
      ∀ᵐ J ∂(I.gaussian p).map (I.unselectedGrowth p s), J.marked → J.modulus = s →
        HasLawOn (K J) (restrictField J.window) (J.gaussian p) → J.separated →
        (∀ᵐ h ∂K J, (I.crossing (I.experiment p h) ↔
          J.crossing (J.experiment p (restrictField J.window h)))) ∧
        ∀ u ∈ Ioo 0 s, ∀ᵐ h ∂K J,
          J.grownIn p (restrictField J.window h) u (I.unselectedGrowth p u h)

/-- PIECE `GoodNull`. NO SUPPLIER: the marked cuts, and the good cuts, are events up to a null set. -/
def GoodNull (p : PairParameters) : Prop :=
  ∀ μ : Measure AnnularCut, IsFiniteMeasure μ →
    NullMeasurableSet {J : AnnularCut | J.marked} μ ∧
      NullMeasurableSet {J : AnnularCut | J.marked ∧ J.separated ∧ J.outer.matched p} μ

/-- PIECE `FieldLaw` (c1 the window, w2 the mean): the field law of a marked separated cut is a finite measure. -/
def FieldLaw (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, I.marked → I.separated → IsFiniteMeasure (I.gaussian p)

/-- PIECE `Positive`. NO SUPPLIER (lem:matchkernel: `H_I = G_I(E)` is strictly positive). -/
def Positive (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, I.marked → I.separated → I.outer.matched p → 0 < I.successProbability p

/-- PIECE `Rules`. NO SUPPLIER (lem:matchkernel and sec:twoannular): the selected law has the two crossing rules. -/
def Rules (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, I.marked → I.separated → I.outer.matched p → I.twoRules p (I.selected p)

/-- PIECE `Unique782` (node 78.2). -/
def Unique782 (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, I.marked → I.separated → I.outer.matched p →
    ∀ P Q : Measure DirectedPair, I.twoRules p P → I.twoRules p Q → P = Q

/-- PIECE `CrossNull` (c3's piece X). NO SUPPLIER: success is an event up to a null set. -/
def CrossNull (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, I.marked → I.separated →
    NullMeasurableSet {h | I.crossing (I.experiment p h)} (I.gaussian p)

/-- c3's `Nested`, `GraphUnique`, `Exists79`: all three are derived below. -/
def Nested (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, I.marked → I.separated → ∀ᵐ h ∂I.gaussian p,
    ∀ A A', I.lineBefore p h false A → I.lineBefore p h false A' → A.Prefix A' ∨ A'.Prefix A

def GraphUnique (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, I.marked → I.separated → ∀ᵐ h ∂I.gaussian p,
    ∀ s A A', I.graphAt p h s A → I.graphAt p h s A' → A = A'

def Exists79 (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, I.marked → I.separated →
    I.twoGraphs p (I.experiment p) ∧ ∀ s ∈ Ioo 0 I.modulus, I.grows p s (I.unselectedGrowth p s)

/-- PIECE `Measurability` (c3, `QMeas.growth_measurable`; open inside it: `FieldCode`). -/
def Measurability (p : PairParameters) : Prop :=
  Nested p → GraphUnique p → DrivenLines p → Determined p → Exists79 p → CrossNull p →
    AnnularCut.growthMeasurable p

/-! ### Assembly -/

theorem ae_of_ae_law {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {f : α → β}
    {P : β → Prop} (hf : AEMeasurable f μ) (hP : NullMeasurableSet {y | P y} (μ.map f))
    (h : ∀ᵐ x ∂μ, P (f x)) : ∀ᵐ y ∂μ.map f, P y := by
  have hc : NullMeasurableSet {y | ¬ P y} (μ.map f) := hP.compl
  obtain ⟨t, hts, ht, hte⟩ := hc.exists_measurable_subset_ae_eq
  have h0 : μ (f ⁻¹' t) = 0 :=
    measure_mono_null (fun x (hx : f x ∈ t) (hPx : P (f x)) => hts hx hPx) (ae_iff.1 h)
  rw [ae_iff, ← measure_congr hte, Measure.map_apply_of_aemeasurable hf ht, h0]

theorem measurable_modulus : Measurable (fun J : AnnularCut => J.modulus) := by
  have h : Measurable (fun J : AnnularCut =>
      (J.outer, J.stub, J.time, J.modulus, J.driver, J.force)) := comap_measurable _
  exact h.snd.snd.snd.fst

theorem measurableSet_tested : MeasurableSet {T : OuterTrial | T.test = true} := by
  have h : Measurable (fun T : OuterTrial =>
      (T.observation, T.data, T.auxiliary, T.crossing, T.full, T.field, T.test)) := comap_measurable _
  exact h.snd.snd.snd.snd.snd.snd (measurableSet_singleton true)

theorem nested_of (hN : Nesting p) (I : AnnularCut) (hI : I.marked) (hs : I.separated) :
    ∀ᵐ h ∂I.gaussian p, ∀ s A B, I.lineBefore p h s A → I.lineBefore p h s B →
      A.Prefix B ∨ B.Prefix A := by
  filter_upwards [hN I hI hs] with h hh s A B hA hB
  exact lineBefore_nested (hh s) hA hB

theorem unique_of (hN : Nesting p) : GraphUnique p := by
  intro I hI hs
  filter_upwards [hN I hI hs] with h hh s A B hA hB
  exact graphAt_unique (hh s) hA hB

variable {IsLine : (I : AnnularCut) → Fld I.window → Bool → Curve → Prop}

theorem lines_of (hL : LineExists p IsLine) (hM : Merge p IsLine) (I : AnnularCut)
    (hI : I.marked) (hs : I.separated) (s : Bool) (n : ℕ) (hn : 1/((n:ℝ)+1) < I.modulus) :
    ∃ F : Fld I.window → Curve, Measurable F ∧ ∀ᵐ h ∂I.gaussian p, I.lineBefore p h s (F h) ∧
      (∃ w, (F h).finish = pt w ∧ w.re = I.modulus - 1/((n:ℝ)+1)) ∧
      (F h).firstTime (pt '' {z : ℂ | z.re = I.modulus - 1/((n:ℝ)+1)}) = 1 := by
  obtain ⟨F, hF, h⟩ := hL I hI hs s n hn
  refine ⟨F, hF, ?_⟩
  filter_upwards [h, hM I hI hs] with x ⟨hl, hst, he⟩ hm
  exact ⟨⟨hst.1, hst.2.1, hst.2.2.1, hst.2.2.2.1, hm s _ hl, he⟩, hst.2.2.2.2.1, hst.2.2.2.2.2⟩

theorem graphs_of (hJ : Join p) (hL : LineExists p IsLine) (hM : Merge p IsLine) (hN : Nesting p)
    (I : AnnularCut) (hI : I.marked) (hs : I.separated) : I.twoGraphs p (I.experiment p) := by
  have h : ∃ A, I.twoGraphs p A := hJ I hI (lines_of hL hM I hI hs)
    (fun s => (nested_of hN I hI hs).mono fun _ hh => hh s)
  exact Classical.epsilon_spec h

theorem graphs_unique (hN : Nesting p) (I : AnnularCut) (hI : I.marked) (hs : I.separated)
    {A B : Fld I.window → DirectedPair} (hA : I.twoGraphs p A) (hB : I.twoGraphs p B) :
    A =ᵐ[I.gaussian p] B := by
  have one : ∀ (h : Fld I.window) (s : Bool) (C D : Curve),
      (∀ s A A', I.graphAt p h s A → I.graphAt p h s A' → A = A') →
      I.lineOrConst p h s C → I.lineOrConst p h s D → C = D := by
    intro h s C D hu hC hD
    rcases hC with hC | ⟨hC, hC0⟩ <;> rcases hD with hD | ⟨hD, hD0⟩
    · exact hu s C D hC hD
    · exact absurd hC (hD0 C)
    · exact absurd hD (hC0 D)
    · exact hC.trans hD.symm
  filter_upwards [hA.2, hB.2, unique_of hN I hI hs] with h h1 h2 hu
  exact Prod.ext (one h false _ _ hu h1.1 h2.1) (one h true _ _ hu h1.2 h2.2)

/-- At almost every field there is one grown cut at level `s`, and only one. -/
theorem grown_of (hL : LineExists p IsLine) (hM : Merge p IsLine) (hN : Nesting p)
    (hD : DrivenLines p) (hG : Grow) (hDet : Determined p)
    (I : AnnularCut) (hI : I.marked) (hs : I.separated) (s : ℝ) (hsm : s ∈ Ioo 0 I.modulus) :
    ∀ᵐ h ∂I.gaussian p, ∃ J, I.grownIn p h s J ∧ ∀ J', I.grownIn p h s J' → J' = J := by
  have hlines : ∀ᵐ h ∂I.gaussian p, ∀ n : ℕ, 1/((n:ℝ)+1) < I.modulus →
      ∃ A, I.lineBefore p h false A ∧ ∃ w, A.finish = pt w ∧ w.re = I.modulus - 1/((n:ℝ)+1) := by
    rw [ae_all_iff]
    intro n
    by_cases hn : 1/((n:ℝ)+1) < I.modulus
    · obtain ⟨F, _, h⟩ := lines_of hL hM I hI hs false n hn
      filter_upwards [h] with x hx _
      exact ⟨F x, hx.1, hx.2.1⟩
    · exact Eventually.of_forall fun _ h => absurd h hn
  filter_upwards [hlines, hD I hI hs, nested_of hN I hI hs] with h hl hd hn
  have hex : ∃ J, I.grownIn p h s J := by
    have hx : ∀ x < I.modulus, ∃ A : Curve, I.lineBefore p h false A ∧ LineData I A ∧ Driven I A ∧
        ∃ t ∈ unitInterval, x ≤ (value (A.run t)).re := by
      intro x hx
      have hm : 0 < I.modulus := hsm.1.trans hsm.2
      obtain ⟨n, hn'⟩ := exists_nat_one_div_lt (lt_min (sub_pos.2 hx) hm)
      obtain ⟨A, hA, w, hw, hwr⟩ := hl n (hn'.trans_le (min_le_right _ _))
      refine ⟨A, hA, ⟨hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1⟩, hd A hA, 1, unitInterval.one_mem, ?_⟩
      have e : value (A.run 1) = w := congrArg value hw
      rw [e, hwr]
      linarith [hn'.trans_le (min_le_left (I.modulus - x) I.modulus)]
    obtain ⟨A, J, hA, hJ⟩ := hG I hI hs (I.lineBefore p h false) hx s hsm
    exact ⟨J, A, hA, hJ⟩
  obtain ⟨J, A, hA, hJ⟩ := hex
  refine ⟨J, ⟨A, hA, hJ⟩, fun J' ⟨A', hA', hJ'⟩ => ?_⟩
  exact hDet I J' J h s A' A hI hs hA' hA (hd A' hA') (hd A hA) (hn false A' A hA' hA) hJ' hJ

theorem grows_of (hJo : Join p) (hL : LineExists p IsLine) (hM : Merge p IsLine) (hN : Nesting p)
    (hD : DrivenLines p) (hG : Grow) (hDet : Determined p) (hSel : Select p) (hMk : Markov p)
    (hNull : GoodNull p) (hFL : FieldLaw p)
    (I : AnnularCut) (hI : I.marked) (hs : I.separated) (s : ℝ) (hsm : s ∈ Ioo 0 I.modulus) :
    I.grows p s (I.unselectedGrowth p s) := by
  have h : ∃ F, I.grows p s F := by
    obtain ⟨F, hF, hg⟩ := hSel I hI hs s hsm (grown_of hL hM hN hD hG hDet I hI hs s hsm)
    obtain ⟨K, hK, hc⟩ := hMk I hI hs s hsm F hF hg
    have := hFL I hI hs
    have hmk : ∀ᵐ J ∂(I.gaussian p).map F, J.marked :=
      ae_of_ae_law hF (hNull _ inferInstance).1 (hg.mono fun x ⟨A, _, hJ⟩ => hJ.2.1)
    refine ⟨F, hF, hg, K, hK, ?_⟩
    filter_upwards [hc, hmk] with J hJ hm
    exact ⟨hJ, fun hsep => graphs_of hJo hL hM hN J hm hsep⟩
  unfold AnnularCut.unselectedGrowth
  exact @Classical.epsilon_spec _ (I.grows p s) h

theorem restarts_of (hJo : Join p) (hL : LineExists p IsLine) (hM : Merge p IsLine) (hN : Nesting p)
    (hD : DrivenLines p) (hG : Grow) (hDet : Determined p) (hSel : Select p) (hMk : Markov p)
    (hNull : GoodNull p) (hFL : FieldLaw p) (hT : Transport p)
    (I : AnnularCut) (hI : I.marked) (hs : I.separated) (hmt : I.outer.matched p)
    (s : ℝ) (hsm : s ∈ Ioo 0 I.modulus) : I.restarts p s := by
  obtain ⟨hF, hg, K, hK, hc⟩ := grows_of hJo hL hM hN hD hG hDet hSel hMk hNull hFL I hI hs s hsm
  have := hFL I hI hs
  have hmk : ∀ᵐ J ∂(I.gaussian p).map (I.unselectedGrowth p s), J.marked :=
    ae_of_ae_law hF (hNull _ inferInstance).1 (hg.mono fun x ⟨A, _, hJ⟩ => hJ.2.1)
  have hmod : ∀ᵐ J ∂(I.gaussian p).map (I.unselectedGrowth p s), J.modulus = s :=
    ae_of_ae_law hF (measurable_modulus (measurableSet_singleton s)).nullMeasurableSet
      (hg.mono fun x ⟨A, _, hJ⟩ => hJ.2.2.1)
  refine ⟨K, hK, ?_⟩
  filter_upwards [hc, hmk, hmod, hT I hI hs hmt s hsm K hK] with J hJ hm hsJ ht hsep
  obtain ⟨hcross, hgrow⟩ := ht hm hsJ hJ.1 hsep
  refine ⟨hcross, fun u hu => ?_⟩
  have huJ : u ∈ Ioo 0 J.modulus := by rw [hsJ]; exact hu
  have h1 := (grows_of hJo hL hM hN hD hG hDet hSel hMk hNull hFL J hm hsep u huJ).2.1
  have h2 := grown_of hL hM hN hD hG hDet J hm hsep u huJ
  have hlaw := hJ.1
  have h3 : ∀ᵐ h' ∂(K J).map (restrictField J.window),
      J.grownIn p h' u (J.unselectedGrowth p u h') ∧
        ∃ G, J.grownIn p h' u G ∧ ∀ G', J.grownIn p h' u G' → G' = G := by
    rw [hlaw.2]; exact h1.and h2
  filter_upwards [hgrow u hu, ae_of_ae_map hlaw.1 h3] with x hx hy
  obtain ⟨G, _, hun⟩ := hy.2
  exact (hun _ hx).trans (hun _ hy.1).symm

theorem given_of (hNull : GoodNull p) (hR : Rules p) (h78 : Unique782 p)
    (R : Measure OuterTrial) (hK : OuterTrial.observationKernel p R) :
    Given (normalize (R.restrict {x | x.test = true})) OuterTrial.data OuterTrial.crossing
      (fun J => J.selected p) := by
  obtain ⟨_, htest, hmatch, ⟨K, hG, hc⟩, _, _⟩ := hK
  set S := R.restrict {x | x.test = true} with hS
  have hgood : ∀ᵐ x ∂normalize S,
      x.data.marked ∧ x.data.separated ∧ x.data.outer.matched p := by
    refine Measure.ae_smul_measure ?_ _
    have h1 : ∀ᵐ x ∂S, x.test = true := ae_restrict_mem measurableSet_tested
    have h2 : ∀ᵐ x ∂S, (x.test = true ↔ x.success) := ae_restrict_of_ae htest
    filter_upwards [h1, h2, hmatch] with x hx hy hz
    have h := hy.1 hx
    exact ⟨h.2.1, h.2.2.1, h.1 ▸ hz⟩
  have hfin : IsFiniteMeasure (normalize S) := ⟨by
    rw [normalize, Measure.smul_apply, smul_eq_mul]
    exact lt_of_le_of_lt (ENNReal.inv_mul_le_one _) ENNReal.one_lt_top⟩
  have hg : ∀ᵐ J ∂(normalize S).map OuterTrial.data,
      J.marked ∧ J.separated ∧ J.outer.matched p :=
    ae_of_ae_law hG.1 (hNull _ inferInstance).2 hgood
  have heq : K =ᵐ[(normalize S).map OuterTrial.data] fun J => J.selected p := by
    filter_upwards [hg, hc] with J hJ hr
    exact h78 J hJ.1 hJ.2.1 hJ.2.2 _ _ hr (hR J hJ.1 hJ.2.1 hJ.2.2)
  obtain ⟨hF, hGm, hKm, hprob, hrect⟩ := hG
  refine ⟨hF, hGm, hKm.congr heq, ?_, fun A B hA hB => ?_⟩
  · filter_upwards [hprob, heq] with J h1 h2
    rwa [← h2]
  · rw [hrect A B hA hB]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [ae_of_ae_map hF heq] with x hx
    rw [hx]

theorem n79_1_of
    (IsLine : (p : PairParameters) → (I : AnnularCut) → Fld I.window → Bool → Curve → Prop)
    (hLine : ∀ p : PairParameters, p.good → LineExists p (IsLine p))
    (hMerge : ∀ p : PairParameters, p.good → Merge p (IsLine p))
    (hNest : ∀ p : PairParameters, p.good → Nesting p)
    (hJoin : ∀ p : PairParameters, p.good → Join p)
    (hDriven : ∀ p : PairParameters, p.good → DrivenLines p)
    (hGrow : Grow)
    (hDet : ∀ p : PairParameters, p.good → Determined p)
    (hSelect : ∀ p : PairParameters, p.good → Select p)
    (hMarkov : ∀ p : PairParameters, p.good → Markov p)
    (hTransport : ∀ p : PairParameters, p.good → Transport p)
    (hNull : ∀ p : PairParameters, p.good → GoodNull p)
    (hFieldLaw : ∀ p : PairParameters, p.good → FieldLaw p)
    (hPositive : ∀ p : PairParameters, p.good → Positive p)
    (hRules : ∀ p : PairParameters, p.good → Rules p)
    (h782 : ∀ p : PairParameters, p.good → Unique782 p)
    (hCross : ∀ p : PairParameters, p.good → CrossNull p)
    (hMeas : ∀ p : PairParameters, p.good → Measurability p)
    (p : PairParameters) (I : AnnularCut) (hp : p.good)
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
      ∀ s ∈ Ioo 0 I.modulus, I.grows p s (I.unselectedGrowth p s) ∧ I.restarts p s := by
  have hex : ∀ I : AnnularCut, I.marked → I.separated → I.twoGraphs p (I.experiment p) :=
    graphs_of (hJoin p hp) (hLine p hp) (hMerge p hp) (hNest p hp)
  have hgr : ∀ I : AnnularCut, I.marked → I.separated → ∀ s ∈ Ioo 0 I.modulus,
      I.grows p s (I.unselectedGrowth p s) :=
    grows_of (hJoin p hp) (hLine p hp) (hMerge p hp) (hNest p hp) (hDriven p hp) hGrow (hDet p hp)
      (hSelect p hp) (hMarkov p hp) (hNull p hp) (hFieldLaw p hp)
  refine ⟨hex I hI hs, fun A hA => graphs_unique (hNest p hp) I hI hs hA (hex I hI hs),
    hPositive p hp I hI hs hm, hRules p hp I hI hs hm,
    fun R hR => h782 p hp I hI hs hm R _ hR (hRules p hp I hI hs hm),
    fun R hR => given_of (hNull p hp) (hRules p hp) (h782 p hp) R hR, ?_, fun s hsm =>
      ⟨hgr I hI hs s hsm, restarts_of (hJoin p hp) (hLine p hp) (hMerge p hp) (hNest p hp)
        (hDriven p hp) hGrow (hDet p hp) (hSelect p hp) (hMarkov p hp) (hNull p hp)
        (hFieldLaw p hp) (hTransport p hp) I hI hs hm s hsm⟩⟩
  have hnest : Nested p := fun I hI hs =>
    (nested_of (hNest p hp) I hI hs).mono fun _ hh => hh false
  exact hMeas p hp hnest (unique_of (hNest p hp)) (hDriven p hp) (hDet p hp)
    (fun I hI hs => ⟨hex I hI hs, hgr I hI hs⟩) (hCross p hp)

end IGBlueprint.QRoot
end Nc_Root79

section StepsForGroupL

set_option autoImplicit false
noncomputable section Nc_Steps

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

/-- What the other parts of 79.1 supply for a cut: both lines exist up to every level below the modulus, stopped lines
and graphs are unique, a stopped line is an initial piece of the graph, and every growth has the law of a new cut.
`twoGraphs` allows the constant curve where a line does not land. That the lines land with probability one is NOT
supplied; landing with positive probability is part of step 1a. -/
def AnnularCut.linesGiven (p : PairParameters) (I : AnnularCut) : Prop :=
  I.twoGraphs p (I.experiment p) ∧
  (∀ (s : Bool) (n : ℕ), 1/((n:ℝ)+1) < I.modulus → ∀ᵐ h ∂I.gaussian p, ∃ A, I.lineBefore p h s A ∧
    (∃ w, A.finish = pt w ∧ w.re = I.modulus - 1/((n:ℝ)+1)) ∧
    A.firstTime (pt '' {z : ℂ | z.re = I.modulus - 1/((n:ℝ)+1)}) = 1) ∧
  (∀ᵐ h ∂I.gaussian p, ∀ s A G, I.lineBefore p h s A → I.graphAt p h s G → A.Prefix G) ∧
  (∀ᵐ h ∂I.gaussian p, ∀ s A B, I.lineBefore p h s A → I.lineBefore p h s B → A.Prefix B ∨ B.Prefix A) ∧
  (∀ᵐ h ∂I.gaussian p, ∀ s A B, I.graphAt p h s A → I.graphAt p h s B → A = B) ∧
  ∀ s ∈ Ioo 0 I.modulus, I.grows p s (I.unselectedGrowth p s)

/-- Step 1a (lem:matchkernel): the two lines cross with positive probability. -/
theorem crossing_positive (p : PairParameters) (hp : p.good)
    (hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p)
    (I : AnnularCut) (hI : I.marked) (hs : I.separated) (hm : I.outer.matched p) :
    0 < I.successProbability p := by
  sorry

/-- Step 1b (lem:matchkernel): the selected pair has the two conditional laws. -/
theorem crossing_rules (p : PairParameters) (hp : p.good)
    (hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p)
    (I : AnnularCut) (hI : I.marked) (hs : I.separated) (hm : I.outer.matched p) :
    I.twoRules p (I.selected p) := by
  sorry

/-- Check: the two steps are the clauses of 79.1 which nobody has. -/
example (p : PairParameters) (hp : p.good)
    (hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p) :
    ∀ I : AnnularCut, I.marked → I.separated → I.outer.matched p →
      0 < I.successProbability p ∧ I.twoRules p (I.selected p) :=
  fun I hI hs hm => ⟨crossing_positive p hp hL I hI hs hm, crossing_rules p hp hL I hI hs hm⟩

end IGBlueprint

end Nc_Steps
end StepsForGroupL

section StepsCheck
noncomputable section Nc_StepsCheck
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Real
namespace IGBlueprint.QRoot
open AnnularCut

/-- A line which lands on the outer edge is not an initial piece of a line stopped inside the strip. -/
theorem not_prefix_stopped {p : PairParameters} {I : AnnularCut} {h : Fld I.window} {s : Bool} {A A' : Curve}
    (hm : 0 < I.modulus) (hf : A.finish ∈ I.oneEdge) (hA' : I.lineBefore p h s A') : ¬ A.Prefix A' := by
  rintro ⟨t, ht, e⟩
  have h1 : A'.run t ∈ I.oneEdge := by
    have h2 : (A'.part 0 t).finish = A'.run t := IGBlueprint.Lib.N31_6.finish_part A' 0 t
    rw [e] at h2
    exact h2 ▸ hf
  have h3 : A'.run t ∈ I.strip ∪ I.base := hA'.2.2.2.1 (mem_image_of_mem _ ht)
  obtain ⟨z, hz, e1⟩ := h1
  rcases h3 with ⟨w, hw, e2⟩ | ⟨w, hw, e2⟩
  · have : w = z := OnePoint.coe_injective (e2.trans e1.symm)
    subst this
    exact hw.2.ne hz
  · have : w = z := OnePoint.coe_injective (e2.trans e1.symm)
    subst this
    exact hm.ne (hw.symm.trans hz)


/-- The hypothesis of the two steps comes from the pieces of the root of 79.1 other than `Positive` and `Rules`. -/
theorem linesGiven_of {p : PairParameters}
    {IsLine : (I : AnnularCut) → Fld I.window → Bool → Curve → Prop}
    (hJo : Join p) (hL : LineExists p IsLine) (hM : Merge p IsLine) (hN : Nesting p)
    (hD : DrivenLines p) (hG : Grow) (hDet : Determined p) (hSel : Select p) (hMk : Markov p)
    (hNull : GoodNull p) (hFL : FieldLaw p) :
    ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p :=
  fun J hJ hs => ⟨graphs_of hJo hL hM hN J hJ hs,
    fun s n hn => by
      obtain ⟨F, _, h⟩ := lines_of hL hM J hJ hs s n hn
      exact h.mono fun x hx => ⟨F x, hx⟩,
    by
      filter_upwards [hN J hJ hs] with h hh s A G hA hG
      rcases (follower_of_lineBefore hA).nested (hh s) (follower_of_graphAt hG) with h1 | h1
      · exact h1
      · exact absurd h1 (not_prefix_stopped hJ.2.2.2.1 hG.2.2.1 hA),
    nested_of hN J hJ hs, unique_of hN J hJ hs,
    fun s hsm => grows_of hJo hL hM hN hD hG hDet hSel hMk hNull hFL J hJ hs s hsm⟩

/-- The two steps give the pieces `Positive` and `Rules`. -/
theorem pieces_of_steps {p : PairParameters} (hp : p.good)
    (hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p) : Positive p ∧ Rules p :=
  ⟨crossing_positive p hp hL, crossing_rules p hp hL⟩

#print axioms linesGiven_of
end IGBlueprint.QRoot
end Nc_StepsCheck
end StepsCheck
