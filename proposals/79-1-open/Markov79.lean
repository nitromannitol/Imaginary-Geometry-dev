import IGBlueprint.S76LimitData
import IGBlueprint.S29ConesData
import IGBlueprint.S29BanksData
import IGBlueprint.S30AccessData
import IGBlueprint.S60ShoreData
import IGBlueprint.S77OrderedData
import IGBlueprint.Lib.N79_1FieldCode
import IGBlueprint.Lib.N79_1Standard
import IGBlueprint.Lib.N79_1ImageAe
import IGBlueprint.Lib.N2_3Restrict
import IGBlueprint.Lib.N15_1Simple
import IGBlueprint.Lib.N79_1DiscLimit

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


namespace IGBlueprint.QMeas
open IGBlueprint IGBlueprint.Lib MeasureTheory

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

end IGBlueprint.QMeas

namespace IGBlueprint.QRoot
open MeasureTheory ProbabilityTheory Set IGBlueprint AnnularCut

def Markov (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, I.marked → I.separated → ∀ s ∈ Ioo 0 I.modulus,
    ∀ F : Fld I.window → AnnularCut, AEMeasurable F (I.gaussian p) →
      (∀ᵐ h ∂I.gaussian p, I.grownIn p h s (F h)) →
      Conditional (I.gaussian p) F id
        (fun J R => HasLawOn R (restrictField J.window) (J.gaussian p))
end IGBlueprint.QRoot

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.QMarkov

open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace IGBlueprint IGBlueprint.AnnularCut
open IGBlueprint.Lib.N79_1Cross IGBlueprint.Lib.N79_1Field
open scoped Topology ENNReal Distributions Classical

variable {p : PairParameters}

/-! ### Discs inside a window -/

/-- The open discs of a finite list. -/
def coreSet (l : List Disc) : Set ℂ := ⋃ d ∈ l, Lib.N79_1Cross.inner d

def dsc (n : ℕ) : Disc := (Denumerable.eqv Disc).symm n

/-- Among the first `n` rational discs, those lying in the window of `J`. -/
def inside (J : AnnularCut) (n : ℕ) : List Disc :=
  ((List.range n).map dsc).filter fun d => decide (Lib.N79_1Cross.disc d ⊆ points J.window)

/-- The field of the window of `I` outside the closed discs of `l`. -/
def outside (I : AnnularCut) (l : List Disc) : MeasurableSpace (Fld I.window) :=
  observed fun (h : Fld I.window)
    (ψ : {ψ : Test I.window // Disjoint (tsupport (ψ : ℂ → ℝ)) (block l : Set ℂ)}) => h ψ.1

/-- The characteristic value of the zero boundary field of the discs. -/
def discChar (l : List Disc) (f : ℂ → ℝ) : ℂ :=
  ∫ k, cis (k (asTest (win (block l : Set ℂ)) f)) ∂gffLaw (win (block l : Set ℂ)) 0

/-- The characteristic value of the field of the cut `J`. -/
def charInt (p : PairParameters) (J : AnnularCut) (f : ℂ → ℝ) : ℂ :=
  ∫ k, cis (k (asTest J.window f)) ∂J.gaussian p

def meanPair (p : PairParameters) (J : AnnularCut) (f : ℂ → ℝ) : ℝ := ∫ z, J.physicalMean p z * f z

/-- The hypotheses of `Markov`. -/
def Grown (p : PairParameters) (I : AnnularCut) (s : ℝ) (F : Fld I.window → AnnularCut) : Prop :=
  I.marked ∧ I.separated ∧ s ∈ Ioo 0 I.modulus ∧ AEMeasurable F (I.gaussian p) ∧
    ∀ᵐ h ∂I.gaussian p, I.grownIn p h s (F h)

/-! ### The pieces -/

/-- PIECE `CutLaw`. SUPPLIER w2, `QLines.gaussian_prob`. -/
def CutLaw (p : PairParameters) : Prop :=
  ∀ J : AnnularCut, J.marked → IsProbabilityMeasure (J.gaussian p)

/-- PIECE `CutMeasurable`. SUPPLIER c3 (`joint_law_measurable`): the grown cut may be conditioned on. -/
def CutMeasurable (p : PairParameters) : Prop :=
  ∀ (I : AnnularCut) (s : ℝ) (F : Fld I.window → AnnularCut), Grown p I s F →
    (∀ C : Set ℂ, IsCompact C →
      NullMeasurableSet {J : AnnularCut | C ⊆ points J.window} ((I.gaussian p).map F)) ∧
    ∀ f : Test (⊤ : Window), AEMeasurable (fun J => charInt p J f)
      (((I.gaussian p).map F).restrict {J | tsupport (f : ℂ → ℝ) ⊆ points J.window})

/-- PIECE `CutLocal` (IG.tex, proof of lem:matchkernel: the avoidance tests and the stopped codes are functions of the
field off a compact set): that the grown cut is in `B` and leaves the discs `l` in its window is read off the field
outside the discs. -/
def CutLocal (p : PairParameters) : Prop :=
  ∀ (I : AnnularCut) (s : ℝ) (F : Fld I.window → AnnularCut), Grown p I s F →
    ∀ B : Set AnnularCut, MeasurableSet B → ∀ l : List Disc, (block l : Set ℂ) ⊆ points I.window →
      ∃ E : Set (Fld I.window), MeasurableSet[outside I l] E ∧
        ∀ᵐ h ∂I.gaussian p, h ∈ E ↔ F h ∈ B ∧ (block l : Set ℂ) ⊆ points (F h).window

/-- PIECE `DiscMarkov` (Gaussian field theory, no lines): the Markov property of the field of `I` in finitely many
discs, the harmonic part being the conditional mean of the pairing. -/
def DiscMarkov (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, I.marked → ∀ l : List Disc, (block l : Set ℂ) ⊆ points I.window →
    ∀ f : Test (⊤ : Window), tsupport (f : ℂ → ℝ) ⊆ coreSet l →
      ((I.gaussian p)[fun h => cis (h (asTest I.window f)) | outside I l])
        =ᵐ[I.gaussian p]
      fun h => cis (((I.gaussian p)[fun h' => h' (asTest I.window f) | outside I l]) h) * discChar l f

/-- PIECE `DiscLimit` (Gaussian field theory): the discs inside a window exhaust it, and their Green forms converge to
the Green form of the window. -/
def DiscLimit (p : PairParameters) : Prop :=
  ∀ J : AnnularCut, J.marked → ∀ f : Test (⊤ : Window), tsupport (f : ℂ → ℝ) ⊆ points J.window →
    Tendsto (fun n => discChar (inside J n) f * cis (meanPair p J f)) atTop (𝓝 (charInt p J f))

/-- PIECE `CutMean` (IG.tex, "Harmonic uniqueness ... identifies the Gaussian laws"): the harmonic part of the field off
the grown cut is the mean of the grown cut. Its values at the lines and at the outer edge both enter; the comparison
with the radial field stops before the outer edge, so the latter come from the annular side. -/
def CutMean (p : PairParameters) : Prop :=
  ∀ (I : AnnularCut) (s : ℝ) (F : Fld I.window → AnnularCut), Grown p I s F →
    ∀ f : Test (⊤ : Window), ∀ᵐ h ∂I.gaussian p, tsupport (f : ℂ → ℝ) ⊆ points (F h).window →
      Tendsto (fun n => ((I.gaussian p)[fun h' => h' (asTest I.window f) | outside I (inside (F h) n)]) h)
        atTop (𝓝 (meanPair p (F h) f))

/-! ### Tests and discs -/

lemma asTest_coe {U : Window} {f : ℂ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f)
    (hU : tsupport f ⊆ points U) : ⇑(asTest U f) = f := by
  have h : ∃ φ : Test U, ∀ z, φ z = f z := ⟨⟨f, hf, hc, hU⟩, fun _ => rfl⟩
  exact funext (Classical.epsilon_spec h)

lemma asTest_coe' {U : Window} (f : Test (⊤ : Window)) (hU : tsupport (f : ℂ → ℝ) ⊆ points U) :
    ⇑(asTest U f) = f :=
  asTest_coe f.contDiff f.hasCompactSupport hU

lemma mem_inside {J : AnnularCut} {n : ℕ} {d : Disc} :
    d ∈ inside J n ↔ d ∈ (List.range n).map dsc ∧ Lib.N79_1Cross.disc d ⊆ points J.window := by
  simp [inside, List.mem_filter]

lemma block_inside (J : AnnularCut) (n : ℕ) : (block (inside J n) : Set ℂ) ⊆ points J.window :=
  iUnion₂_subset fun _ hd => (mem_inside.1 hd).2

lemma core_sub_block (l : List Disc) : coreSet l ⊆ (block l : Set ℂ) :=
  iUnion₂_mono fun _ _ => Metric.ball_subset_closedBall

lemma cover (J : AnnularCut) {C : Set ℂ} (hC : IsCompact C) (hCJ : C ⊆ points J.window) :
    ∀ᶠ n in atTop, C ⊆ coreSet (inside J n) := by
  have h : ∀ x : C, ∃ i : Disc, (x : ℂ) ∈ Lib.N79_1Cross.inner i ∧ Lib.N79_1Cross.disc i ⊆ points J.window :=
    fun x => exists_disc J.window.isOpen (hCJ x.2)
  choose i hi hiJ using h
  obtain ⟨t, ht⟩ := hC.elim_finite_subcover (fun x : C => Lib.N79_1Cross.inner (i x))
    (fun x => Metric.isOpen_ball) (fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hi _⟩)
  filter_upwards [eventually_ge_atTop (t.sup (fun x => Denumerable.eqv Disc (i x) + 1))] with n hn
  intro x hx
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht hx)
  refine mem_biUnion (x := i y) (mem_inside.2 ⟨?_, hiJ y⟩) hxy
  refine List.mem_map.2 ⟨Denumerable.eqv Disc (i y), List.mem_range.2 ?_, ?_⟩
  · exact lt_of_lt_of_le (Nat.lt_succ_self _)
      (le_trans (Finset.le_sup (f := fun x => Denumerable.eqv Disc (i x) + 1) hy) hn)
  · simp [dsc]

lemma outside_le (I : AnnularCut) (l : List Disc) :
    outside I l ≤ (inferInstance : MeasurableSpace (Fld I.window)) :=
  Measurable.comap_le (measurable_pi_iff.2 fun _ => LQGMetric.measurable_distOn_apply _)

lemma window_le {I J : AnnularCut} {h : Fld I.window} {s : ℝ} (hg : I.grownIn p h s J) :
    J.window ≤ I.window := by
  obtain ⟨A, -, ho, -, -, -, ⟨⟨t, ht, e⟩, -⟩, -⟩ := hg
  have htr : I.stub.trace ⊆ J.stub.trace := by
    rw [← e, IGBlueprint.Lib.N15_1.trace_part J.stub le_rfl ht.1 ht.2]
    exact image_mono (Icc_subset_Icc le_rfl ht.2)
  have hfill : I.fill ⊆ J.fill :=
    compl_subset_compl.2 (connectedComponentIn_mono _ (compl_subset_compl.2 htr))
  have hreg : J.region ⊆ I.region := by
    unfold AnnularCut.region
    rw [ho]
    exact diff_subset_diff_right hfill
  exact interior_mono (preimage_mono hreg)

lemma npre {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {F : α → β}
    (hF : AEMeasurable F μ) {S : Set β} (hS : NullMeasurableSet S (μ.map F)) :
    NullMeasurableSet (F ⁻¹' S) μ := by
  obtain ⟨T, hT, e⟩ : ∃ T, MeasurableSet T ∧ T =ᵐ[μ.map F] S :=
    ⟨toMeasurable (μ.map F) S, measurableSet_toMeasurable _ _, hS.toMeasurable_ae_eq⟩
  exact (hF.nullMeasurable hT).congr (eventuallyEq_set.2 (ae_of_ae_map hF e.mem_iff))

lemma nm_filter {α β : Type*} [MeasurableSpace α] [DecidableEq β] {μ : Measure α} (Q : β → α → Prop)
    [∀ b a, Decidable (Q b a)] (hQ : ∀ b, NullMeasurableSet {a | Q b a} μ) (L : List β) :
    ∀ l : List β, NullMeasurableSet {a | L.filter (fun b => decide (Q b a)) = l} μ := by
  induction L with
  | nil =>
      intro l
      by_cases h : l = []
      · subst h
        simp
      · have h' : ¬([] : List β) = l := fun e => h e.symm
        simp [h']
  | cons b L ih =>
      intro l
      have e : {a | (b :: L).filter (fun c => decide (Q c a)) = l} =
          ({a | Q b a} ∩ {a | b :: L.filter (fun c => decide (Q c a)) = l}) ∪
            ({a | Q b a}ᶜ ∩ {a | L.filter (fun c => decide (Q c a)) = l}) := by
        ext a
        by_cases h : Q b a <;> simp [h]
      rw [e]
      refine ((hQ b).inter ?_).union ((hQ b).compl.inter (ih l))
      cases l with
      | nil => simp
      | cons c t =>
          by_cases h : b = c
          · subst h
            simpa using ih t
          · simp [h]

lemma norm_cis' (x : ℝ) : ‖cis x‖ = 1 := by
  simp [cis, Complex.norm_exp_ofReal_mul_I]

lemma measurable_cis_apply {U : Window} (φ : Test U) : Measurable fun k : Fld U => cis (k φ) := by
  have h : Continuous cis := by
    unfold cis
    fun_prop
  exact h.measurable.comp (LQGMetric.measurable_distOn_apply φ)

/-! ### The weak form -/

theorem weak (hlaw : CutLaw p) (hmeas : CutMeasurable p) (hloc : CutLocal p) (hdm : DiscMarkov p)
    (hdl : DiscLimit p) (hcm : CutMean p) (I : AnnularCut) (s : ℝ) (F : Fld I.window → AnnularCut)
    (hG : Grown p I s F) (f : Test (⊤ : Window)) (B : Set AnnularCut) (hB : MeasurableSet B) :
    ∫ h in {h | F h ∈ B ∧ tsupport (f : ℂ → ℝ) ⊆ points (F h).window},
        cis (h (asTest I.window f)) ∂I.gaussian p =
      ∫ h in {h | F h ∈ B ∧ tsupport (f : ℂ → ℝ) ⊆ points (F h).window},
        charInt p (F h) f ∂I.gaussian p := by
  classical
  obtain ⟨hmk, hsep, hs, hF, hgrow⟩ := hG
  have hG' : Grown p I s F := ⟨hmk, hsep, hs, hF, hgrow⟩
  set P := I.gaussian p with hPdef
  have hP : IsProbabilityMeasure P := hlaw I hmk
  set φ := asTest I.window f with hφ
  set T := tsupport (f : ℂ → ℝ) with hTdef
  have hT : IsCompact T := f.hasCompactSupport.isCompact
  set G := {h : Fld I.window | F h ∈ B ∧ T ⊆ points (F h).window} with hGdef
  have hwin : ∀ C : Set ℂ, IsCompact C →
      NullMeasurableSet {J : AnnularCut | C ⊆ points J.window} (P.map F) := (hmeas I s F hG').1
  have hGm : NullMeasurableSet G P := (hF.nullMeasurable hB).inter (npre hF (hwin T hT))
  have hle : ∀ᵐ h ∂P, (F h).window ≤ I.window := hgrow.mono fun h hh => window_le hh
  have hmarked : ∀ᵐ h ∂P, (F h).marked := hgrow.mono fun h ⟨_, _, hc⟩ => hc.2.1
  set m : List Disc → Fld I.window → ℝ := fun l => P[fun h' => h' φ | outside I l] with hm
  set g : Fld I.window → ℂ := fun h => cis (h φ) with hg
  have hgm : Measurable g := measurable_cis_apply φ
  have hgi : Integrable g P :=
    Integrable.of_bound hgm.aestronglyMeasurable 1 (Eventually.of_forall fun h => by simp [hg, norm_cis'])
  set q : ℕ → Fld I.window → ℂ := fun n h =>
    cis (m (inside (F h) n) h) * discChar (inside (F h) n) f with hq
  set Gn : ℕ → Set (Fld I.window) := fun n => G ∩ {h | T ⊆ coreSet (inside (F h) n)} with hGn
  have hstep : ∀ n, NullMeasurableSet (Gn n) P ∧ AEStronglyMeasurable (q n) (P.restrict (Gn n)) ∧
      (∀ᵐ h ∂P.restrict (Gn n), ‖q n h‖ ≤ 1) ∧ ∫ h in Gn n, g h ∂P = ∫ h in Gn n, q n h ∂P := by
    intro n
    set L := (List.range n).map dsc with hL
    set S : Finset (List Disc) := (L.sublists.toFinset).filter fun l => T ⊆ coreSet l with hS
    set A : List Disc → Set (Fld I.window) := fun l => G ∩ {h | inside (F h) n = l} with hA
    have hSl : ∀ l, NullMeasurableSet {J : AnnularCut | inside J n = l} (P.map F) := fun l =>
      nm_filter (fun d (J : AnnularCut) => Lib.N79_1Cross.disc d ⊆ points J.window)
        (fun d => hwin _ (by exact isCompact_closedBall _ _)) L l
    have hAm : ∀ l, NullMeasurableSet (A l) P := fun l => hGm.inter (npre hF (hSl l))
    have hcover : Gn n = ⋃ l ∈ S, A l := by
      ext h
      simp only [hGn, hA, mem_inter_iff, mem_setOf_eq, mem_iUnion, exists_prop]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨inside (F h) n, ?_, h1, rfl⟩
        rw [hS, Finset.mem_filter, List.mem_toFinset, List.mem_sublists]
        exact ⟨List.filter_sublist, h2⟩
      · rintro ⟨l, hl, h1, rfl⟩
        rw [hS, Finset.mem_filter] at hl
        exact ⟨h1, hl.2⟩
    have hdisj : (S : Set (List Disc)).Pairwise (Function.onFun (AEDisjoint P) A) := by
      intro l _ l' _ hne
      refine Disjoint.aedisjoint (Set.disjoint_left.2 fun h h1 h2 => hne ?_)
      exact h1.2.symm.trans h2.2
    have hl1 : ∀ l ∈ S, AEStronglyMeasurable (q n) (P.restrict (A l)) ∧
        (∀ᵐ h ∂P.restrict (A l), ‖q n h‖ ≤ 1) ∧ ∫ h in A l, g h ∂P = ∫ h in A l, q n h ∂P := by
      intro l hl
      have hTl : T ⊆ coreSet l := (Finset.mem_filter.1 hl).2
      by_cases hbl : (block l : Set ℂ) ⊆ points I.window
      · obtain ⟨S', hS', eS⟩ : ∃ S', MeasurableSet S' ∧ S' =ᵐ[P.map F] {J : AnnularCut | inside J n = l} :=
          ⟨toMeasurable (P.map F) _, measurableSet_toMeasurable _ _, (hSl l).toMeasurable_ae_eq⟩
        obtain ⟨W', hW', eW⟩ : ∃ W', MeasurableSet W' ∧ W' =ᵐ[P.map F] {J : AnnularCut | T ⊆ points J.window} :=
          ⟨toMeasurable (P.map F) _, measurableSet_toMeasurable _ _, (hwin T hT).toMeasurable_ae_eq⟩
        obtain ⟨E, hE, hEe⟩ := hloc I s F hG' (B ∩ W' ∩ S') ((hB.inter hW').inter hS') l hbl
        have hEA : E =ᵐ[P] A l := by
          have h1 := ae_of_ae_map hF eS.mem_iff
          have h2 := ae_of_ae_map hF eW.mem_iff
          refine eventuallyEq_set.2 ?_
          filter_upwards [hEe, h1, h2] with h hh h1 h2
          rw [hh, mem_inter_iff, mem_inter_iff, h1, h2]
          constructor
          · rintro ⟨⟨⟨hb, hw⟩, hi⟩, -⟩
            exact ⟨⟨hb, hw⟩, hi⟩
          · rintro ⟨⟨hb, hw⟩, hi⟩
            refine ⟨⟨⟨hb, hw⟩, hi⟩, ?_⟩
            have hi' : inside (F h) n = l := hi
            rw [← hi']
            exact block_inside _ _
        have hr : P.restrict (A l) = P.restrict E := (Measure.restrict_congr_set hEA).symm
        have hcm' := hdm I hmk l hbl f hTl
        set c : Fld I.window → ℂ := fun h => cis (m l h) * discChar l f with hc
        have hqc : q n =ᵐ[P.restrict (A l)] c := by
          refine (ae_restrict_iff'₀ (hAm l)).2 (Eventually.of_forall fun h hh => ?_)
          have hi : inside (F h) n = l := hh.2
          simp only [hq, hc, hi]
        have hce : P[g | outside I l] =ᵐ[P] c := hcm'
        have hcsm : AEStronglyMeasurable c P :=
          ((stronglyMeasurable_condExp.mono (outside_le I l)).aestronglyMeasurable).congr hce
        have hb1 : ∀ᵐ h ∂P, ‖c h‖ ≤ 1 := by
          have h1 : ∀ᵐ h ∂P, ‖(P[g | outside I l]) h‖ ≤ (P[fun h => ‖g h‖ | outside I l]) h :=
            norm_condExp_le g
          have h2 : (fun h => ‖g h‖) = fun _ : Fld I.window => (1 : ℝ) :=
            funext fun h => norm_cis' _
          rw [h2, condExp_const (outside_le I l)] at h1
          filter_upwards [h1, hce] with h h1 h3
          rwa [← h3]
        refine ⟨(hcsm.restrict).congr hqc.symm, ?_, ?_⟩
        · filter_upwards [hqc, ae_restrict_of_ae hb1] with h h1 h2
          rwa [h1]
        · rw [integral_congr_ae hqc, hr,
            ← setIntegral_condExp (outside_le I l) hgi hE]
          exact integral_congr_ae (ae_restrict_of_ae hce)
      · have h0 : P (A l) = 0 := by
          refine measure_eq_zero_iff_ae_notMem.2 ?_
          filter_upwards [hle] with h hh hmem
          refine hbl (subset_trans ?_ hh)
          have hi : inside (F h) n = l := hmem.2
          rw [← hi]
          exact block_inside _ _
        have hr : P.restrict (A l) = 0 := Measure.restrict_eq_zero.2 h0
        rw [hr]
        exact ⟨aestronglyMeasurable_zero_measure _, by simp, by simp⟩
    have hsm : AEStronglyMeasurable (q n) (P.restrict (Gn n)) := by
      have e : Gn n = ⋃ l : S, A l.1 := by
        rw [hcover]
        ext h
        simp
      rw [e]
      exact aestronglyMeasurable_iUnion_iff.2 fun l => (hl1 l.1 l.2).1
    have hbd : ∀ᵐ h ∂P.restrict (Gn n), ‖q n h‖ ≤ 1 := by
      rw [hcover, ae_restrict_biUnion_finset_iff]
      exact fun l hl => (hl1 l hl).2.1
    have hGnm : NullMeasurableSet (Gn n) P := by
      rw [hcover]
      exact Finset.nullMeasurableSet_biUnion S fun l _ => hAm l
    have hsplit : ∀ k : Fld I.window → ℂ, IntegrableOn k (Gn n) P →
        ∫ h in Gn n, k h ∂P = ∑ l : S, ∫ h in A l.1, k h ∂P := by
      intro k hk
      have e : Gn n = ⋃ l : S, A l.1 := by
        rw [hcover]
        ext h
        simp
      rw [e] at hk ⊢
      rw [integral_iUnion_ae (fun l : S => hAm l.1)
        (fun a b hab => hdisj a.2 b.2 fun h => hab (Subtype.ext h)) hk, tsum_fintype]
    refine ⟨hGnm, hsm, hbd, ?_⟩
    rw [hsplit g hgi.integrableOn, hsplit (q n) (Integrable.of_bound hsm 1 hbd)]
    exact Finset.sum_congr rfl fun l _ => (hl1 l.1 l.2).2.2
  have hmem : ∀ h ∈ G, ∀ᶠ n in atTop, h ∈ Gn n := fun h hh =>
    (cover (F h) hT hh.2).mono fun n hn => ⟨hh, hn⟩
  have hnot : ∀ h ∉ G, ∀ n, h ∉ Gn n := fun h hh n hn => hh hn.1
  have lim1 : Tendsto (fun n => ∫ h, (Gn n).indicator g h ∂P) atTop (𝓝 (∫ h, G.indicator g h ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => hgm.aestronglyMeasurable.indicator₀ (hstep n).1) (integrable_const _)
      (fun n => Eventually.of_forall fun h => ?_) (Eventually.of_forall fun h => ?_)
    · exact le_trans (norm_indicator_le_norm_self _ _) (by simp [hg, norm_cis'])
    · by_cases hh : h ∈ G
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [hmem h hh] with n hn
        rw [indicator_of_mem hn, indicator_of_mem hh]
      · simp only [indicator_of_notMem hh, fun n => indicator_of_notMem (hnot h hh n) g]
        exact tendsto_const_nhds
  have lim2 : Tendsto (fun n => ∫ h, (Gn n).indicator (q n) h ∂P) atTop
      (𝓝 (∫ h, G.indicator (fun h => charInt p (F h) f) h ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => (aestronglyMeasurable_indicator_iff₀ (hstep n).1).2 (hstep n).2.1) (integrable_const _)
      (fun n => ?_) ?_
    · have := (ae_restrict_iff'₀ (hstep n).1).1 (hstep n).2.2.1
      filter_upwards [this] with h hh
      by_cases hmemn : h ∈ Gn n
      · rw [indicator_of_mem hmemn]
        exact hh hmemn
      · rw [indicator_of_notMem hmemn, norm_zero]
        exact zero_le_one
    · filter_upwards [hcm I s F hG' f, hmarked] with h hmean hmk'
      by_cases hh : h ∈ G
      · have h1 : Tendsto (fun n => q n h) atTop (𝓝 (charInt p (F h) f)) := by
          have a := hdl (F h) hmk' f hh.2
          have b : Tendsto (fun n => cis (m (inside (F h) n) h - meanPair p (F h) f)) atTop (𝓝 (cis 0)) := by
            have hc : Continuous cis := by
              unfold cis
              fun_prop
            refine (hc.tendsto 0).comp ?_
            have := (hmean hh.2).sub_const (meanPair p (F h) f)
            simpa only [sub_self, hm] using this
          have c := a.mul b
          have e0 : cis 0 = 1 := by simp [cis]
          rw [e0, mul_one] at c
          refine c.congr fun n => ?_
          have e : cis (meanPair p (F h) f) * cis (m (inside (F h) n) h - meanPair p (F h) f) =
              cis (m (inside (F h) n) h) := by
            unfold cis
            rw [← Complex.exp_add]
            congr 1
            push_cast
            ring
          show discChar (inside (F h) n) f * cis (meanPair p (F h) f) *
              cis (m (inside (F h) n) h - meanPair p (F h) f) = q n h
          rw [mul_assoc, e, mul_comm]
        rw [indicator_of_mem hh]
        refine h1.congr' ?_
        filter_upwards [hmem h hh] with n hn
        rw [indicator_of_mem hn]
      · simp only [indicator_of_notMem hh, fun n => indicator_of_notMem (hnot h hh n) (q n)]
        exact tendsto_const_nhds
  have heq : ∀ n, ∫ h, (Gn n).indicator g h ∂P = ∫ h, (Gn n).indicator (q n) h ∂P := fun n => by
    rw [integral_indicator₀ (hstep n).1, integral_indicator₀ (hstep n).1]
    exact (hstep n).2.2.2
  have := tendsto_nhds_unique (lim1.congr heq) lim2
  rwa [integral_indicator₀ hGm, integral_indicator₀ hGm] at this

/-! ### A countable determining family -/

def gen (j : Index) : Test (⊤ : Window) := TestFunction.ofSupportedIn (subset_univ _) (seq j.1 j.2)

def comb (c : Index →₀ ℚ) : Test (⊤ : Window) := ∑ j ∈ c.support, (c j : ℝ) • gen j

lemma comb_apply (c : Index →₀ ℚ) (z : ℂ) : comb c z = ∑ j ∈ c.support, (c j : ℝ) * gen j z := by
  unfold comb
  induction c.support using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
      rfl

lemma gen_zero (j : Index) {z : ℂ} (hz : z ∉ (block j.1 : Set ℂ)) : gen j z = 0 :=
  (seq j.1 j.2).zero_on_compl hz

lemma tsupport_gen (j : Index) : tsupport (gen j : ℂ → ℝ) ⊆ (block j.1 : Set ℂ) :=
  closure_minimal (fun z hz => by_contra fun h => hz (gen_zero j h)) (block j.1).isCompact.isClosed

lemma tsupport_comb {U : Window} (c : Index →₀ ℚ) (hc : ∀ j ∈ c.support, (block j.1 : Set ℂ) ⊆ U) :
    tsupport (comb c : ℂ → ℝ) ⊆ points U := by
  have hK : IsClosed (⋃ j ∈ c.support, (block j.1 : Set ℂ)) :=
    c.support.finite_toSet.isClosed_biUnion fun j _ => (block j.1).isCompact.isClosed
  refine subset_trans (closure_minimal (fun z hz => by_contra fun h => hz ?_) hK) (iUnion₂_subset hc)
  rw [comb_apply]
  exact Finset.sum_eq_zero fun j hj => by
    rw [gen_zero j fun hz' => h (mem_biUnion hj hz'), mul_zero]

lemma code_eq {U : Window} {j : Index} (hj : (block j.1 : Set ℂ) ⊆ U) (h : Fld U) :
    code U h j = h (asTest U (gen j)) := by
  have e : TestFunction.ofSupportedIn hj (seq j.1 j.2) = asTest U (gen j) := by
    refine DFunLike.coe_injective ?_
    rw [asTest_coe' (gen j) (subset_trans (tsupport_gen j) hj)]
    rfl
  simp only [code, dif_pos hj, e]

lemma pair_comb {U : Window} (c : Index →₀ ℚ) (hc : ∀ j ∈ c.support, (block j.1 : Set ℂ) ⊆ U) (h : Fld U) :
    h (asTest U (comb c)) = ∑ j ∈ c.support, (c j : ℝ) * code U h j := by
  have e : asTest U (comb c) = ∑ j ∈ c.support, (c j : ℝ) • asTest U (gen j) := by
    refine DFunLike.coe_injective (funext fun z => ?_)
    rw [asTest_coe' (comb c) (tsupport_comb c hc), comb_apply]
    have hs : ∀ t : Finset Index, t ⊆ c.support →
        (∑ j ∈ t, (c j : ℝ) • asTest U (gen j)) z = ∑ j ∈ t, (c j : ℝ) * gen j z := by
      intro t
      induction t using Finset.induction with
      | empty => intro _; simp
      | insert a t ha ih =>
          intro hsub
          have ha' := hsub (Finset.mem_insert_self a t)
          rw [Finset.sum_insert ha, Finset.sum_insert ha,
            ← ih (subset_trans (Finset.subset_insert a t) hsub)]
          have e1 : asTest U (gen a) z = gen a z :=
            congrFun (asTest_coe' (gen a) (subset_trans (tsupport_gen a) (hc a ha'))) z
          rw [← e1]
          rfl
    exact (hs c.support subset_rfl).symm
  rw [e, map_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [map_smul, code_eq (hc j hj), smul_eq_mul]

theorem law_ext (U : Window) (μ ν : Measure (Fld U)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (H : ∀ c : Index →₀ ℚ, (∀ j ∈ c.support, (block j.1 : Set ℂ) ⊆ U) →
      ∫ k, cis (k (asTest U (comb c))) ∂μ = ∫ k, cis (k (asTest U (comb c))) ∂ν) : μ = ν := by
  classical
  have key : μ.map (code U) = ν.map (code U) := by
    have hμ : IsProbabilityMeasure (μ.map (code U)) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_code U).aemeasurable).2 inferInstance
    have hν : IsProbabilityMeasure (ν.map (code U)) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_code U).aemeasurable).2 inferInstance
    have hfin : ∀ S : Finset Index, (μ.map (code U)).map S.restrict = (ν.map (code U)).map S.restrict := by
      intro S
      have hr : Measurable (S.restrict ∘ code U) := (Finset.measurable_restrict S).comp (measurable_code U)
      rw [Measure.map_map (Finset.measurable_restrict S) (measurable_code U),
        Measure.map_map (Finset.measurable_restrict S) (measurable_code U)]
      have h1 : IsProbabilityMeasure (μ.map (S.restrict ∘ code U)) :=
        (Measure.isProbabilityMeasure_map_iff hr.aemeasurable).2 inferInstance
      have h2 : IsProbabilityMeasure (ν.map (S.restrict ∘ code U)) :=
        (Measure.isProbabilityMeasure_map_iff hr.aemeasurable).2 inferInstance
      set E : (Measure (Fld U)) → (S → ℝ) → ℂ := fun κ t =>
        ∫ k, cis (∑ j : S, t j * code U k j.1) ∂κ with hE
      have hcont : ∀ (κ : Measure (Fld U)) [IsProbabilityMeasure κ], Continuous (E κ) := by
        intro κ _
        refine continuous_of_dominated (bound := fun _ => 1) (fun t => ?_)
          (fun t => Eventually.of_forall fun k => (norm_cis' _).le) (integrable_const _)
          (Eventually.of_forall fun k => ?_)
        · have hc : Continuous cis := by
            unfold cis
            fun_prop
          refine (hc.measurable.comp (Finset.measurable_sum _ fun j _ => ?_)).aestronglyMeasurable
          exact ((measurable_pi_apply j.1).comp (measurable_code U)).const_mul _
        · unfold cis
          fun_prop
      have hdense : DenseRange (fun (t : S → ℚ) (j : S) => (t j : ℝ)) :=
        DenseRange.piMap (f := fun (_ : S) (x : ℚ) => (x : ℝ)) fun _ => Rat.denseRange_cast
      have hEq : E μ = E ν := by
        refine hdense.equalizer (hcont μ) (hcont ν) (funext fun t => ?_)
        set c : Index →₀ ℚ := Finsupp.onFinset S
          (fun j => if hj : j ∈ S then (if (block j.1 : Set ℂ) ⊆ U then t ⟨j, hj⟩ else 0) else 0)
          (fun j hj => by_contra fun h => hj (dif_neg h)) with hc
        have hfit : ∀ j ∈ c.support, (block j.1 : Set ℂ) ⊆ U := by
          intro j hj
          by_contra h
          apply Finsupp.mem_support_iff.1 hj
          simp [hc, h]
        have hsum : ∀ k : Fld U, ∑ j : S, (t j : ℝ) * code U k j.1 = k (asTest U (comb c)) := by
          intro k
          rw [pair_comb c hfit]
          have hsub : c.support ⊆ S := Finsupp.support_onFinset_subset
          rw [Finset.sum_subset hsub (fun j _ hj => by
            rw [Finsupp.notMem_support_iff.1 hj]
            simp), ← Finset.sum_coe_sort S (fun j => (c j : ℝ) * code U k j)]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases h : (block j.1.1 : Set ℂ) ⊆ U
          · have : c j.1 = t j := by simp [hc, j.2, h]
            rw [this]
          · have : code U k j.1 = 0 := by simp [code, h]
            rw [this, mul_zero, mul_zero]
        simp only [Function.comp_apply, hE, hsum]
        exact H c hfit
      refine Measure.ext_of_charFunDual (funext fun L => ?_)
      have hL : ∀ x : S → ℝ, L x = ∑ j : S, L (Pi.single j 1) * x j := by
        intro x
        conv_lhs => rw [← Finset.univ_sum_single x]
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have : (Pi.single j (x j) : S → ℝ) = x j • Pi.single j 1 := by
          rw [← Pi.single_smul, smul_eq_mul, mul_one]
        rw [this, map_smul, smul_eq_mul, mul_comm]
      have hF : ∀ (κ : Measure (Fld U)), charFunDual (κ.map (S.restrict ∘ code U)) L =
          E κ (fun j => L (Pi.single j 1)) := by
        intro κ
        rw [charFunDual_apply, integral_map hr.aemeasurable]
        · refine integral_congr_ae (Eventually.of_forall fun k => ?_)
          simp only [cis, Function.comp_apply]
          rw [hL]
          rfl
        · exact Measurable.aestronglyMeasurable (by fun_prop)
      rw [hF, hF, hEq]
    have h1 : IsProjectiveLimit (μ.map (code U)) (fun S : Finset Index => (μ.map (code U)).map S.restrict) :=
      fun _ => rfl
    have h2 : IsProjectiveLimit (ν.map (code U)) (fun S : Finset Index => (μ.map (code U)).map S.restrict) :=
      fun S => (hfin S).symm
    exact h1.unique h2
  rw [← map_decode U μ, ← map_decode U ν, key]

lemma measurable_restrictField {U V : Window} (hVU : V ≤ U) :
    Measurable (restrictField V : Fld U → Fld V) := by
  refine (embedding_code V).measurable_comp_iff.1 (measurable_pi_iff.2 fun j => ?_)
  by_cases hj : (block j.1 : Set ℂ) ⊆ V
  · have e : (fun h : Fld U => code V (restrictField V h) j) = fun h => h (asTest U (gen j)) := by
      funext h
      rw [code_eq hj, IGBlueprint.Lib.N2_3R.restrictField_apply hVU]
      rw [asTest_coe' (gen j) (subset_trans (tsupport_gen j) hj)]
    exact e ▸ LQGMetric.measurable_distOn_apply _
  · have e : (fun h : Fld U => code V (restrictField V h) j) = fun _ => 0 := by
      funext h
      simp [code, hj]
    exact e ▸ measurable_const

/-! ### The root -/

theorem markov_of (hlaw : CutLaw p) (hmeas : CutMeasurable p) (hloc : CutLocal p) (hdm : DiscMarkov p)
    (hdl : DiscLimit p) (hcm : CutMean p) : IGBlueprint.QRoot.Markov p := by
  classical
  intro I hmk hsep s hs F hF hgrow
  have hG : Grown p I s F := ⟨hmk, hsep, hs, hF, hgrow⟩
  set P := I.gaussian p with hPdef
  have hP : IsProbabilityMeasure P := hlaw I hmk
  have hsb : StandardBorelSpace (Fld I.window) := LQGMetric.standardBorelSpace_distOn I.window
  have hne : Nonempty (Fld I.window) := ⟨0⟩
  set K := condDistrib id F P with hK
  have hμF : IsProbabilityMeasure (P.map F) := (Measure.isProbabilityMeasure_map_iff hF).2 inferInstance
  have hpair : AEMeasurable (fun h => (F h, h)) P := hF.prodMk aemeasurable_id
  have hdis : (P.map F) ⊗ₘ K = P.map (fun h => (F h, h)) := compProd_map_condDistrib hF aemeasurable_id
  refine ⟨K, ⟨hF, aemeasurable_id, K.measurable.aemeasurable, Eventually.of_forall fun J => inferInstance,
    fun A B hA hB => ?_⟩, ?_⟩
  · have h1 := congrArg (fun κ : Measure (AnnularCut × Fld I.window) => κ (A ×ˢ B)) hdis
    simp only [Measure.compProd_apply_prod hA hB] at h1
    rw [Measure.map_apply_of_aemeasurable hpair (hA.prod hB),
      Measure.restrict_map_of_aemeasurable hF hA,
      lintegral_map' (K.measurable_coe hB).aemeasurable (hF.restrict.mono_measure (by exact le_rfl))] at h1
    exact h1.symm
  · have hmarkedJ : ∀ᵐ J ∂P.map F, J.marked :=
      IGBlueprint.Lib.N79_1Image.ae_map_of_standard hF (hgrow.mono fun h ⟨_, _, hc⟩ => hc.2.1)
    have hleJ : ∀ᵐ J ∂P.map F, J.window ≤ I.window :=
      IGBlueprint.Lib.N79_1Image.ae_map_of_standard hF (hgrow.mono fun h hh => window_le hh)
    have hchar : ∀ f : Test (⊤ : Window), ∀ᵐ J ∂P.map F, tsupport (f : ℂ → ℝ) ⊆ points J.window →
        ∫ k, cis (k (asTest I.window f)) ∂K J = charInt p J f := by
      intro f
      set W := {J : AnnularCut | tsupport (f : ℂ → ℝ) ⊆ points J.window} with hW
      have hWm : NullMeasurableSet W (P.map F) := (hmeas I s F hG).1 _ f.hasCompactSupport.isCompact
      obtain ⟨T, hT, eT⟩ : ∃ T, MeasurableSet T ∧ T =ᵐ[P.map F] W :=
        ⟨toMeasurable (P.map F) _, measurableSet_toMeasurable _ _, hWm.toMeasurable_ae_eq⟩
      set ν := (P.map F).restrict T with hν
      have hνW : ν = (P.map F).restrict W := Measure.restrict_congr_set eT
      set g : AnnularCut × Fld I.window → ℂ := fun z => cis (z.2 (asTest I.window f)) with hg
      have hgm : Measurable g := (measurable_cis_apply _).comp measurable_snd
      set u : AnnularCut → ℂ := fun J => ∫ k, cis (k (asTest I.window f)) ∂K J with hu
      set v : AnnularCut → ℂ := fun J => charInt p J f with hv
      have husm : StronglyMeasurable u :=
        (measurable_cis_apply (asTest I.window f)).stronglyMeasurable.integral_kernel (κ := K)
      have hui : Integrable u ν := by
        refine Integrable.of_bound husm.aestronglyMeasurable 1 (Eventually.of_forall fun J => ?_)
        refine le_trans (norm_integral_le_of_norm_le_const (C := 1)
          (Eventually.of_forall fun k => (norm_cis' _).le)) ?_
        simp
      have hvm : AEMeasurable v ν := by
        rw [hνW]
        exact (hmeas I s F hG).2 f
      have hvi : Integrable v ν := by
        refine Integrable.of_bound hvm.aestronglyMeasurable 1 ?_
        filter_upwards [ae_restrict_of_ae hmarkedJ] with J hJ
        have := hlaw J hJ
        refine le_trans (norm_integral_le_of_norm_le_const (C := 1)
          (Eventually.of_forall fun k => (norm_cis' _).le)) ?_
        simp
      have hae : u =ᵐ[ν] v := by
        refine Integrable.ae_eq_of_forall_setIntegral_eq u v hui hvi fun B hB _ => ?_
        have hBT : MeasurableSet (B ∩ T) := hB.inter hT
        have e1 : ν.restrict B = (P.map F).restrict (B ∩ T) := Measure.restrict_restrict hB
        have hsets : F ⁻¹' (B ∩ T) =ᵐ[P] {h | F h ∈ B ∧ tsupport (f : ℂ → ℝ) ⊆ points (F h).window} := by
          refine eventuallyEq_set.2 ?_
          filter_upwards [ae_of_ae_map hF eT.mem_iff] with h hh
          exact and_congr Iff.rfl hh
        have lhs : ∫ J in B ∩ T, u J ∂P.map F = ∫ h in F ⁻¹' (B ∩ T), cis (h (asTest I.window f)) ∂P := by
          have a : ∫ z in (B ∩ T) ×ˢ univ, g z ∂((P.map F) ⊗ₘ K) =
              ∫ J in B ∩ T, ∫ k in univ, g (J, k) ∂K J ∂P.map F := by
            refine Measure.setIntegral_compProd hBT MeasurableSet.univ ?_
            exact (Integrable.of_bound hgm.aestronglyMeasurable 1
              (Eventually.of_forall fun z => (norm_cis' _).le)).integrableOn
          simp only [Measure.restrict_univ] at a
          rw [hdis, setIntegral_map (hBT.prod MeasurableSet.univ) hgm.aestronglyMeasurable hpair] at a
          have e2 : (fun h => (F h, h)) ⁻¹' ((B ∩ T) ×ˢ univ) = F ⁻¹' (B ∩ T) := by
            ext h
            simp
          rw [e2] at a
          exact a.symm
        have rhs : ∫ J in B ∩ T, v J ∂P.map F = ∫ h in F ⁻¹' (B ∩ T), charInt p (F h) f ∂P := by
          have e3 : (P.map F).restrict (B ∩ T) = (P.restrict (F ⁻¹' (B ∩ T))).map F :=
            Measure.restrict_map_of_aemeasurable hF hBT
          have hvs : AEStronglyMeasurable v ((P.restrict (F ⁻¹' (B ∩ T))).map F) := by
            rw [← e3]
            exact hvm.aestronglyMeasurable.mono_measure (Measure.restrict_mono inter_subset_right le_rfl)
          rw [e3, integral_map hF.restrict hvs]
        rw [e1, lhs, rhs, setIntegral_congr_set hsets, setIntegral_congr_set hsets]
        exact weak hlaw hmeas hloc hdm hdl hcm I s F hG f B hB
      rw [hνW] at hae
      exact (ae_restrict_iff'₀ hWm).1 hae
    have hall : ∀ᵐ J ∂P.map F, ∀ c : Index →₀ ℚ, tsupport (comb c : ℂ → ℝ) ⊆ points J.window →
        ∫ k, cis (k (asTest I.window (comb c))) ∂K J = charInt p J (comb c) :=
      ae_all_iff.2 fun c => hchar (comb c)
    filter_upwards [hall, hmarkedJ, hleJ] with J hc hm hle
    have hres := measurable_restrictField (U := I.window) hle
    refine ⟨hres.aemeasurable, ?_⟩
    have h1 : IsProbabilityMeasure ((K J).map (restrictField J.window)) :=
      (Measure.isProbabilityMeasure_map_iff hres.aemeasurable).2 inferInstance
    have h2 : IsProbabilityMeasure (J.gaussian p) := hlaw J hm
    refine law_ext J.window _ _ fun c hfit => ?_
    have hsupp := tsupport_comb c hfit
    rw [integral_map hres.aemeasurable (measurable_cis_apply _).aestronglyMeasurable]
    refine Eq.trans ?_ (hc c hsupp)
    refine integral_congr_ae (Eventually.of_forall fun k => ?_)
    show cis (restrictField J.window k (asTest J.window (comb c))) = cis (k (asTest I.window (comb c)))
    rw [IGBlueprint.Lib.N2_3R.restrictField_apply hle]
    rw [asTest_coe' (comb c) hsupp]

/-! ### `DiscLimit` is proved -/

/-- PIECE `CutAdmissible`. SUPPLIER w2 (`cut_window_admissible`, `physicalMean_harmonic`). -/
def CutAdmissible (p : PairParameters) : Prop :=
  ∀ J : AnnularCut, J.marked →
    LQGMetric.ZBAdmissible J.window ∧ LocallyIntegrableOn (J.physicalMean p) (points J.window)

lemma cutLaw_of (h : CutAdmissible p) : CutLaw p := fun J hJ =>
  IGBlueprint.Lib.N25_2.isProbabilityMeasure_gffLaw (h J hJ).1 (h J hJ).2

lemma inside_sublist (J : AnnularCut) {a b : ℕ} (h : a ≤ b) : (inside J a).Sublist (inside J b) :=
  (((List.range_sublist.2 h).map dsc).filter _)

theorem disc_limit (hadm : CutAdmissible p) : DiscLimit p := by
  intro J hJ f hf
  refine IGBlueprint.Lib.N79_1Disc.tendsto_integral_cis_exhaustion
    (fun n => win (block (inside J n) : Set ℂ)) (fun a b h => ?_) (fun n => ?_) (fun C hC hCJ => ?_)
    (hadm J hJ).1 (fun n => ?_) (hadm J hJ).2 f.contDiff f.hasCompactSupport hf
  · exact interior_mono (iUnion₂_subset fun d hd =>
      subset_biUnion_of_mem (u := fun d => (Lib.N79_1Cross.disc d : Set ℂ)) ((inside_sublist J h).subset hd))
  · exact interior_subset.trans (block_inside J n)
  · exact (cover J hC hCJ).mono fun n hn => hn.trans
      (interior_maximal (core_sub_block _) (isOpen_biUnion fun _ _ => Metric.isOpen_ball))
  · exact LQGMetric.zbAdmissible_of_isBounded
      ((block (inside J n)).isCompact.isBounded.subset interior_subset)

theorem markov_of_admissible (hadm : CutAdmissible p) (hmeas : CutMeasurable p) (hloc : CutLocal p)
    (hdm : DiscMarkov p) (hcm : CutMean p) : IGBlueprint.QRoot.Markov p :=
  markov_of (cutLaw_of hadm) hmeas hloc hdm (disc_limit hadm) hcm

end IGBlueprint.QMarkov

#print axioms IGBlueprint.QMarkov.markov_of
#print axioms IGBlueprint.QMarkov.markov_of_admissible
