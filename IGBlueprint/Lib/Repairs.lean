import IGBlueprint.S81EndsData
import IGBlueprint.S80EntranceData
import IGBlueprint.S76LimitData
import IGBlueprint.S76WeldingData
import IGBlueprint.S72Collision
import IGBlueprint.S72ThresholdData
import IGBlueprint.S71SummaryData
import IGBlueprint.S63HostData
import IGBlueprint.S62ReceiverData
import IGBlueprint.S62TerminalData
import IGBlueprint.S53Readings
import IGBlueprint.S50ProperData
import IGBlueprint.S46Visits
import IGBlueprint.S33VisitsData
import IGBlueprint.S25Germ
import IGBlueprint.S19Data

/-!
# Proposed repairs of the frozen statements

The text of every change proposed in `planning/REPAIRS.md`, under the headings R1 to R32 of that list.
R31 stands before R10, because it belongs to the same nodes as R9.
A name with a prime replaces the frozen name without it. Statements are given as `def ... : Prop`.
Nothing is proved here and nothing is claimed beyond the fact that the texts elaborate. Theorems about
some of them (existence of the mirrored field, frozen form implied by the corrected one, and so on)
are in the files `DefectA0*.lean`, `RepairsThick.lean`, `RepairsCone.lean` and `N25_6Fin*.lean`.

"Same text" means: the frozen text with the corrected definition in place of the old one.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.Repairs

/-! ## R1. The mirrored field -/

/-- Replaces `flipField` (`HighSlit.lean:27`). The value on a test function is minus the value on the
reflected test function. No other text changes: `Arrival.viewed` and `SharedEnd.field` then become
the two definitions below. -/
def flipField' (h : HField) : HField :=
  Classical.epsilon fun k => ∀ φ : HTest, k φ = -h (asTest hWin fun z => φ (-star z))

/-- Same text as `Arrival.viewed`. -/
def viewed' (a : Arrival) (s : Side) : HField :=
  let f := moveField hWin (a.port s) 0 a.unzipped
  s.select (flipField' f) f

/-- Same text as `SharedEnd.field`. -/
def endField' (E : SharedEnd) (a : Arrival) :=
  let h := E.ori.select (flipField' a.angleField) a.angleField
  coordField (hCap 2) (localCoord E.f) E.arg (chi a.k) h

/-! ## R2. One jointly measurable choice of the field graphs -/

/-- One measurable function of parameter, word and field which is a field graph for every word that
has one. -/
def JointGraph (S : ℝ × Word × HField → Curve) : Prop :=
  Measurable S ∧ ∀ (q : ℝ) (w : Word), 0 < q → w.ready → (∃ G, FieldGraph q w G) →
    FieldGraph q w fun h => S (q,w,h)

/-- Replaces `graphPath` (`Couplings.lean:44`). -/
def graphPath' (q : ℝ) (w : Word) (h : HField) : Curve :=
  Classical.epsilon JointGraph (q,w,h)

/-- The same for the radial paths. -/
def JointDisk (S : (ℝ × ℝ × ℝ) × CircleWord × DiskField → Radial) : Prop :=
  Measurable S ∧ ∀ (q b C : ℝ) (a : CircleWord), 0 < q → a.ordered →
    (∃ F, DiskVersion q b C a F) → DiskVersion q b C a fun h => S ((q,b,C),a,h)

/-- Replaces `diskVersion` (`Targets.lean:62`). -/
def diskVersion' (q b C : ℝ) (a : CircleWord) (h : DiskField) : Radial :=
  Classical.epsilon JointDisk ((q,b,C),a,h)

/-- The two new lemmas that this change needs. -/
def JointGraphExists : Prop := ∃ S, JointGraph S
def JointDiskExists : Prop := ∃ S, JointDisk S

/-! ## R3. Banks of the proper branch against the original boundary walks -/

/-- Replaces `originalBankMatch` (`S66Proper.lean:15`). The bank goes out from an interior point. Away
from the target it is compared with the end of a stopped original walk of the same colour. -/
def originalBankMatch' (K : ℝ) (w : Word) (u : ℂ) (g : HField) :=
  ∀ s, ∀ t ∈ Ioo (0 : ℝ) 1, ∃ c ∈ radialComparisons K w u, c.available K w g ∧
    (((geometricBanks K w u g s).part t 1).map (coverIn u)).suffixOf (c.originalArm K w g s)

/-- Same text as `lowerProper`. -/
def lowerProper' (K : ℝ) (w : Word) (u : ℂ) :=
  liftedGeometry K w u ∧ properProduct K w u ∧
  ∀ᵐ g ∂w.field K, originalBankMatch' K w u g ∧
    let Z := geometricBanks K w u g
    let X := fullLift K w u g
    Z.ordered X ∧ ∀ C ∈ Z.disks, ∀ s, BackwardsOn X (Z.across C s)

/-! ## R4. The shore on which a stopped bank lands -/

/-- Replaces `StopAccess.isMatching` (`LowStops.lean:32`): bank `e` lands on the ray `e.opp` of the
inward chart. -/
def isMatching' (a : StopAccess) (K : ℝ) (w : Word) (e : Side) (X : Curve) :=
  let x := (value a.vertex).re
  a.shore = e.opp ∧ a.time ∈ Ioo 0 1 ∧ X.run a.time = a.vertex ∧
  a.vertex = realPt x ∧ x ∈ e.opp.ray ∧ x ∉ w.breaks ∧
  a.reading = -(w.cum e.opp |x|) * lam K ∧
  a.child.start = a.vertex ∧ a.child.finish = pt 0 ∧
  a.continuing.start = a.vertex ∧ a.continuing.finish = pole ∧
  a.child.trace ⊆ closure e.opp.physicalRay ∧
  a.continuing.trace ⊆ closure e.opp.physicalRay ∧
  a.child.trace ∩ a.continuing.trace = {a.vertex}

/-- The first clause of 67.2, for each `s`. -/
def tail' (K : ℝ) (w : Word) (u : ℂ) (g : HField) (s : Side) :=
  let X := targetBranch K w (pt u) g
  let B := (stoppedBank K w u g s).after (stoppedArm K w u g s)
  B.start = (stoppedArm K w u g s).finish ∧
    B.finish = pt 0 ∧ B.trace ⊆ closure s.opp.physicalRay ∧
    ∀ y ∈ X.trace ∩ s.opp.physicalRay, y ∈ B.trace

/-- Replaces `WitnessStops` (`S68Order.lean:11`). -/
def WitnessStops' (d : TargetFrame) (u : ℂ) (C : Chamber) (D₀ : RoundCell) :=
  let q := d.relative D₀ u
  let F := d.toCell D₀
  let h := d.gapField D₀
  let P := d.entered C
  let e := d.p
  ∀ s : Side,
    let A := stoppedArm d.K (D₀.b.innerWord d.K) q h s
    let B := stoppedArm d.K d.w u d.g s
    let Y := d.ambient s
    let S := {x : ℝ | realPt x ∈ P.trace ∧
      if s = .left then max 0 e < x else x < min 0 e}
    ∃ p ∈ S, (if s = .left then IsLeast S p else IsGreatest S p) ∧
      B.finish = realPt p ∧
      ∃ T : Curve, T.subarc Y ∧ B = (A.map F).join T

/-! ## R5. The sheet of a lifted whole-plane curve -/

/-- Replaces `heldLift` (`S77Ordered.lean:49`). The height is read at the first point of the lift over
the unit circle, in the clock of the lift. -/
def heldLift' (A : Curve) : Passage :=
  Classical.epsilon fun a : Passage =>
    a.lifts A ∧ (a.pos (sInf {s | 0 ≤ (a.pos s).re})).im ∈ Ico 0 fullTurn

/-- Same text as `pairComponents`. -/
def pairComponents' (p : PairParameters) (A : Curve) (M : Measure Curve) :=
  let a := heldLift' A
  let c := a.translate 1
  let L := {l : Lens | l.incident a c ∧ l.scaled}
  let part := fun (l : Lens) B => l.traversal (relativeLift a B).packedLine
  (∀ U, IsComp (a.gapRegion c) U → ∃! l ∈ L, points l.dom = U) ∧
    (∀ l ∈ L, HasLawOn M (part l) (chordal p.q p.word)) ∧
    iIndepFun (fun l : L => part l.val) M ∧
    (∀ᵐ B ∂M, let b := relativeLift a B
      orderedLifts a b (A,B) ∧
      (∀ l ∈ L, l.crosses b.packedLine) ∧
      ∀ l j, l ∈ L → j ∈ L → a.packedLine.precedes l.exit j.entry →
        b.packedLine.precedes l.exit j.entry)

/-- Same text as `OrderedResampling`. -/
def OrderedResampling' (p : PairParameters) (P : Measure DirectedPair) :=
  IsProbabilityMeasure P ∧ (∀ᵐ x ∂P, x.1 ∈ properCurves ∧ x.2 ∈ properCurves) ∧
    Conditional P Prod.fst Prod.snd (pairComponents' p) ∧
    Conditional P Prod.snd Prod.fst (pairComponents' p.swap)

/-- 77.1, same text. -/
def n77_1' : Prop := ∀ (p : PairParameters), p.good →
    ProbKernelOn univ (canonicalPair p) ∧
    ∀ P : Measure DirectedPair, OrderedResampling' p P ↔
      ∃! η : Measure ℝ, IsProbabilityMeasure η ∧ P = Measure.bind η (canonicalPair p)

/-- Replaces `coordinateRay` (`S77Ordered.lean:104`): also the marks of the ray are fixed, at the times
at which the tip is visited once. (`singleTip` itself is defined through `coordinateRay`, so its text is
written out.) -/
def coordinateRay' (A : Curve) : PlaneRay :=
  Classical.epsilon fun e : PlaneRay => e.generated ∧
    Tendsto e.η atTop (Bornology.cobounded ℂ) ∧ e.path = A ∧
      ∀ s, A.times (pt (e.η s)) = {e.capTime A s} → e.banksAt s

/-- Optional: replaces `retainedPair`; the end of the first stub is read in the clock of `A`. -/
def retainedPair' (A : Curve) (s t : ℝ) :=
  let B := invertedReverse A
  let e := (coordinateRay' B).η t
  (orderedPrefix A s,orderedPrefix B t,
    middleTurns A ((coordinateRay' A).capTime A s) (sSup (A.times (invert (pt e)))))

/-! ## R6. Pull-back through a covering map -/

/-- Pull-back through a locally injective map, tested on the windows on which it is injective. -/
def CoverPull {U V : Window} (f : ℂ → ℂ) (g : ℂ → ℝ) (h : Fld U) (k : Fld V) : Prop :=
  ∀ W : Window, points W ⊆ points V → InjOn f (points W) → PullAdd f g h (restrictField W k)

def coverPull {U : Window} (V : Window) (f : ℂ → ℂ) (g : ℂ → ℝ) (h : Fld U) : Fld V :=
  Classical.epsilon (CoverPull f g h)

/-- Replaces `ConeProfile.coverField` (`S72Cone.lean:109`). The logarithm of the cone is `coverTurn`;
its imaginary part takes the place of the principal argument inside `signed`. -/
def coverField' (p : ConeProfile) (x : DiskPair) : HField :=
  coverPull hWin (localCoord coneProjection) (fun z =>
    period (dual p.K)/2 - chi (dual p.K)*(π/2-2*z.arg+(coverTurn z).im) -
      p.circular.strength p.K*(coverTurn z).im + p.b*(coverTurn z).re) (-x.2)

/-- A piece of the walk of angle `θ` in the cover, read in a chart of its own. Three changes against
`ConeProfile.bankPassage` (`S72Cone.lean:122`): `coverField'`; the argument `a` extends continuously to
the free real points, where it is used; and EVERY letter of the plan has the angle `θ`. The frozen text
asks only that some letter has it, which a letter that is never reached satisfies. -/
def anglePassage (p : ConeProfile) (x : DiskPair) (θ : ℝ) (A : Curve) :=
  ∃ (U : Region) (f : SphereMap) (a : ℂ → ℝ) (b : Steps) (u : BoundaryPlan),
    ChordChart f U (f (pt 0)) (f pole) ∧ U ⊆ half ∧ A.trace ⊆ closure U ∧
    Lift H (localCoord f) a ∧ (∀ y ∉ b.changes, ContinuousWithinAt a H (y : ℂ)) ∧
    (∀ y ∉ b.changes, ∀ t : ℝ, f (realPt y) = realPt t →
      ¬p.realMark t → b.value y = p.coverHeight t-chi (dual p.K)*a y) ∧
    (∀ y t : ℝ, f (realPt y) = realPt t → p.realMark t → y ∈ b.changes) ∧
    u ≠ [] ∧ (∀ i ∈ u, i.θ = θ) ∧
    A.subarc (((Outward.result (dual p.K) b u
      (coordField hWin (localCoord f) a (chi (dual p.K)) (coverField' p x))).state.past).map f)

/-- Replaces `ConeProfile.bankPassage`. -/
def bankPassage' (p : ConeProfile) (x : DiskPair) (s : Side) (A : Curve) :=
  anglePassage p x (s.select (π/2) (3*π/2)) A

/-- Replaces the chosen curve `ConeProfile.bankGraph` (`S72Cone.lean:150`) by the property used to choose
it. In 72.1 and 72.8 the clause `p.bankGraph x s = p.banks x s` becomes `isBank p x s (p.banks x s)`. -/
def isBank (p : ConeProfile) (x : DiskPair) (s : Side) (B : Curve) :=
  B.start = pt 0 ∧ B.finish = pole ∧ B.Simple ∧
    ∀ a b, a ∈ Ioo (0 : ℝ) 1 → b ∈ Ioo a 1 → bankPassage' p x s (B.part a b)

/-- In 72.7 the clause `(Z s).throughVisit t F ((p.bankGraph x s).map F)` becomes this one. -/
def passageAt (p : ConeProfile) (x : DiskPair) (s : Side) (t : ℝ) :=
  ∃ a ∈ Ioo 0 t, ∃ b ∈ Ioo t 1, bankPassage' p x s ((p.banks x s).part a b)

/-- First half of 72.9. The third ray is a curve from the target all of whose pieces are passages of angle
`-π/2`. The frozen text runs one walk from `0` with boundary heights zero there, while the heights of
the cover field tend to minus and plus infinity at `0`. -/
def n72_9_first : Prop :=
  ∀ᵐ x ∂upperConeExample.law, ∃ A : Curve, A.start = pt 0 ∧ A.Simple ∧
    (∀ a b, a ∈ Ioo (0 : ℝ) 1 → b ∈ Ioo a 1 →
      anglePassage upperConeExample x (-π/2) (A.part a b)) ∧
    ∀ ε > 0, ∃ y ∈ A.trace, 0 < ‖value (coverDisk Complex.I y)‖ ∧
      ‖value (coverDisk Complex.I y)‖ < ε ∧ y ∉ (upperConeExample.banks x).closed

/-- R6, 72.8, second clause. Added: the window `U` lies in the disk. For a window that sticks out,
`restrictField` is one fixed default field (`DefectA06.restrict_junk`). -/
def n72_8_second (p : ConeProfile) : Prop :=
  p.good → p.a₀ ≤ p.r → ∀ (U : Window) (s : Side), U ≤ dWin → let F := coverDisk Complex.I
    Recovers p.law (fun x => restrictField U (p.signed x))
      (fun x => ((p.banks x s).map F).through (onSphere U)ᶜ)

/-! ## R7. Comparison charts of the conical path -/

/-- Replaces `ConeComparison.valid` (`S72Cone.lean:62`). One fixed chart of the disk, from the start `1`
to the old closing. The fields are compared on the part of the window inside the disk, with a
continuous argument in the singular part. The word is the one read from the boundary values of the
field: without this clause a wrong word could be used in 72.11, which speaks about its weights. -/
def comparisonValid {p : ConeProfile} {x : DiskPair} {t : ℝ≥0} (B : ConeComparison p x t) :=
  let A := x.1.arc t
  let W := win (points B.overlap ∩ D)
  let F := localCoord (InverseOn B.chart (closure half))
  IsOpen (points B.overlap) ∧ A.openTrace ⊆ onSphere B.overlap ∧
    ChordChart B.chart disc (pt 1) (cpt p.closing) ∧
    B.chart (realPt 1) = cpt (p.closing/2) ∧
    B.chord.map B.chart = A ∧ B.banks.ordered B.chord ∧ B.word.legal ∧
    (∀ y : ℝ, y ∉ B.word.breaks → ∃ δ > 0,
      boundaryValue B.field (Ioo (y-δ) (y+δ)) (B.word.heights p.K y)) ∧
    B.chord = (graphPath p.K B.word B.field).through {B.chord.finish} ∧
    Lift (points W) F B.θ ∧
    ∃ α : ℂ → ℝ, ContinuousOn α (points W) ∧
      (∀ z ∈ points W, cis (α z) = z/‖z‖) ∧
      coordField W F B.θ (chi p.K) B.field =
        restrictField W x.2 + regular W (fun z =>
          p.circular.strength p.K*α z-p.b*Real.log ‖z‖)

/-- Added to `ConeProfile.sourceGerms` (72.0): the chart is injective on the window, and an initial
piece of both rays lies in the image of the window. -/
def sourceWindow (T : Window) (f : SphereMap) (B : Side → Curve) :=
  InjOn (localCoord f) (points T) ∧
    ∀ s, ∃ t > (0 : ℝ), ((B s).part 0 t).openTrace ⊆ f '' onSphere T

/-! ## R8. The collision cut -/

/-- The universal cover of the current disk, started at the current tip. -/
def restartCover (x : DiskPair) (s : ℝ≥0) : SphereMap := fun q =>
  if q = pt 0 then pt 0 else
    pt (x.1.inv s (cis (x.1.W s)*Complex.exp (coverTurn (value q))))

/-- Replaces `ConeCollision.atCut` (`S72Collision.lean:71`) from 72.4 on: the choice also fixes the
projection, the lap, the remainder and the fill. -/
def atCut' (p : ConeProfile) (x : DiskPair) :=
  Classical.epsilon fun d : ConeCollision => d.atFusion p x ∧ d.atRecords p ∧
    d.projection = restartCover x d.cut ∧ d.oldLap p x ∧ d.glued p x

/-! ## R9. Beads of the quantum wedge -/

/-- Replaces `QuantumBead.resolve` (`S76Quantum.lean:115`). The strip chart is continuous up to its two
shores, on which `y ↦ y` and `y ↦ y + π i` both run in the direction of the curve. The field is
compared on the open strip. -/
def resolve' (B : QuantumBead) (γ : ℝ) (A : Curve) (h : PlaneField) :=
  IsUniformization B.strip (pt '' stripArea) B.openDisk ∧
    ContinuousOn B.strip (pt '' {z : ℂ | z.im ∈ Icc 0 π}) ∧
    (∀ s, B.interval s = univ) ∧ B.upper .left ≠ B.upper .right ∧
    (∀ s, StrictMonoOn (B.bank s) (B.interval s) ∧
      ∀ y ∈ B.interval s, A.run (B.bank s y) =
        B.strip (pt (y+(if B.upper s then π else 0)*Complex.I))) ∧
    restrictField quantumStrip B.field = pullAdd quantumStrip (localCoord B.strip)
      (fun z => quantumQ γ*Real.log ‖deriv (localCoord B.strip) z‖) h ∧
    smoothedMedian (areaLimit γ (restrictField quantumStrip B.field))

/-- Average on the half circle of radius `ε` inside the strip about the shore point `y`, on the
lower or the upper shore. The part closer than the mollifier to the shore is left out. -/
def shoreCircle (h : Fld quantumStrip) (up : Bool) (y ε : ℝ) :=
  limUnder atTop (fun n : ℕ =>
    let η : ℝ := (n+1 : ℝ)⁻¹
    let C := ∫ w : ℂ, radialMollifier w
    let c := fun θ : ℝ => (y : ℂ)+(if up then π else 0)*Complex.I+ε*cis (if up then -θ else θ)
    h (asTest quantumStrip fun w =>
      (∫ θ in {θ | θ ∈ Ioo 0 π ∧ η < ε*Real.sin θ}, radialMollifier ((w-c θ)/η)/(C*η^2))/π))

/-- `m` is the length of the shore `s` of `B` in its own coordinate, for a field known on the open strip. -/
def ShoreLimit (γ : ℝ) (B : QuantumBead) (s : Side) (m : Measure ℝ) :=
  vagueLocal univ (fun ε => weight volume (fun y =>
    ε ^ (γ^2/4)*Real.exp (γ*shoreCircle (restrictField quantumStrip B.field) (B.upper s) y ε/2))) m

/-- Replaces `QuantumBead.length`. -/
def shoreLength (γ : ℝ) (B : QuantumBead) (s : Side) : Measure ℝ :=
  Classical.epsilon (ShoreLimit γ B s)

/-- Replaces `diagonalWeld` (`S76Welding.lean:131`). Both shores of a bead run in the direction of the seam,
each bead has one lower and one upper shore, and the strip chart is continuous up to both. -/
def diagonalWeld' (γ ℓ : ℝ) (D : BeadSequence) (T : ℝ) (A : Curve) :=
  A ∈ properCurves ∧
    ∃ E : ℕ → QuantumBead,
      (∀ n, (D n).1 ∈ Ioo 0 T →
        let B := E n
        B.field = (D n).2.field ∧
        B.openDisk ∈ componentsOf A.traceᶜ ∧
        IsUniformization B.strip (pt '' stripArea) B.openDisk ∧
        ContinuousOn B.strip (pt '' {z : ℂ | z.im ∈ Icc 0 π}) ∧
        B.upper .left ≠ B.upper .right ∧
        ∀ s, B.interval s = univ ∧ B.upper s = (D n).2.upper s ∧
          StrictMonoOn (B.bank s) (B.interval s) ∧
          ∀ y ∈ B.interval s, A.run (B.bank s y) =
            B.strip (pt (y+(if B.upper s then π else 0)*Complex.I))) ∧
      (∀ n k, n ≠ k → (D n).1 ∈ Ioo 0 T → (D k).1 ∈ Ioo 0 T →
        Disjoint (E n).openDisk (E k).openDisk) ∧
      let m := fun s => Measure.sum fun n =>
        if (D n).1 ∈ Ioo 0 T then (shoreLength γ (E n) s).map ((E n).bank s) else 0
      m .left = m .right ∧ m .left univ = ENNReal.ofReal ℓ ∧
      ∃ t ∈ Ioo (0 : ℝ) 1, A.run t = pt 1 ∧ (m .left (Icc 0 t)).toReal = ℓ/2

/-! ## R31. The cylinder chart of the thin cone (76.3, 76.5) -/

/-- Replaces `cylinderChart` (`S76Welding.lean:40`), which is `exp (-conj z)`. -/
def cylinderChart' (z : ℂ) := Complex.exp (-z)

/-- `thinCone` with the new chart. -/
def thinCone' (γ W : ℝ) (P : Measure ((ℝ → ℝ) × PlaneField)) :=
  let m := W/(2*γ)
  ∃ (B X : Measure (ℝ≥0 → ℝ)) (G : Measure (Fld cylinderWindow)),
    IsBrownianReal (fun t a => a t) B ∧ PositiveDrift 1 m X ∧
    LateralLaw cylinderWindow fullTurn true G ∧
    P.map Prod.fst = (B.prod X).map (fun b x => coneAxis b.1 b.2 m x) ∧
    Coupling (P.map fun a =>
      (a.1,pullAdd cylinderWindow cylinderChart'
        (fun z => -quantumQ γ*z.re-a.1 z.re) a.2))
      (P.map Prod.fst) G ∧
    IndepFun (fun a => a.1) (fun a =>
      pullAdd cylinderWindow cylinderChart'
        (fun z => -quantumQ γ*z.re-a.1 z.re) a.2) P

/-! ## R10. Ribbons -/

/-- Replaces `Ribbon.valid` (`S77Support.lean:21`); `R` is the union of the retained pieces of paths. The
inner part is open and contains a full neighborhood of the two tips off `R`, and outside the inner part
the ribbon meets only the retained flanks. -/
def ribbonValid (B : Ribbon) (R : Region) :=
  B.valid ∧ IsOpen B.inner ∧ B.endFlanks ⊆ R ∧ ∃ ε > 0, ∀ v ∈ ({B.entry,B.exit} : Set Sph),
    (sBall v ε \ R) ∩ half ⊆ B.inner

/-- The same for ribbons in the sphere (77.4). -/
def ribbonValidPlane (B : Ribbon) (R : Region) :=
  B.valid ∧ IsOpen B.inner ∧ B.endFlanks ⊆ R ∧ ∃ ε > 0, ∀ v ∈ ({B.entry,B.exit} : Set Sph),
    sBall v ε \ R ⊆ B.inner

/-- The landing set is relatively open in the boundary of the ribbon. -/
def landingSet (B : Ribbon) (I : Region) :=
  ∃ O : Region, IsOpen O ∧ I = O ∩ frontier B.outer

/-- Second clause of 77.3 with `ribbonValid`. -/
def n77_3_second : Prop := ∀ (q l r : ℝ), q ∈ Ioo 0 4 → -2 < l → -2 < r →
    let P := chordal q (.adjacent l r)
    ∀ S T : PrefixStop, S.Valid → T.Valid →
      let R := P.restrict {A | A ∈ S.hits ∧ (A.after (S.cut A)).rev ∈ T.hits ∧
        (twoStopped A S T).1.finish ∈ half ∧ (twoStopped A S T).2.finish ∈ half}
      Conditional R (fun A => twoStopped A S T) (fun A => middleChord A S T) fun z M =>
        ∀ B : Ribbon, ribbonValid B (z.1.trace ∪ z.2.trace) → B.entry = z.1.finish →
          B.exit = z.2.finish → B.outer ⊆ half \ (z.1.trace ∪ z.2.trace) →
          supportAt M B.model ∧
            Equivalent (M.restrict {A | B.confined A}) (B.reference q .bare)

/-- Third clause of 77.3 as the text means it: two chords in two domains `f`, `g` with the same opening and
the same real data along the ribbon, each stopped at its first visit to `I`. The readings on `I` allow a
visit. (The frozen clause lets both chords end at the fixed point `B.exit`.) -/
def n77_3_third : Prop := ∀ (q : ℝ), q ∈ Ioo 0 4 →
    ∀ (B : Ribbon) (I : Region) (f g : SphereMap) (U V : Region) (x y : Sph) (w v : Word),
      B.valid → IsOpen B.inner → landingSet B I → trueLanding I I B.model →
      ChordChart f U B.entry x → ChordChart g V B.entry y →
      B.outer ⊆ U ∩ V → I ⊆ frontier U ∩ frontier V → w.legal → v.legal →
      (∃ ε > 0, sBall B.entry ε ∩ U ⊆ B.inner ∧ sBall B.entry ε ∩ V ⊆ B.inner) →
      (∃ s : Side, ∀ z ∈ I, (∃ a ∈ s.ray, f (realPt a) = z ∧ w.cum s |a| < avoid q) ∧
        ∃ a ∈ s.ray, g (realPt a) = z) →
      (∀ s : Side, ∀ a ∈ s.ray, ∀ b ∈ s.ray, f (realPt a) = g (realPt b) →
        f (realPt a) ∈ frontier B.outer → a ∉ w.breaks → b ∉ v.breaks →
        w.cum s |a| = v.cum s |b|) →
      let E := {A : Curve | A.start = B.entry ∧ A.finish ∈ I ∧ A.firstTime I = 1 ∧
        A.openTrace ⊆ B.inner ∪ B.endFlanks}
      let J := fun (h : SphereMap) z =>
        ((inChart h (chordal q z)).map fun A => A.through I).restrict E
      supportAt (J f w) B.model ∧ Equivalent (J f w) (J g v)

/-- `x` with its piece between the times `s` and `t` replaced by `m`. -/
def replacePiece (x : Curve) (s t : ℝ) (m : Curve) := ((x.part 0 s).join m).join (x.part t 1)

/-- Item 1 of the support hypothesis (IG.tex 34107-34125), for the law `M` of one path given the other path
`Q`: a piece with free ends, inside one component off `Q` and the rest of the path, may be replaced by any
simple arc in that component. -/
def mayMove (Q : Region) (M : Measure Curve) :=
  ∀ᵐ a ∂M, ∀ s t : ℝ, 0 < s → s < t → t < 1 → a.run s ∉ Q → a.run t ∉ Q →
    a.times (a.run s) = {s} → a.times (a.run t) = {t} →
    let R := Q ∪ (a.part 0 s).trace ∪ (a.part t 1).trace
    ∀ W, IsComp Rᶜ W → (a.part s t).openTrace ⊆ closure W →
      ∀ m : Curve, m.Simple → m.start = a.run s → m.finish = a.run t → m.openTrace ⊆ W →
        supportAt M (replacePiece a s t m)

/-- Replaces `ribbonsCompatible`: the ribbon of the second path joins the two points at which that path
leaves the regions enclosed by the two stubs. -/
def ribbonsCompatible' (B C : Ribbon) (A D : Curve) (j : ℤ) :=
  ribbonsCompatible B C A D j ∧ ribbonValidPlane B (A.trace ∪ D.trace) ∧
    IsOpen C.inner ∧ C.endFlanks ⊆ A.trace ∪ D.trace ∧
    (∃ (e : PlaneRay) (s : ℝ), e.generated ∧ e.prefixTo s = A ∧
      C.entry = (e.outerArc s .left).start) ∧
    ∃ (e : PlaneRay) (s : ℝ), e.generated ∧ e.prefixTo s = invertedReverse D ∧
      C.exit = invert (e.outerArc s .left).start

/-- Replaces `twoRibbonSupport`, the hypothesis of 77.4: support of each path given the other one, and the
equivalence in ribbons. -/
def twoRibbonSupport' (P : Measure DirectedPair) (A D : Curve) (j : ℤ) (q : ℝ) :=
  Conditional P Prod.snd Prod.fst (fun b M => mayMove (A.trace ∪ D.trace ∪ b.trace) M) ∧
  Conditional P Prod.fst Prod.snd (fun a M => mayMove a.trace M) ∧
  ∀ B C, ribbonsCompatible' B C A D j → Positive P {x | inRibbons B C x} →
    Equivalent ((P.restrict {x | inRibbons B C x}).map
      (fun x => (x.1.between B.entry B.exit,x.2.between C.entry C.exit)))
      ((B.reference q .bare).prod (C.reference q .bare))

/-! ## R11. The last word in the annulus -/

/-- Replaces `AnnularCut.terminalWord` (`S78Annulus.lean:142`). Legality is asked before the receiving
interval only (the weight is `-2` on it), the argument at the receiving edge is `π/2`, and the constant is
that of the path. -/
def terminalWord' (p : PairParameters) (second : Bool) (I : AnnularCut) (A : Curve)
    (D : Chamber) (w : Word) :=
  let v := AnnularCut.word p second I A D
  w.ordered ∧
    (∀ s r, 0 ≤ r → (∀ u ∈ Icc 0 r, D.chart (realPt (s.sign*u)) ∉ I.receive second) →
      -2 < w.cum s r) ∧
    (∀ s r, 0 ≤ r → D.chart (realPt (s.sign*r)) ∉ I.oneEdge → w.cum s r = v.cum s r) ∧
    ∀ x ∉ w.breaks, ∀ y : ℝ, D.chart (realPt x) = pt ((I.modulus : ℂ)+y*Complex.I) →
      let j : ℤ := ⌊y/fullTurn⌋
      let t := y-fullTurn*j
      t ∉ I.rightBank.changes →
        w.heights p.q x = I.rightBank.value t-j*p.r-chi p.q*(π/2)+(if second then p.d else 0)

/-! ## R12. The data of the annulus -/

/-- The disk data on the whole angular line. -/
def boundaryHeight (p : PairParameters) (M : OuterObservation) (a : ℝ) :=
  let j : ℤ := ⌊a/fullTurn⌋
  M.boundary.value (a-fullTurn*j)-j*p.r

/-- `e` is the continuous angle from the annular coordinate to the disk coordinate, and `rightBank` is
`boundary` read in the annular coordinate. -/
def turns (p : PairParameters) (I : AnnularCut) (e : ℂ → ℝ) :=
  ContinuousOn e {w : ℂ | w.re ∈ Ioc 0 I.modulus} ∧ (∀ w, e (deck 1 w) = e w) ∧
    (∀ w : ℂ, w.re ∈ Ioc 0 I.modulus → cis (w.im+e w) = I.diskLog w/‖I.diskLog w‖) ∧
    ∀ y ∈ Ico 0 fullTurn, y ∉ I.rightBank.changes →
      I.rightHeight p y = boundaryHeight p I.outer (y+e ((I.modulus : ℂ)+y*Complex.I))

/-- Replaces `AnnularCut.marked` (`S78Annulus.lean:69`): `rightBank` is the disk data, and the receivers lie
on one ordered sheet. -/
def marked' (p : PairParameters) (I : AnnularCut) :=
  I.marked ∧ (∃ e, turns p I e) ∧
    ∀ a ∈ I.outer.receivers false, ∀ b ∈ I.outer.receivers true,
      let y := a+fullTurn*I.outer.offsets false
      let z := b+fullTurn*I.outer.offsets true
      y < z ∧ z < y+fullTurn

/-- Replaces `OuterObservation.diskMean` (`S80Clock.lean:57`): limits are asked on one turn, which is what
the periodicity allows. -/
def diskMean' (p : PairParameters) (M : OuterObservation) :=
  Classical.epsilon fun h : ℂ → ℝ =>
    Harmonic D h ∧ (∃ L, ∀ z ∈ D, |h z| ≤ L) ∧
      ∀ y ∈ Ioo 0 fullTurn, y ∉ M.boundary.changes → Tendsto h (𝓝[D] (cis y))
        (𝓝 (M.boundary.value y+AnnularCut.γ p*y))

/-- Replaces `AnnularCut.diskField` (`S80Clock.lean:63`). No principal arguments: the physical mean is
replaced by its harmonic single-valued form. -/
def diskField' (p : PairParameters) (I : AnnularCut) (h : Fld I.window) :=
  let F := localCoord I.outer.diskChart
  let V := win (D ∩ (pt ∘ F) ⁻¹' I.region)
  let e := Classical.epsilon (turns p I)
  pullAdd V F (fun u =>
    let w := Classical.epsilon fun w : ℂ =>
      w.re ∈ Ioo 0 I.modulus ∧ w.im ∈ Ico 0 fullTurn ∧ I.logPoint w = pt (F u)
    I.regularMean p w+AnnularCut.γ p*e w-I.physicalMean p (F u)) h

/-! ## R13. The two field lines in the annulus -/

/-- Replaces `AnnularCut.graphAt` (`S79Gaussian.lean:61`). The law in a window is the one with the harmonic
part of the field given, and the path avoids infinity. -/
def graphAt' (p : PairParameters) (I : AnnularCut) (h : Fld I.window) (s : Bool) (A : Curve) :=
  let θ := if s then p.d/(chi p.q) else 0
  A.Simple ∧ A.start = I.start s ∧ A.finish ∈ I.oneEdge ∧ pole ∉ A.trace ∧
    A.firstTime I.oneEdge = 1 ∧ A.trace ⊆ closure I.strip ∧
    ∀ t ∈ Ioo (0 : ℝ) 1, A.run t ∈ I.strip →
      ∃ (U : Window) (z : ℂ) (a b : ℝ) (n : ℕ)
        (F : Fld I.window → Ray) (m : Fld I.window → ℂ → ℝ),
        z ∈ points U ∧ onSphere U ⊆ I.strip ∧
        0 ≤ a ∧ a < t ∧ t < b ∧ b ≤ 1 ∧
        Conditional (I.gaussian p) m
          (fun g => (F g,moveField (around U z) z (θ*chi p.q) (I.angularField p g U)))
          (fun c J => J = maximal (p.seed 0) (around U z) c) ∧
        (A.part a b).subarc (Ray.geometry U z (F h) n)

/-! ## R14. Samplers above four -/

/-- One choice of a measurable stage for each counterflow parameter and word. -/
def counterStage (K : ℝ) (w : Word) : HField → Stage :=
  Classical.epsilon fun S => Measurable S ∧ ∀ᵐ p ∂coupled K w, S p.2 = p.1

/-- Replaces `ThinCut.driver` (`OuterArcs.lean:15`). -/
def thinDriver (c : ThinCut) :=
  (counterStage c.K (criticalPair c.K) (c.l.signedGap c.p c.h)).W (c.cut.halfCut.cap 1)

/-- Replaces `Host.stage` (`Exceptional.lean:79`); `Host.driver` keeps its text. -/
def hostStage (d : Host) := counterStage d.K (criticalPair d.K) d.v

/-! ## R15-R17. Lifts, limits and slit copies below eight -/

/-- Replaces `programLift` (`S69Copies.lean:10`): the lift ends at the root of the cover. `strictLift` keeps
its text. -/
def programLift' (u : ℂ) (A X : Curve) :=
  X.start = pt 0 ∧ X.finish = pole ∧ X.trace ⊆ closure half ∧
  ContinuousOn (coverDisk u) X.trace ∧ X.map (coverDisk u) = A

/-- Replaces `HitProgram.limitAlong` (`S47Tips.lean:25`): the lift is simple. The curve itself is asked to be
simple from eight on only, where 47.3 and 47.4 assert it. -/
def limitAlong' (p : HitProgram) (D : HitBook) (K : ℝ) (w : Word) (u : ℂ)
    (g : HField) (B : Set Candidate) (X : Curve) :=
  X.start = pt 0 ∧ (8 ≤ K → X.Simple) ∧ (∃ Y, programLift u X Y ∧ Y.Simple) ∧
    X.trace ⊆ closure disc ∧ (p.last.isSome → X.finish = cpt (2*u.arg)) ∧
    X.initialAgreement (p.origin K w u g) ∧
    ∀ V ∈ 𝓝 (pt 0), ∃ N ∈ 𝓝 (pt 0),
      ∀ d ∈ B, d.available K w g → d.tip K w u g ∈ N →
        p.agrees D V X (p.path D K w u g d)

/-- Replaces `SlitCopy.marked` (`S69Copies.lean:70`): the recorded word gives the boundary values of the
transported field. This fixes the word off its marks and also the `2π` branch of `C.arg`. -/
def slitMarked' (C : SlitCopy) (K : ℝ) (u : ℂ) (g : HField) (l : ℝ) :=
  C.marked K u g l ∧ ∀ x : ℝ, x ∉ C.word.breaks → ∃ δ > 0,
    boundaryValue (C.field K u g) (Ioo (x-δ) (x+δ)) (C.word.heights K x)

/-! ## R18. Charts chosen after sampling -/

/-- 62.4 with the two charts and the radius known from the initial data of the two stages. -/
def n62_4' : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (k : ℝ) (A B : Ω → HeldStage),
    flowing k → IsProbabilityMeasure P → heldLaw k P A → heldLaw k P B →
    ∀ (r : (Word × (ℕ → ℝ)) × (Word × (ℕ → ℝ)) → ℝ)
      (F G : (Word × (ℕ → ℝ)) × (Word × (ℕ → ℝ)) → EndChart),
    ∀ᵐ x ∂P, let d := (((A x).w,(A x).probes),((B x).w,(B x).probes))
      ∀ s g m, g ∈ Ioo (-2) (avoid k) → -2 < m →
      terminalWeights (A x) s g m → terminalWeights (B x) s g m →
      (A x).X.life = ⊤ → (B x).X.life = ⊤ →
      sharedSector k (r d) s (A x) (B x) (F d) (G d) →
        commonTerminal (r d) (A x) (B x) (F d) (G d)

/-- 62.8 with the receiver known from the initial data of the stage. -/
def n62_8' : Prop :=
  ∀ {Ω ι : Type} [MeasurableSpace Ω] [Countable ι]
    (B : Background) (k : ℝ) (P : Measure Ω) (z : ι → ℂ) (θ : ι → ℝ)
    (h : Ω → Fld B.U) (γ : Ω → ι → Ray) (Y : Ω → HeldStage),
    SameField B k P z θ h γ → heldLaw k P Y →
    ∀ R : Word × (ℕ → ℝ) → Receiver,
    ∀ᵐ x ∂P, ∀ i j,
      let a := Passage.ray B.U (z i) (γ x i) k (θ i)
      let b := Passage.ray B.U (z j) (γ x j) k (θ j)
      let X := (Y x).X.path
      let d := R ((Y x).w,(Y x).probes)
      ∀ q, -2 < q → d.meets a (Y x).w q →
        d.transports k (θ j) (h x) (Y x) →
        ∀ t ∈ Ioo (0 : ℝ) 1, X.run t ∈ realPt '' d.base →
          q < avoid k ∧ ∀ u ∈ b.I, b.localArc u →
            d.F (X.run t) = pt (b.pos u) → d.continues X b t u

/-! ## R19-R29. Faults of one statement -/

/-- R19, 19.1. Replaces `Chamber.inherits` (`S19.lean:27`): old readings are kept on the OPEN genuine
connectors, every other point of the chart is on the new bank. -/
def inherits' (C : Chamber) (K : ℝ) (w v : Word) (past : Bool) :=
  v.filling K ∧
  ∀ s, ∀ x ∈ s.ray, x ∉ v.marks →
    let j := interior {r : ℝ | C.chart (realPt r) ∈ frontier half}
    (x ∉ j → v.cum s |x| = if past then crit K else 0) ∧
    (x ∈ j → ∀ t : Side, ∀ y ∈ t.ray, C.chart (realPt x) = realPt y → y ∉ w.marks →
      v.cum s |x| = w.cum t |y|)

/-- R20, 33.2. The mean is added to the conditioning of the last clause. -/
def n33_2' : Prop :=
  ∀ {Ω Y : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace Y] (U : Window) (m : ℂ → ℝ)
    (_ : scDomain U) (_ : Harmonic (points U) m) (P : Measure Ω) (h : Ω → Fld U) (_ : GFF P h m)
    (e : Visits Ω Y) (_ : e.valid U P) (_ : e.tested P h m) (F : Filtration ℝ≥0 mΩ)
    (_ : e.usual P F) (S : Ω → ℝ≥0∞) (hs : IsStoppingTime F S) (_ : ∀ᵐ x ∂P, S x < e.T x),
    ProjectionTest P hs.measurableSpace h m (points ∘ e.atTime S) ∧
      ∃ M, SplitMean (.proper U m) P (hs.measurableSpace ⊔ readSigma P M) h (e.atTime S) M

/-- R21, 46.2 (and 53.1). A second test, to be used in `ConeVisits.freshDomain` (`S46Visits.lean:40`) only:
the remainder is read up to null sets. -/
def ProjectionTest' {Ω : Type} (G : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    {U : Window} (P : Measure Ω) (h : Ω → Fld U) (m : ℂ → ℝ) (A : Ω → Set ℂ) : Prop :=
  ∀ (n : ℕ) (v : Fin n → Test U), OrthonormalTests v → ∀ u : Fin n → ℝ,
    let J := G ⊔ readSigma P (remainder v m ∘ h)
    let Y := fun ω => cis (∑ i, u i * coefficients v m (h ω) i)
    ∀ᵐ ω ∂P, (∀ i, tsupport (v i) ⊆ A ω) →
      condExp J P Y ω = charGaussian 0 (∑ i, (u i)^2)

/-- R22, 47.2. Replaces `exposedArc` (`S47Radial.lean:13`). `G` is the exterior chart from the tip to the
opening. The bank of colour `s` has the exterior on its `s`-opposite side, so it is read on `s.opp.ray`,
away from zero. -/
def exposedArc' (X : Curve) (s : Side) (a : Curve) :=
  exposedArc X s a ∧ ∃ G, ChordChart G (planarFill X.trace)ᶜ X.finish X.start ∧
    ∃ x ∈ s.opp.ray, ∃ y ∈ s.opp.ray, |x| < |y| ∧ a = (linePiece x y).map G

/-- R23, 47.3. Replaces `HitProgram.retains` (`S47Tips.lean:37`): the continuation is simple unless it is a
single point. -/
def retains' (p : HitProgram) (D : HitBook) (K : ℝ) (w : Word) (u : ℂ)
    (g : HField) (d : Candidate) :=
  let k := dual K
  let F := d.chart K w u g
  let c := d.slit K w g
  let Z := p.path D K w u g d
  let e := p.result D F k c
  p.ended e ∧ (Z.Nontrivial → Z.Simple) ∧ pt 0 ∉ Z.trace ∧
    ((c.state.past.map (d.place u)).join Z).Simple ∧
    (∀ s, p = .extreme s → Z = d.banks K w u g s) ∧
    (p.last.isSome → Z.finish = cpt (2*u.arg)) ∧
    ∀ n, let a := p.atStep D F k c n
         let b := w.outerSteps K
         let G := F ∘ a.state.chart
         a.state.done = false →
           ∀ x ∉ (a.stepMean k).changes, ∀ y ∉ b.changes,
             toOut u (G (realPt x)) = realPt y →
             G (realPt x) ∉ (a.state.past.map F).trace ∪ (c.state.past.map (d.place u)).trace →
               (a.stepMean k).value x = b.value y

/-- R24, 51.4. Replaces `Fusion.targetGerm` (`S57Rooted.lean:40`): both sides are cut at the first exit from
the same physical ball about the target. -/
def targetGerm' (d : Fusion) (C : OneCut) :=
  let X := d.r.path.map (diskToHalf d.u)
  let Y := fullLift d.K .bare C.v (C.field d.K d.g)
  let Z := geometricBanks d.K .bare C.v (C.field d.K d.g)
  let F := C.f ∘ coverIn C.v
  d.time < C.t ∧ C.gap = π ∧ C.f (pt C.v) = pt d.u ∧
    X.after ((d.r.arc C.t).map (diskToHalf d.u)) = Y.map F ∧
    ∃ r > 0, ∃ j : ℤ,
      ∀ s, let B := (d.joined s).map (coverShift j)
           let N := half \ pt '' Metric.ball d.u r
           (B.through (coverIn d.u ⁻¹' N)).map (coverIn d.u) = ((Z s).map F).through N

/-- R25, 65.4. Replaces `Fusion.actualParentBanks` (`S65Original.lean:73`). Closed pieces away from the
target are compared, and the last clause is asked at interior points of the window. -/
def actualParentBanks' (d : Fusion) :=
  (∀ s, ∀ t ∈ Ioo (0 : ℝ) 1, ∃ c ∈ radialComparisons d.K d.w d.u, c.available d.K d.w d.g ∧
    (((d.joined s).part t 1).map (coverIn d.u)).suffixOf (c.originalArm d.K d.w d.g s)) ∧
  d.genuineSheets ∧ d.originalPassages ∧
  ∀ e : Side, ∀ t ∈ Ioo (0 : ℝ) 1,
    let X := d.parentArm e
    let k := dual d.K
    ∀ U : Window, X.run t ∈ onSphere U →
      ∃ (p : BoundaryPlan) (n : ℕ), ∃ r ∈ Ico 0 t, ∃ v ∈ Ioc t 1,
        let A := X.part r v
        let S := Outward.atStage k d.originalSteps p d.originalField n
        let Y := (Outward.result k d.originalSteps p d.originalField).state.past
        A.trace ⊆ onSphere U ∧ A.subarc Y ∧ S.state.past.Prefix (Y.through {A.start})

/-- R25, 65.4, second clause. Added: the window lies in the half-plane (compare `n72_8_second`). -/
def n65_4_second (K : ℝ) (w : Word) (u : ℂ) : Prop :=
  narrow K → w.branching K → u ∈ H → ∀ (U : Window) (s : Side), U ≤ hWin → pt (-u⁻¹) ∈ onSphere U →
    Recovers (w.field K) (fun g => restrictField U (centeredOut (dual K) g))
      (parentExitCode K w u s U)

/-- R26, 71.3. Replaces `oppositeBank` (`S71Summary.lean:73`): the band between `R` and `L + 2π`. -/
def oppositeBank' (Z : BankPair) : BankPair :=
  fun s => if s = .left then (Z .right).map (coverShift 1) else Z .left

/-- R27, 76.1, second half. Lengths for a field on any window. -/
def localLength' {U : Window} (γ : ℝ) (I : Set ℝ) (g : Fld U) (ε : ℝ) :=
  weight (volume.restrict I)
    (fun x => ε ^ (γ^2/4)*Real.exp (γ*fieldCircle g (x : ℂ) ε/2))

def LengthLimit' {U : Window} (γ : ℝ) (I : Set ℝ) (g : Fld U) := vagueLocal I (localLength' γ I g)

def lengthLimit' {U : Window} (γ : ℝ) (I : Set ℝ) (g : Fld U) :=
  Classical.epsilon (LengthLimit' γ I g)

/-- The field reflected in the real line. -/
def mirrorField (h : Fld dWin) : Fld dWin :=
  Classical.epsilon fun k => ∀ φ : Test dWin, k φ = h (asTest dWin fun z => φ (star z))

def n76_1_boundary : Prop := ∀ γ : ℝ, γ ∈ Ioo 0 2 →
  ∀ᵐ h ∂gffLaw dWin 0,
    let G := (Real.sqrt 2)⁻¹ • (h + mirrorField h)
    let I := Ioo (-1 : ℝ) 1
    let ν := lengthLimit' γ I G
    LengthLimit' γ I G ν ∧ diffuseSupport I ν ∧
      ∀ (J : Set ℝ) (f : ℝ → ℝ) (F : ℂ → ℂ) (W : Window),
        IsOpen J → (∀ t ∈ J, (t : ℂ) ∈ points W ∧ F (t : ℂ) = (f t : ℂ)) →
        DifferentiableOn ℂ F (points W) → InjOn F (points W) → F '' points W ⊆ points dWin →
        let h' := pullAdd W F (fun z => quantumQ γ*Real.log ‖deriv F z‖) G
        let ν' := lengthLimit' γ J h'
        LengthLimit' γ J h' ν' ∧ ν'.map f = ν.restrict (f '' J)

/-- R28, 76.8, third clause: the two walls are compared after projection to the plane. -/
def n76_8_walls (K ρ μ : ℝ) : Prop :=
    let p : Seed := ⟨dual K,(ρ+2)*lam K/lam (dual K)-2,-Real.sqrt K*μ⟩
    let P := wpField p.r
    let Z := fun x : WPField p.r => wallLines p (sectorWalls p x.rep)
    let B := fun x => ((Z x).1.packedLine,(Z x).2.packedLine)
    let T := fun x => (logReverse (B x).2,logReverse (B x).1)
    let π₂ := fun c : Curve × Curve => (c.1.map expPacked,c.2.map expPacked)
    P.map (π₂ ∘ T) = P.map (π₂ ∘ B)

/-- R29, 76.9, third clause: one mark with the whole weight `2 - q`. -/
def n76_9_tilt (p : Seed) : Prop :=
    ∀ (u v : ℝ) (z : ℝ≥0), v-u ∈ Icc 0 fullTurn → 0 < z →
      let a := CircleWord.one u v (2-p.q)
      let R := radial p.q 0 a
      let m := fun (X : Radial) (t : ℝ≥0) =>
        -(X.W t-X.V 0 t)/Real.sqrt p.q - chi p.q*X.V 0 t
      let f := fun X => Real.exp (-p.b*(m X z-m X 0)-p.b^2*z/2)
      HasLawOn (weight R f) (fun X => X.past z)
        ((radial p.q (p.b/Real.sqrt p.q) a).map (fun X => X.past z))

/-! ## R30. Companion theorems (no frozen text changes) -/

/-- Next to 22.1. -/
def exitTilt : Prop :=
  ∀ (p : Seed) (U V : Window) (m : ℂ → ℝ), p.good → p.q < 4 → properData U m → exitWindow V U →
    (exitJoint p m V U).map (fun x => x.1.η) ≪ p.rayLaw.map fun e => (e.exitRay V).η

def exitTransfer : Prop :=
  ∀ (p : Seed) (U : Window) (m : ℂ → ℝ), p.good → p.q < 4 → properData U m →
    ∀ V O, exitWindow V U → exitWindow O U → insideCompactly V O →
      (exitJoint p m V U).map (fun x : ExitPair U =>
          (reduceField p.r (restrictField O x.2), x.1.exitPath V)) ≪
        (entrance p).map (fun x : PlanePair p => (x.2.part O, x.1.exitPath V))

/-- Next to 23.1. Proved: `Lib/N23_1SimpleLift.ae_simple_lift_of_avoid`. -/
def simpleAbove : Prop :=
  ∀ p : Seed, p.good → p.q < 4 → avoid p.q ≤ p.ρ → ∀ᵐ e ∂p.rayLaw, Function.Injective e.η

/-- Next to 25.1, for every good seed. It implies the frozen 25.1
(`DefectA02.germStatement_of_general`). -/
def germGeneral : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (b : Background) (p : Seed) (_ : p.good) (_ : p.q < 4)
    (P : Measure Ω) (n l : ℕ) (z : Fin n → ℂ) (θ : Fin n → ℝ) (h : Ω → Fld b.U)
    (γ : Ω → Fin n → Ray) (s : Ω → Schedule n l) (_ : RayFamily b p P z θ h γ)
    (_ : Schedule.adapted b.U z P γ s .all), ∀ d : Disclosure, SurveyKernel b P h z γ s d

/-- Next to 28.4: dimension of the traces, and polarity of fixed points. -/
def traceDimension : Prop :=
  ∀ {Ω ι : Type} [MeasurableSpace Ω] [Countable ι] (b : Background) (p : Seed) (_ : p.good)
    (_ : p.q < 4) (P : Measure Ω) (z : ι → ℂ) (θ : ι → ℝ) (h : Ω → Fld b.U)
    (γ : Ω → ι → Ray) (_ : RayFamily b p P z θ h γ),
    (∀ᵐ x ∂P, ∀ i, dimH (Ray.rangeAt b.U (z i) (γ x i)) ≤ ENNReal.ofReal (1+p.q/8)) ∧
      ∀ i, ∀ v ∈ points b.U, v ≠ z i → ∀ᵐ x ∂P, v ∉ Ray.rangeAt b.U (z i) (γ x i)

/-! ## R32. The terminal test of a landing ray (25.6) -/

/-- Replaces `Aimed` (`S25Interior.lean:25`). The chart goes to a simply connected part of the
complement of the prefix that contains a half-ball at the landing point, and not to the whole
component, which is a ring. Same text as `N25_6Fin.AimedIn`. -/
def Aimed' (k : ℝ) (z : ℂ) (γ : Ray) (x s : ℝ) (F : SphereMap) (α : ℂ → ℝ) :=
  let V := around hWin z
  let a := Ray.atClock V γ s
  let c := Ray.front hWin z γ s
  let p := Seed.flow k 0 0
  let A := F '' half
  Ray.fresh hWin z γ s ∧ A ⊆ half \ c.trace ∧
  (∃ r : ℝ, 0 < r ∧ pt '' (Metric.ball (x : ℂ) r ∩ H) ⊆ A) ∧
  ChordChart F A c.finish (realPt x) ∧ Lift H (localCoord F) α ∧
  (∀ t, s < t → Ray.live V γ t → pt (Ray.atPoint hWin z γ t) ∈ A) ∧
  Tendsto (fun u => InverseOn F half (pt (Ray.atPoint hWin z γ u)))
    (𝓝[>] s) (𝓝 (pt 0)) ∧
  ∃ δ : ℝ, 0 < δ ∧ ∀ side : Side, ∀ u ∈ side.ray, |u| < δ →
    Tendsto (fun w => a.mean p s (localCoord F w - z) - chi k * α w)
      (𝓝[H] (u : ℂ)) (𝓝 (side.sign * lam k))

/-- R32, 25.6, third clause. The first two clauses do not change. -/
def n25_6_third (k : ℝ) : Prop :=
  flowing k → ∀ d : Steps, d.valid → ∀ z ∈ H, ∀ x : ℝ,
    let J := maximal (.flow k 0 0) (around hWin z) (fun u => d.mean (u+z))
    ∀ᵐ y ∂J, Ray.lands hWin z y.1 (realPt x) →
      (limUnder (𝓝[>] x) d.value - limUnder (𝓝[<] x) d.value)/lam k ≤ -2 ∧
      (∃ s F α, Aimed' k z y.1 x s F α) ∧
      ∀ s F α, Aimed' k z y.1 x s F α → terminalTest k d x α

end IGBlueprint.Lib.Repairs
