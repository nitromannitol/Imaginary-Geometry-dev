import IGBlueprint.S72ConeData
import IGBlueprint.S52DimensionData
import IGBlueprint.S62JumpsData

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- Coordinates at the first increasing collision. The old and
new charts are compared via the marked projection, including at
the two distinct copies of the swallowed closing. -/
structure ConeCollision where
  cut : ℝ≥0
  disk : Chamber
  lastDisk : Chamber
  before : Set Chamber
  foot : ℝ
  chart : SphereMap
  projection : SphereMap
  embed : SphereMap
  walls : BankPair
  old : BankPair
  lap : Curve
  remainder : Curve
  future : Curve
  fill : Region
  restart : Radial
  field : DiskField
  deriving Nonempty

namespace ConeCollision

/-- Coordinates on the collision cover are turns, with seed at
infinity. The chart is on the disk and takes 1 to the tip. -/
def raw (z : Sph) : Sph :=
  if z = pole then pt 0 else pt (Complex.exp (fullTurn * Complex.I * value z))

def filledWalls (d : ConeCollision) : BankPair :=
  fun s => s.select (d.walls .left) ((d.walls .right).join (linePiece d.foot 0))

def atFusion (d : ConeCollision) (p : ConeProfile) (x : DiskPair) :=
  let A := p.lift x
  let X := A.through {d.lap.start}
  let w := x.1.W d.cut
  (d.cut : ℝ≥0∞) = p.fusionTime x.1 ∧
    d.disk ∈ (p.banks x).disks ∧
    (∃ t ∈ d.disk.inside A, A.run t = d.lap.start ∧ A.part 0 t = X ∧
      (A.part t 1) = d.future.map d.embed) ∧
    X.map coneProjection = x.1.arc d.cut ∧
    d.chart = (fun z => pt (x.1.inv d.cut (cis w * value z))) ∧
    Extended d.chart disc (pt '' x.1.dom d.cut) ∧
    p.a₀ ≤ p.r ∧ p.c < avoid p.K ∧
    d.chart (pt 1) = pt (x.1.tip d.cut) ∧ d.chart (pt 0) = pt 0 ∧
    d.projection = d.chart ∘ raw ∧
    Extended d.embed half (d.embed '' half) ∧ d.embed pole = pt 0 ∧
    d.embed '' half ⊆ half ∧ EqOn (coneProjection ∘ d.embed) d.projection (closure half) ∧
    d.future.start = realPt 0 ∧ d.future.finish = pole ∧ d.future.trace ⊆ closure half ∧
    d.lap = (linePiece 0 (-1)).map d.embed ∧ d.lap.start ≠ d.lap.finish ∧
    d.old .right = d.lap.join d.remainder ∧ d.remainder.start = d.lap.finish ∧
    d.old.encloses X ∧ d.fill = coverFill X.trace ∧
    d.restart = x.1.rest d.cut ∧
    d.field = x.1.rechart (p.circular.strength p.K) (chi p.K) (-p.b) d.cut x.2 ∧
    d.future.map (fun z => pt (cis w * value (raw z))) = d.restart.path

def trueVisits (d : ConeCollision) (s : Side) (j : ℕ) :=
  {t ∈ Ioo (0 : ℝ) 1 | (d.walls s).run t ∈
    realPt '' Ioo ((j : ℝ)-1) ((j : ℝ)+d.foot)}

def reading (d : ConeCollision) (s : Side) (t : ℝ) :=
  (value ((d.walls s).run t)).re

def atRecords (d : ConeCollision) (p : ConeProfile) :=
  d.foot ∈ Ioo (-1) 0 ∧
  (d.walls .right).finish = realPt d.foot ∧ (d.walls .left).finish = realPt 0 ∧
  (∀ s, (d.walls s).start = pole ∧ (d.walls s).Simple ∧ BackwardsOn d.future (d.walls s)) ∧
  d.lastDisk ∈ d.filledWalls.disks ∧ d.lastDisk.marked ∧ d.lastDisk.enter = realPt 0 ∧
  realPt '' Icc d.foot 0 ⊆ frontier d.lastDisk.U ∧
  d.embed (realPt d.foot) ∈ d.lap.trace ∧
  (linePiece (-1) d.foot).map d.embed = (d.lap.between (d.embed (realPt d.foot)) d.lap.finish).rev ∧
  d.before = d.walls.disks ∧
  (∀ u ∈ d.walls.contacts, ∀ v ∈ d.walls.contacts,
    (d.walls .right).precedes u v ↔ (d.walls .left).precedes u v) ∧
  (p.r = p.a₀ → ∃ t ∈ Ioo (0 : ℝ) 1,
    ((d.walls .left).part t 1) = linePiece (1+d.foot) 0 ∧
    Disjoint ((d.walls .left).run '' Ioo 0 t) (realPt '' Icc 0 (1+d.foot))) ∧
  d.future.trace ⊆ closure ((⋃ D ∈ insert d.lastDisk d.before, D.U) ∪ d.walls.contacts) ∧
  (∀ s, ∀ t ∈ Ioo (0 : ℝ) 1, (d.walls s).run t ∈ range realPt →
    (∃ j : ℕ, 1 ≤ j ∧ t ∈ d.trueVisits s j) ∨
      (p.r = p.a₀ ∧ s = .left ∧ d.reading s t ∈ Icc 0 (1+d.foot)))

def collisionTime (p : ConeProfile) (x : DiskPair) := (p.fusionTime x.1).toNNReal

def record (d : ConeCollision) (p : ConeProfile) (x : DiskPair) :=
  d.atFusion p x ∧ d.atRecords p ∧
    (∀ C ∈ d.before, ∃ B ∈ (p.banks x).disks,
      d.disk.prior B (p.lift x) ∧ B.U = d.embed '' C.U) ∧
    ∀ B ∈ (p.banks x).disks, d.disk.prior B (p.lift x) →
      ∃ C ∈ d.before, B.U = d.embed '' C.U

/-- Canonical frame of the old lap. Reflection reverses the actual
list, including the two zero marks. DiskPair stores the regular part
of -H. On the lift the reflection exchanges the banks. -/
def reflected (p : ConeProfile) : ConeProfile :=
  ⟨p.K,p.r,-p.b,p.word.swap,fullTurn-p.closing⟩

def reverseDriver (p : ConeProfile) (r : Radial) : Radial :=
  let n := p.markedWord.data.length
  ⟨fun t => -r.W t,
   fun i t => if i < n then fullTurn-r.V (n-1-i) t else 0, r.life⟩

def oriented (p : ConeProfile) (x : DiskPair) (Q : ConeProfile → DiskPair → Prop) :=
  let t := collisionTime p x
  (x.1.fullFusion p.markedWord t ∧ Q p x) ∨
    ((∀ i : p.markedWord.Idx, x.1.gap p.markedWord i t = fullTurn) ∧
      ∃ g : DiskField,
        (∀ φ : DiskTest, g φ = -x.2 (asTest dWin (fun z => φ (star z))) +
          regular dWin (fun _ => 3*period (dual p.K)/2) φ) ∧
        let q := reflected p
        let y : DiskPair := (reverseDriver p x.1,g)
        q.good ∧ collisionTime q y = t ∧ y.1.fullFusion q.markedWord t ∧
        q.lift y = (p.lift x).map mirror ∧
        (∀ s, q.banks y s = (p.banks x s.opp).map mirror) ∧ Q q y)

theorem _root_.IGBlueprint.n72_3 (p : ConeProfile) (hp : p.good) (hr : p.a₀ ≤ p.r)
    (hc : p.c < avoid p.K) :
    ∀ᵐ x ∂p.markedLaw, oriented p x fun q y =>
      ∃ d : ConeCollision, d.record q y := by
  sorry

def gap (p : ConeProfile) (s : Side) (j : ℕ) :=
  j*p.r - s.select p.a₀ 0

def harmonicNullIn (f : SphereMap) (E : Region) :=
  volume {a : ℝ | a ∈ Ico (0 : ℝ) fullTurn ∧ f (cpt a) ∈ E} = 0

def excursionRecord (d : ConeCollision) (s : Side) (j : ℕ) (t : ℝ) :=
  t ∈ d.trueVisits s j ∧ ∃ a < t, a ∈ Ico (0 : ℝ) 1 ∧
    ((d.walls s).part a t).openTrace ⊆ half ∧ (a = 0 ∨ (d.walls s).run a ∈ range realPt)

/-- A test is imposed before the continuation is drawn. The
completed pair is ordinary on the tested cap only. The pullback
uses the restarted field, with its lifted, unwrapped argument. -/
abbrev TestFamily := Set (Word × Curve × HField)

def recordGraph (d : ConeCollision) (p : ConeProfile) (T : TestFamily)
    (s : Side) (W : Word) (B : Curve) (J : SphereMap → Curve → ℝ → Prop) :=
  let k := dual p.K
  let w := d.restart.W 0
  ∃ (U : Region) (f : SphereMap) (a : ℂ → ℝ) (N : Cap) (C : Curve) (G : HField),
    W.ready ∧ (W,C,G) ∈ T ∧ C = jointGraph ((k,W),G) ∧
    ChordChart f U (f (pt 0)) (f pole) ∧ U ⊆ half ∧ InjOn raw U ∧
    Lift H (localCoord f) a ∧ N.valid ∧ points N.inside ⊆ H ∧
    let c := chi k * (s.θ + π)
    let F := fun z => (w : ℂ) + fullTurn * localCoord f z
    restrictField N.inside G =
      pullAdd N.inside (fun z => Complex.exp (Complex.I * F z))
        (fun z => c - chi k*(π/2+(F z).re+a z) -
          p.circular.strength p.K*(F z).re - p.b*(F z).im) (-d.field) ∧
    ∃ v ∈ Ioo (0 : ℝ) 1, B = (C.part 0 v).map f ∧
      (C.part 0 v).trace ⊆ closure (onSphere N.inside) \ N.edge.trace ∧ J f C v

def ordinaryRecord (d : ConeCollision) (p : ConeProfile) (T : TestFamily)
    (s : Side) (j : ℕ) (t : ℝ) :=
  let h := gap p s j / lam (dual p.K)-2
  let B := d.walls s
  (∃ a ∈ Ioo (0 : ℝ) t, ∃ W : Word, d.recordGraph p T s W (B.part a t)
    (fun f C v => ∃ y < (0 : ℝ), y ∉ W.marks ∧ W.cum .left |y| = h ∧
      C.run v = realPt y ∧ f (realPt y) = B.run t)) ∧
  ∃ b ∈ Ioo t 1, d.recordGraph p T s (.adjacent h 0) (B.part t b) (fun _ _ _ => True)

def denseProbes (d : ConeCollision) (p : ConeProfile) (T : TestFamily) (z : ℕ → ℝ) :=
  ∀ s j, 1 ≤ j → 0 < gap p s j → ∀ t ∈ d.trueVisits s j,
    t ∈ closure (d.trueVisits s j ∩ Iio t) →
    let h := gap p s j / lam (dual p.K)-2
    ∀ ε > 0, ∃ a b, t-ε < a ∧ a < b ∧ b < t ∧
      a ∈ d.trueVisits s j ∧ b ∈ d.trueVisits s j ∧
      ((d.walls s).part a b).openTrace ⊆ half ∧ d.reading s b < d.reading s a ∧
      (∃ r ∈ Ioo t 1, d.recordGraph p T s (.adjacent h 0)
        ((d.walls s).part b r) (fun _ _ _ => True)) ∧
      ∀ i, z i ∈ Ioo (d.reading s b) (d.reading s a) →
        ∃ (B : Curve), ∃ v ∈ Ioo a b, ∃ r ∈ Ioo t 1,
          B.start = realPt (z i) ∧ B.finish = (d.walls s).run v ∧
          B.trace ⊆ closure half ∧
          d.recordGraph p T s (.adjacent h (-2-h))
            (B.join ((d.walls s).part v r)) (fun _ _ _ => True)

/-- Disintegrate on the original stopped record. The list, test
and exceptional set are fixed within a fibre, before the sample.
The physical null set is transported to the chosen frame. -/
def toFrame (p : ConeProfile) (x : DiskPair) (E : Region) :=
  if x.1.fullFusion p.markedWord (collisionTime p x) then E
  else (atInfinity (fun z => star z)) '' E

theorem _root_.IGBlueprint.n72_4 (p : ConeProfile) (hp : p.good) (hr : p.a₀ ≤ p.r)
    (hc : p.c < avoid p.K) :
    Conditional p.markedLaw (fun x => x.1.record p.markedWord (collisionTime p x)) id
      (fun _ J => ∀ (z : ℕ → ℝ), DenseRange z → ∀ (E : Region) (T : TestFamily),
        MeasurableSet T → (∀ W : Word, W.ready → ∀ᵐ u ∂paired (dual p.K) W, (W,u) ∈ T) →
        ∀ᵐ x ∂J, oriented p x fun q y =>
          ∃ d : ConeCollision, d.record q y ∧
            (∀ s j, 1 ≤ j → (q.r = q.a₀ → s = .left → j ≠ 1) →
              (d.trueVisits s j).Nonempty → gap q s j ∈ Ioo 0 (2*lam q.K) ∧
                StrictAntiOn (d.reading s) (d.trueVisits s j)) ∧
            (q.a₀ < q.r →
              (1 : ℝ) ∈ closure {t ∈ Ioo (0 : ℝ) 1 |
                (d.walls .left).run t ∈ realPt '' Ioo 0 (1+d.foot)}) ∧
            (harmonicNullIn d.chart (toFrame p x E) →
              d.projection (realPt d.foot) ∉ toFrame p x E ∧
              ∀ s j t, 1 ≤ j → d.excursionRecord s j t →
                d.projection ((d.walls s).run t) ∉ toFrame p x E) ∧
            (∀ s j t, 1 ≤ j → 0 < gap q s j → d.excursionRecord s j t →
              d.ordinaryRecord q T s j t) ∧
            d.denseProbes q T z) := by
  sorry

def oldLap (d : ConeCollision) (p : ConeProfile) (x : DiskPair) :=
  d.old .right = d.lap.join d.remainder ∧
    (d.old .right).Simple ∧ (d.old .left).Simple ∧
    d.old.ordered ((p.lift x).through {d.lap.start}) ∧
    let U := d.chart '' disc
    d.fill ∩ closure (d.embed '' half) = d.lap.trace ∧
    Disjoint d.fill (d.embed '' half) ∧ coneProjection '' d.lap.trace = frontier U ∧
    (∀ s, ∀ t ∈ Ioo (0 : ℝ) 1, ∃ v ∈ Ioo t 1,
      p.bankPassage x s ((d.old s).part t v)) ∧
    harmonicNullIn d.chart (frontier disc) ∧
    d.restart = x.1.rest d.cut ∧
    d.field = x.1.rechart (p.circular.strength p.K) (chi p.K) (-p.b) d.cut x.2 ∧
    (crit p.K < p.c → coneProjection d.lap.finish ∈ disc) ∧
    (p.c = crit p.K → coneProjection d.lap.finish ∈ frontier disc \ {pt 1})

theorem _root_.IGBlueprint.n72_5 (p : ConeProfile) (hp : p.good) (hr : p.a₀ ≤ p.r)
    (hc : p.c < avoid p.K) :
    ∀ᵐ x ∂p.markedLaw, oriented p x fun q y =>
      ∃ d : ConeCollision, d.record q y ∧ d.oldLap q y := by
  sorry

def glued (d : ConeCollision) (p : ConeProfile) (x : DiskPair) :=
  let Z := p.banks x
  let X := p.lift x
  let q := d.embed (realPt d.foot)
  let A := (d.walls .right).map d.embed
  let O := (d.walls .left).map d.embed
  A.start = pt 0 ∧ O.start = pt 0 ∧ A.finish = q ∧
    O.finish = d.lap.start ∧ O.finish = (d.old .left).start ∧
    Z .right = A.join ((d.lap.between q d.lap.finish).join d.remainder) ∧
    Z .left = O.join (d.old .left) ∧
    q ∈ d.lap.trace \ (d.old .left).trace ∧ coneProjection q ∈ disc ∧
    InjOn coneProjection Z.occupied ∧ ∀ s, BackwardsOn X (Z s)

def joinsAt (p : ConeProfile) (x : DiskPair) (C : Chamber) :=
  let A := p.lift x
  C ∈ (p.banks x).disks ∧ ∃ t ∈ C.inside A,
    (A.part 0 t).map coneProjection = x.1.arc (collisionTime p x)

def CriticalComponentLaw (p : ConeProfile) (Z : BankPair) (C : Chamber)
    (f : RoundCell) (J : Measure DiskPair) :=
  Z.fits C f.f ∧ criticalDisk p.K f ∧
    HasLawOn J (fun x =>
      ((C.piece (p.lift x)).map (exchange ∘ InverseOn f.f (closure half)),p.cellField f x))
      (paired p.K (criticalPair p.K))

theorem _root_.IGBlueprint.n72_6 (p : ConeProfile) (hp : p.good) (hr : p.a₀ ≤ p.r)
    (hc : p.c < avoid p.K) :
    (∀ᵐ x ∂p.markedLaw, (∃! C, joinsAt p x C) ∧
      oriented p x fun q y => ∃ d : ConeCollision, d.record q y ∧ d.oldLap q y ∧
        d.glued q y ∧ joinsAt q y d.disk ∧ ∀ C, joinsAt q y C → C = d.disk) ∧
    Conditional p.markedLaw p.banks id
      (fun Z J => p.componentLaw Z J ∧
        ∀ᵐ x ∂J, ∀ B, joinsAt p x B → ∀ C ∈ Z.disks,
          B.prior C (p.lift x) → ∃ f : RoundCell, CriticalComponentLaw p Z C f J) := by
  sorry

theorem _root_.IGBlueprint.n72_7 (p : ConeProfile) (hp : p.good) (hr : p.a₀ ≤ p.r)
    (hc : p.c < avoid p.K) :
    ∀ᵐ x ∂p.markedLaw, oriented p x fun p x =>
      ∃ d : ConeCollision, d.record p x ∧ d.oldLap p x ∧ d.glued p x ∧
      let Z := p.banks x
      let F := coneProjection
      let q := d.embed (realPt d.foot)
      (∃ t ∈ Ioo (0 : ℝ) 1, (Z .right).run t = q ∧
        p.bankVisit x .right (Z .right) t) ∧
      (crit p.K < p.c → ∃ s t, t ∈ Ioo (0 : ℝ) 1 ∧ (Z s).run t = d.lap.start ∧
        F d.lap.start ∈ disc ∧ p.bankVisit x s (Z s) t) ∧
      (p.c = crit p.K →
        ∃ t ∈ Ioo (0 : ℝ) 1, (Z .left).run t = d.lap.start ∧
          p.bankVisit x .left (Z .left) t ∧
          ∃ v ∈ Ioo (0 : ℝ) t, (Z .left).run v = d.embed (realPt (1+d.foot)) ∧
            ((Z .left).part v t).map F = (d.lap.between q d.lap.finish).map F) := by
  sorry

theorem _root_.IGBlueprint.n72_8 (p : ConeProfile) (hp : p.good) (hr : p.a₀ ≤ p.r) :
    (∀ᵐ x ∂p.law, ∀ s, p.bankGraph x s (p.banks x s)) ∧
    Recovers p.law p.signed p.banks ∧
    ∀ (U : Window) (s : Side), let F := coneProjection
      Recovers p.law (fun x => restrictField (U ⊓ dWin) (p.signed x))
        (fun x => ((p.banks x s).map F).through (onSphere U)ᶜ) := by
  sorry

end ConeCollision
end IGBlueprint
