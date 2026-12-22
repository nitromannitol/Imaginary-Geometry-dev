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

def atFusion (d : ConeCollision) (p : ConeProfile) (x : DiskPair) :=
  let A := p.lift x
  (d.cut : ℝ≥0∞) = p.fusionTime x.1 ∧
    d.disk ∈ (p.banks x).disks ∧
    (∃ t ∈ d.disk.inside A, coneProjection (A.run t) = pt (x.1.tip d.cut)) ∧
    (∃ y, ChordChart d.chart (pt '' x.1.dom d.cut) (pt (x.1.tip d.cut)) y) ∧
    p.a₀ ≤ p.r ∧ p.c < avoid p.K ∧
    d.chart (realPt 0) = pt (x.1.tip d.cut) ∧ d.chart (pt Complex.I) = pt 0 ∧
    d.restart = x.1.rest d.cut ∧
    d.field = x.1.rechart (p.circular.strength p.K) (chi p.K) (-p.b) d.cut x.2 ∧
    d.future.map d.projection = (d.restart.path.map (pt ∘ x.1.inv d.cut ∘ value))

def trueVisits (d : ConeCollision) (s : Side) (j : ℕ) :=
  {t ∈ Ioo (0 : ℝ) 1 | (d.walls s).run t ∈
    realPt '' Ioo ((j : ℝ)-1) ((j : ℝ)+d.foot)}

def reading (d : ConeCollision) (s : Side) (t : ℝ) :=
  (value ((d.walls s).run t)).re

def atRecords (d : ConeCollision) (p : ConeProfile) :=
  d.foot ∈ Ioo (-1) 0 ∧
  (d.walls .left).finish = realPt d.foot ∧ (d.walls .right).finish = realPt 0 ∧
  (∀ s, (d.walls s).Simple ∧ BackwardsOn d.future (d.walls s)) ∧
  d.lastDisk ∈ d.walls.disks ∧ d.lastDisk.marked ∧
  realPt '' Icc d.foot 0 ⊆ frontier d.lastDisk.U ∧
  (d.chart (realPt d.foot)) ∈ (d.old .left).trace ∧
  (linePiece (-1) d.foot).map d.chart = (d.old .left).between
    (d.chart (realPt (-1))) (d.chart (realPt d.foot)) ∧
  (∀ D ∈ d.before, D ∈ d.walls.disks ∧ D.prior d.lastDisk d.future) ∧
  d.future.trace ⊆ closure ((⋃ D ∈ insert d.lastDisk d.before, D.U) ∪ d.walls.contacts) ∧
  (∀ s, ∀ t ∈ Ioo (0 : ℝ) 1, (d.walls s).run t ∈ range realPt →
    (∃ j : ℕ, 1 ≤ j ∧ t ∈ d.trueVisits s j) ∨
      (p.r = p.a₀ ∧ s = .right ∧ d.reading s t ∈ Icc 0 (1+d.foot)))

def collisionTime (p : ConeProfile) (x : DiskPair) := (p.fusionTime x.1).toNNReal

def atCut (p : ConeProfile) (x : DiskPair) :=
  Classical.epsilon fun d : ConeCollision => d.atFusion p x ∧ d.atRecords p

theorem _root_.IGBlueprint.n72_3 (p : ConeProfile) (hp : p.good) (hr : p.a₀ ≤ p.r)
    (hc : p.c < avoid p.K) :
    ∀ᵐ x ∂p.law, (atCut p x).atFusion p x ∧ (atCut p x).atRecords p := by
  sorry

def gap (p : ConeProfile) (s : Side) (j : ℕ) :=
  j*p.r - s.select 0 p.a₀

def harmonicNullIn (f : SphereMap) (E : Region) :=
  volume {a : ℝ | a ∈ Ico (0 : ℝ) fullTurn ∧ f (cpt a) ∈ E} = 0

def excursionRecord (d : ConeCollision) (s : Side) (j : ℕ) (t : ℝ) :=
  t ∈ d.trueVisits s j ∧ ∃ a < t, a ∈ Ico (0 : ℝ) 1 ∧
    ((d.walls s).part a t).openTrace ⊆ half ∧ (d.walls s).run a ∈ range realPt

def ordinaryRecord (d : ConeCollision) (p : ConeProfile)
    (s : Side) (j : ℕ) (t : ℝ) :=
  let h := gap p s j / lam (dual p.K)-2
  let W := Word.adjacent (s.select 0 h) (s.select h 0)
  ∃ (U : Region) (f : SphereMap) (a b : ℝ) (G : HField),
    a < t ∧ t < b ∧
    StripChart f U ((d.walls s).run a) ((d.walls s).run b) ∧
    ((d.walls s).part a b) =
      (graphPath (dual p.K) W G).map f ∧
    G = coordField hWin (localCoord (d.projection ∘ f))
      (fun z => (deriv (localCoord (d.projection ∘ f)) z).arg)
      (chi (dual p.K)) (-d.field)

def denseProbes (d : ConeCollision) (p : ConeProfile) (z : ℕ → ℝ) :=
  ∀ s j, 1 ≤ j → ∀ t ∈ closure (d.trueVisits s j) \ d.trueVisits s j,
    ∀ ε > 0, ∃ a b, t-ε < a ∧ a < b ∧ b < t ∧
      d.excursionRecord s j b ∧
      ∀ i, z i ∈ Ioo (d.reading s b) (d.reading s a) →
        ∃ (f : SphereMap) (G : HField) (B : Curve), ∃ v ∈ Ioo a b,
          B.start = realPt (z i) ∧ B.finish = (d.walls s).run v ∧
          B.subarc ((graphPath (dual p.K)
            (.adjacent 0 (gap p s j / lam (dual p.K)-2)) G).map f) ∧
          d.ordinaryRecord p s j t

/-- The null set and dense probes may be chosen from the
retained past and independent data. -/
theorem _root_.IGBlueprint.n72_4 (p : ConeProfile) (hp : p.good) (hr : p.a₀ ≤ p.r)
    (hc : p.c < avoid p.K) (z : ℕ → ℝ) (hz : DenseRange z) (E : Region) :
    ∀ᵐ x ∂p.law, let d := atCut p x
      (∀ s j, 1 ≤ j → (d.trueVisits s j).Nonempty →
        gap p s j ∈ Ioo 0 (2*lam p.K) ∧ StrictAntiOn (d.reading s) (d.trueVisits s j)) ∧
      (p.a₀ < p.r →
        (1 : ℝ) ∈ closure {t ∈ Ioo (0 : ℝ) 1 | d.reading .right t ∈ Ioo 0 (1+d.foot)}) ∧
      (harmonicNullIn d.chart E → d.chart (realPt d.foot) ∉ E ∧
        ∀ s j t, d.excursionRecord s j t → d.projection ((d.walls s).run t) ∉ E) ∧
      (∀ s j t, d.excursionRecord s j t → d.ordinaryRecord p s j t) ∧
      d.denseProbes p z := by
  sorry

def oldLap (d : ConeCollision) (p : ConeProfile) (x : DiskPair) :=
  d.old .left = d.lap.join d.remainder ∧
    (d.old .left).Simple ∧ (d.old .right).Simple ∧
    d.old.ordered ((p.lift x).through {d.lap.start}) ∧
    let U := d.chart '' half
    d.fill ∩ closure U = d.lap.trace ∧
    d.lap.trace = frontier U ∧
    (∀ s, ∀ t ∈ Ioo (0 : ℝ) 1, ∃ v ∈ Ioo t 1,
      p.bankPassage x s ((d.old s).part t v)) ∧
    harmonicNullIn d.chart (frontier disc) ∧
    d.restart = x.1.rest d.cut ∧
    d.field = x.1.rechart (p.circular.strength p.K) (chi p.K) (-p.b) d.cut x.2 ∧
    (crit p.K < p.c → d.projection d.lap.finish ∈ disc) ∧
    (p.c = crit p.K → d.projection d.lap.finish ∈ frontier disc \ {pt 1})

theorem _root_.IGBlueprint.n72_5 (p : ConeProfile) (hp : p.good) (hr : p.a₀ ≤ p.r)
    (hc : p.c < avoid p.K) :
    ∀ᵐ x ∂p.law, (atCut p x).oldLap p x := by
  sorry

def glued (d : ConeCollision) (p : ConeProfile) (x : DiskPair) :=
  let Z := p.banks x
  let X := p.lift x
  let q := realPt d.foot
  Z .left = (d.walls .left).join ((d.lap.between q d.lap.finish).join d.remainder) ∧
    Z .right = (d.walls .right).join (d.old .right) ∧
    q ∈ d.lap.trace \ (d.old .right).trace ∧
    InjOn (coverDisk Complex.I) Z.occupied ∧ ∀ s, BackwardsOn X (Z s)

def CriticalComponentLaw (p : ConeProfile) (Z : BankPair) (C : Chamber)
    (f : RoundCell) (J : Measure DiskPair) :=
  Z.fits C f.f ∧ criticalDisk p.K f ∧
    HasLawOn J (fun x =>
      ((C.piece (p.lift x)).map (exchange ∘ InverseOn f.f (closure half)),p.cellField f x))
      (paired p.K (criticalPair p.K))

theorem _root_.IGBlueprint.n72_6 (p : ConeProfile) (hp : p.good) (hr : p.a₀ ≤ p.r)
    (hc : p.c < avoid p.K) :
    (∀ᵐ x ∂p.law, let d := atCut p x
      d.glued p x ∧ ∃! C, C ∈ (p.banks x).disks ∧
        ∃ t ∈ C.inside (p.lift x), coneProjection ((p.lift x).run t) = pt (x.1.tip d.cut)) ∧
    Conditional p.law (fun x => (p.banks x,(atCut p x).disk)) id
      (fun z J => p.componentLaw z.1 J ∧
        ∀ C ∈ z.1.disks,
          (∀ᵐ x ∂J, z.2.prior C (p.lift x)) →
          ∃ f : RoundCell, CriticalComponentLaw p z.1 C f J) := by
  sorry

theorem _root_.IGBlueprint.n72_7 (p : ConeProfile) (hp : p.good) (hr : p.a₀ ≤ p.r)
    (hc : p.c < avoid p.K) :
    ∀ᵐ x ∂p.law, let d := atCut p x
      let Z := p.banks x
      let F := coverDisk Complex.I
      (∃ t ∈ Ioo (0 : ℝ) 1, (Z .left).run t = realPt d.foot ∧
        (Z .left).throughVisit t F ((p.bankGraph x .left).map F)) ∧
      (crit p.K < p.c → ∃ s t, t ∈ Ioo (0 : ℝ) 1 ∧ (Z s).run t = d.lap.start ∧
        F d.lap.start ∈ disc ∧ (Z s).throughVisit t F ((p.bankGraph x s).map F)) ∧
      (p.c = crit p.K →
        ∃ v ∈ (Z .right).trace, F v = F (realPt d.foot) ∧
          ∃ y ∈ (Z .right).trace, F y = F d.lap.finish ∧
            ((Z .right).between v y).map F = (d.lap.between (realPt d.foot) d.lap.finish).map F) := by
  sorry

theorem _root_.IGBlueprint.n72_8 (p : ConeProfile) (hp : p.good) (hr : p.a₀ ≤ p.r) :
    (∀ᵐ x ∂p.law, ∀ s, p.banks x s = p.bankGraph x s) ∧
    ∀ (U : Window) (s : Side), let F := coverDisk Complex.I
      Recovers p.law (fun x => restrictField U (p.signed x))
        (fun x => ((p.banks x s).map F).through (onSphere U)ᶜ) := by
  sorry

end ConeCollision
end IGBlueprint
