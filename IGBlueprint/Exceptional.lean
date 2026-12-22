import IGBlueprint.S63GraphsData
import IGBlueprint.S48ConcatData

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! An inherited target in a clean upper disk. The lower disk
is taken in its Jordan chart even if its projection has pinches.
Variables s indexing an arm always refer to the outward chart.
Thus .right means L and corresponds to the inward negative ray. -/

structure PlaneList where
  label : ℕ → ℂ
  h : PlaneField
  ray : ℕ → Side → Ray

namespace PlaneList

def walls (b : PlaneList) (i : ℕ) : Walls :=
  let L := b.ray i .right
  (L.ground,L.companion (b.ray i .left))

def actual (b : PlaneList) (k : ℝ) (i : ℕ) :=
  (b.ray i .right).groundField (.flow k 0 0) b.h

def arm (b : PlaneList) (i : ℕ) (s : Side) := planeBranch (b.label i) (b.ray i s)

def law {Ω : Type} [MeasurableSpace Ω] (k : ℝ) (P : Measure Ω)
    (B : Ω → PlaneList) :=
  IsProbabilityMeasure P ∧ ∃ z : SeedList, DenseRange z ∧ (∀ x, (B x).label = z) ∧
    ∀ (i : ℕ) (s : Side),
      ordinarySample P (.plane (period k)) k (z i) s.opp.θ (fun x => (B x).h)
        (fun x => (B x).ray i s)

end PlaneList

def Lens.cleanUpper (l : Lens) (k : ℝ) (z : ℂ) (d : Walls) :=
  let f := l.chartAt z
  let W := fun s : Side => planeBranch z (s.select d.1 d.2)
  l.atWalls k d .right ∧ l.scaled ∧ InjOn f (closure half) ∧
    ∀ s, (∀ x ∈ f '' closure s.physicalRay, (W s).visits x = 1) ∧
      Disjoint (bank f s) (W s.opp).trace

structure Host where
  K : ℝ
  b : PlaneList
  i : ℕ
  j : ℕ

namespace Host

def k (d : Host) := dual d.K
def z (d : Host) := d.b.label d.i
def u (d : Host) := d.b.label d.j
def c (d : Host) := ordinaryContour d.k d.b.h
def C (d : Host) := diskAt d.k (d.b.walls d.i) .right (d.u-d.z)
def V (d : Host) := diskAt d.k (d.b.walls d.j) .left (d.z-d.u)
def clean (d : Host) :=
  d.c.through d.z < d.c.through d.u ∧ d.C.cleanUpper d.k d.z (d.b.walls d.i)

def inC (d : Host) := d.C.chartAt d.z
def outC (d : Host) := d.inC ∘ exchange
def invC (d : Host) := InverseOn d.outC (closure half)
def inV (d : Host) := d.V.chartAt d.u ∘ exchange
def q (d : Host) := value (InverseOn d.inC half (pt d.u))
def qV (d : Host) := value (InverseOn d.inV half (pt d.z))
def g (d : Host) := -d.C.unsigned d.k d.z (d.b.actual d.k d.i)
def v (d : Host) := d.V.lowerField d.k d.u (d.b.actual d.k d.j)
def a (d : Host) := d.inC (pt 0)
def w (d : Host) := d.inV pole
def D (d : Host) := onSphere (d.C.window d.z) ∩ onSphere (d.V.window d.u)

def cut (d : Host) := (pairedFill d.K d.v).byLabel d.qV
def τ (d : Host) := d.cut.halfCut.cap 1
def stage (d : Host) := criticalStage d.K d.v
def driver (d : Host) := d.stage.W d.τ
def toV (d : Host) := d.cut.hydroChart ∘ translate d.driver
def inD (d : Host) := d.inV ∘ d.toV
def outD (d : Host) := d.inD ∘ exchange
def common (d : Host) := d.invC ∘ d.outD

def depth (d : Host) (e : Side) := d.cut.endImage e - d.driver
def word (d : Host) : Word :=
  ⟨[(d.depth .left,crit d.K)],[(d.depth .right,crit d.K)]⟩

def field (d : Host) :=
  moveField hWin d.driver 0 (d.cut.hydroField d.K d.v)

def closing (d : Host) := jointGraph ((d.K,d.word),d.field)

def resolved (d : Host) :=
  d.q ∈ H ∧ d.qV ∈ H ∧ d.V.atWalls d.k (d.b.walls d.j) .left ∧
    d.a ≠ d.w ∧ ChordChart d.inD d.D d.a d.w ∧
    d.word.legal ∧ d.depth .left ≤ 0 ∧ 0 ≤ d.depth .right ∧
    d.depth .left < d.depth .right ∧
    d.cut.halfCut.hydro 1 d.τ d.cut.hydroChart ∧ d.stage.generated ∧
    d.stage.path = (d.stage.segment d.τ).join (d.closing.map d.toV)

def arm (d : Host) (s : Side) :=
  (geometricBanks d.K .bare d.q d.g s).map (coverOut d.q)

def actualArm (d : Host) (s : Side) := (d.arm s).map d.outC

def foot (d : Host) (s : Side) := exchange (realPt (d.depth s.opp))
def attachment (d : Host) (s : Side) := d.outD (d.foot s)
def oldSide (d : Host) (s : Side) := (alongRay s).through {d.foot s}
def old (d : Host) (s : Side) := (d.oldSide s).openTrace
def newSide (d : Host) (s : Side) := (alongRay s).after (d.oldSide s)
def fresh (d : Host) (s : Side) :=
  if d.foot s = pole then ∅ else (d.newSide s).openTrace

end Host

end IGBlueprint
