import IGBlueprint.Boundary
import IGBlueprint.Restart

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! Counterflow bands. A chart in ChordChart is the inverse
uniformization. Chart coordinates of an IG I counterflow run from
infinity to zero in the physical half-plane. -/

def EndScreen (c : Curve) :=
  ∀ t ∈ Ioc (0 : ℝ) 1, ∃ ε : ℝ, 0 < ε ∧
    Disjoint (c.run '' Icc t 1) (sBall (pt 0) ε) ∧
    ∀ U, IsComp (half \ (c.part 0 t).trace) U → pole ∈ closure U →
      Disjoint U (sBall (pt 0) ε)

def RayStart (c : Curve) :=
  ∀ s : Side, ∀ ε : ℝ, 0 < ε → ∃ t ∈ Ioo (0 : ℝ) (min ε 1), c.run t ∈ s.physicalRay

def NoSimplePiece (c : Curve) :=
  ∀ u v : ℝ, 0 ≤ u → u < v → v < 1 → ∀ d : Curve, d.Simple →
    ¬ (c.part u v).trace ⊆ d.trace

/-- One ordered Jordan component with physical entrance and exit.
For non-Jordan settings later in the text, distinct accesses belong
to the uniformizing chart instead of this structure. -/
structure Chamber where
  U : Region
  enter : Sph
  leave : Sph
deriving Inhabited

namespace Chamber

instance : MeasurableSpace Chamber := observed fun A : Chamber => ((fun z => sInf {r | ∃ u ∈ A.Uᶜ, r = sdist z u}),A.enter,A.leave,decide (IsOpen A.U),decide (A.U = univ))

def marked (C : Chamber) := ∃ f, StripChart f C.U C.enter C.leave

def chart (C : Chamber) := Classical.epsilon fun f => StripChart f C.U C.enter C.leave

def first (C : Chamber) (c : Curve) := c.firstTime {C.enter}
def last (C : Chamber) (c : Curve) := c.firstTime {C.leave}
def inside (C : Chamber) (c : Curve) := Ioo (C.first c) (C.last c)
def interval (C : Chamber) (c : Curve) := Icc (C.first c) (C.last c)
def piece (C : Chamber) (c : Curve) := c.between C.enter C.leave

def covered (C : Chamber) (c : Curve) :=
  C.enter ∈ c.trace ∧ C.leave ∈ c.trace ∧ C.first c < C.last c ∧
  (C.piece c).trace ⊆ closure C.U ∧ frontier C.U ⊆ (C.piece c).trace

def prior (C D : Chamber) (c : Curve) := C.last c ≤ D.first c

/-- The physical right walk R gives the right side in WALK order.
The counterflow enters where the two walks leave. -/
def gap (C : Chamber) (L R : Curve) :=
  C.marked ∧
  (∃ V ∈ InteractingSLE.betweenComponents R.finiteTrace L.finiteTrace, C.U = pt '' V) ∧
  L.precedes C.leave C.enter ∧ R.precedes C.leave C.enter ∧
  let l := L.between C.leave C.enter
  let r := R.between C.leave C.enter
  frontier C.U = l.trace ∪ r.trace ∧ Disjoint l.openTrace r.openTrace

end Chamber

def Tiled (c : Curve) (A : Set Chamber) :=
  (∀ C ∈ A, C.marked ∧ C.covered c) ∧
  (∀ C ∈ A, ∀ D ∈ A, C ≠ D → C.prior D c ∨ D.prior C c) ∧
  ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ 1 →
    ∃ C ∈ A, (Ioo s t ∩ C.inside c).Nonempty

def BackwardsOn (c a : Curve) :=
  a.trace ⊆ c.trace ∧ ∀ x ∈ a.trace, ∀ y ∈ a.trace,
    a.precedes x y ↔ c.precedes y x

def frontierOrder (L R c : Curve) :=
  let Z := L.trace ∩ R.trace
  let A := {C : Chamber | C.gap L R}
  L.Simple ∧ R.Simple ∧ halfChord L ∧ halfChord R ∧
  (∀ x ∈ Z, ∀ y ∈ Z, L.precedes x y ↔ R.precedes x y) ∧
  (∀ d : Curve, d.Simple → ¬ d.trace ⊆ Z) ∧
  (∀ V ∈ InteractingSLE.betweenComponents R.finiteTrace L.finiteTrace,
    ∃! C ∈ A, C.U = pt '' V) ∧
  Tiled c A ∧ BackwardsOn c L ∧ BackwardsOn c R ∧
  (∀ C ∈ A, ∀ D ∈ A, C ≠ D →
    (C.prior D c ↔ L.precedes D.enter C.leave)) ∧
  (∀ x ∈ Z, c.visits x = 1) ∧
  ∀ x ∈ c.trace \ Z, ∃! C ∈ A, x ∈ closure C.U ∧ c.times x ⊆ C.interval c

abbrev History (Ω : Type) := InteractingSLE.ExplSpec → ℕ → Ω → (ℝ≥0 → ℝ) × ℝ≥0∞

def IGHistories {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] (k : ℝ) (b : Steps) (P : Measure Ω) [IsFiniteMeasure P]
    (h : Ω → HField) (E : History Ω) :=
  ∀ s : InteractingSLE.ExplSpec, InteractingSLE.IsBoundaryContinuedProgram s.2.2 →
    InteractingSLE.IsStagedHistory k b.value b.changes P h s (E s) ∧
    InteractingSLE.StagedPiecesRegular k b.value b.changes P s (E s)

def boundaryWalkSet {Ω : Type} (k : ℝ) (b : Steps) (E : History Ω) (s : Side) (ω : Ω) :=
  let w := InteractingSLE.boundaryWalkSpec b.value b.changes (-s.sign*π/2) (decide (s = .right))
  InteractingSLE.ExplState.physSet k b.value b.changes w (fun i => E w i ω)

end IGBlueprint
