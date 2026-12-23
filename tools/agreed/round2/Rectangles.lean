import IGBlueprint.S10CutsData

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! §11.1. Work in the prime-end half-plane of each ordinary stage.
The physical strip is written in exponentiated coordinates, as in Bands.
An inherited slit may give two chart points with the same landing. -/

structure ChordData where
  w : Word
  f : SphereMap
deriving Inhabited

namespace ChordData

instance : MeasurableSpace ChordData := observed fun d : ChordData => (d.w,d.f)

def region (d : ChordData) := d.f '' half
def launch (d : ChordData) := d.f (pt 0)
def goal (d : ChordData) := d.f pole
def good (d : ChordData) := d.w.ready ∧ Extended d.f half d.region ∧ d.region ⊆ half
def bounded (d : ChordData) (N : ℕ) (B : ℝ) :=
  ∀ s, (d.w.atSide s).length ≤ N ∧ (∀ r : ℝ, 0 ≤ r → |d.w.cum s r| ≤ B)
def law (d : ChordData) (k : ℝ) := chordIn d.f k d.w

def sameReading (a b : ChordData) (u v : Sph) : Prop :=
  (u = pole ∧ v = pole) ∨ (u = pt 0 ∧ v = pt 0) ∨
  ∃ (s : Side), ∃ x ∈ s.ray, ∃ y ∈ s.ray, u = realPt x ∧ v = realPt y ∧
    a.w.cum s |x| = b.w.cum s |y|

/-- Comparison at an access, using the actual change of charts from
the interior. This distinguishes both banks of any inherited slit. -/
def matchesAt (a b : ChordData) (u : Sph) :=
  ∃ v ∈ closure half \ half, a.f u = b.f v ∧ a.sameReading b u v ∧
    Tendsto (InverseOn b.f half ∘ a.f) (𝓝[half] u) (𝓝 v)

def agrees (a b : ChordData) (Z : Region) :=
  a.region ∩ Z = b.region ∩ Z ∧
  (∀ u ∈ closure half \ half, a.f u ∈ Z → a.matchesAt b u) ∧
  (∀ u ∈ closure half \ half, b.f u ∈ Z → b.matchesAt a u)

end ChordData

def rect := {z : ℂ | |z.re| < 4 ∧ z.im ∈ Ioo 0 1}
def withRails := {z : ℂ | |z.re| < 4 ∧ z.im ∈ Icc 0 1}
def transverse := {z ∈ withRails | z.re = 0}
def rCenter : ℂ := Complex.I/2

/-- A conformal rectangle in one prime-end coordinate system. Its
longitudinal coordinate increases towards the omitted cap. -/
abbrev Gate := ℂ → Sph

/-- The change of the longitudinal unit. -/
def stretch (a : ℝ) (z : ℂ) : ℂ := ⟨z.re / a, z.im⟩

/-- The gate is conformal on `8a : 1` after a change of the longitudinal unit by `a ∈ [min δ 1, 1]`. -/
def Gate.clear (g : Gate) (d : ChordData) (δ : ℝ) :=
  ContinuousOn g withRails ∧ InjOn g withRails ∧ MapsTo g rect half ∧
  (∀ z ∈ withRails \ rect, ∃ s : Side, ∃ x ∈ s.ray,
    g z = realPt x ∧ x ∉ d.w.marks) ∧
  ∃ a ∈ Icc (min δ 1) 1, 0 < a ∧
    DifferentiableOn ℂ (value ∘ g ∘ stretch a) {z : ℂ | |z.re| < 4 * a ∧ z.im ∈ Ioo 0 1} ∧
    let F := value ∘ d.f ∘ g ∘ stretch a
    δ ≤ ‖deriv F rCenter‖ / ‖F rCenter‖

structure Partition (n : ℕ) where
  d : ChordData
  core : SphereMap
  gate : Fin n → Gate

namespace Partition

variable {n : ℕ}

def common (P : Partition n) := P.core '' half

def wall (P : Partition n) := ⋃ i, P.gate i '' transverse

def excluded (P : Partition n) := ⋃ i, P.gate i '' withRails

def inCap (P : Partition n) (i : Fin n) (z : Sph) :=
  z ∈ connectedComponentIn (closure half \ (P.gate i '' transverse))
    (P.gate i (1+rCenter))

def valid (P : Partition n) (N : ℕ) (B δ : ℝ) : Prop :=
  P.d.good ∧ P.d.bounded N B ∧
  (∀ i, Gate.clear (P.gate i) P.d δ) ∧
  (∀ i j, i ≠ j → Disjoint (P.gate i '' withRails) (P.gate j '' withRails)) ∧
  StripChart P.core P.common (pt 0) (P.core pole) ∧ IsComp (half \ P.wall) P.common ∧
  (∀ i, ∀ z ∈ rect, P.gate i z ∈ P.common ↔ z.re < 0)

def into (P : Partition n) := InverseOn P.core (closure half)

/-- First stop at the artificial boundary if reached. Such an exit
is thrown away unless an earlier common decision has already stopped us. -/
def read (P : Partition n) (S : PrefixStop) (c : Curve) : Curve :=
  let y := (c.through P.wall).map P.into
  if y ∈ S.hits then S.cut y else y

def confined (P : Partition n) (S : PrefixStop) (c : Curve) :=
  let a := (P.read S c).map P.core
  a.Prefix c ∧ Disjoint a.trace P.excluded

def records (P : Partition n) (k : ℝ) (S : PrefixStop) :=
  ((chordal k P.d.w).restrict {c | P.confined S c}).map (P.read S)

def physical (P : Partition n) (c : Curve) := c.map (P.d.f ∘ P.core)

def place (P : Partition n) (i : Fin n) (z : ℂ) := P.d.f (P.gate i z)

def nearby (P : Partition n) (R : ℝ) := ⋃ i, band (level (P.place i rCenter)) R

end Partition

/-- An additional measurable restriction depends only on the recorded
arc with its prime-end visits. In particular no unobserved continuation
enters the decision. -/
structure Comparison (n : ℕ) where
  A : Bool → Partition n
  S : PrefixStop
  keep : Set Curve

namespace Comparison

variable {n : ℕ}

def before (C : Comparison n) := C.A false
def alt (C : Comparison n) := C.A true

def sameCore (C : Comparison n) :=
  let a := C.before
  let b := C.alt
  EqOn (a.d.f ∘ a.core) (b.d.f ∘ b.core) (closure half) ∧
  (∀ z ∈ closure half \ half, a.core z ∉ a.wall →
    a.d.sameReading b.d (a.core z) (b.core z)) ∧
  ((∃ z ∈ closure half, a.core z = pole ∧ b.core z = pole) ∨
    ∃ i, a.inCap i pole ∧ b.inCap i pole)

def valid (C : Comparison n) (N : ℕ) (B δ : ℝ) :=
  C.S.Valid ∧ MeasurableSet C.keep ∧ C.sameCore ∧
  (∀ t, (C.A t).valid N B δ) ∧
  (∀ i, EqOn (C.before.place i) (C.alt.place i) withRails) ∧
  (∀ i, ∀ z ∈ withRails \ rect,
    C.before.d.sameReading C.alt.d (C.before.gate i z) (C.alt.gate i z))

def law (C : Comparison n) (k : ℝ) (t : Bool) :=
  ((C.A t).records k C.S).restrict C.keep

def agrees (C E : Comparison n) (R : ℝ) :=
  (∀ i, EqOn (C.before.place i) (E.before.place i) withRails) ∧
  ∀ t, (C.A t).d.agrees (E.A t).d (C.before.nearby R)

end Comparison

/-- The restrictions agree as oriented arcs, keeping the order of all
their visits. The two parameters outside the region need not agree. -/
def OrderedMatch (Z : Region) (c d : Curve) : Prop :=
  ∃ u : unitInterval ≃o unitInterval, ∀ t : unitInterval,
    c.rep t ∈ Z ∨ d.rep (u t) ∈ Z → c.rep t = d.rep (u t)

def logDensity {X : Type} [MeasurableSpace X] (ν μ : Measure X) (g : X → ℝ) :=
  Measurable g ∧ Equivalent ν μ ∧ ν = weight μ (Real.exp ∘ g)

end IGBlueprint
