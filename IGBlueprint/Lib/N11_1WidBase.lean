import IGBlueprint.Rectangles

/-! # Node 11.1 for wider gates: rectangles of the height `Hh`

The definitions of `IGBlueprint.Rectangles` for conformal rectangles `|re| < 4`, `0 < im < Hh` with one common
height `Hh ≥ 1` (so of the shape `8 : Hh`). For `Hh = 1` these are the definitions there. The proof of node 11.1 is
repeated only where it uses the shape of the rectangle. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

/-- The common height of the rectangles. -/
class IGBlueprint.Lib.Wid.Tall where
  height : ℝ
  one_le : 1 ≤ height

namespace IGBlueprint.Lib.Wid

variable [Tall]

/-- The common height of the rectangles. -/
def Hh : ℝ := Tall.height

theorem one_le_Hh : 1 ≤ Hh := Tall.one_le

@[simp] theorem Hh_pos : 0 < Hh := one_pos.trans_le one_le_Hh

@[simp] theorem Hh_nonneg : 0 ≤ Hh := Hh_pos.le

@[simp] theorem Hh_ne : Hh ≠ 0 := Hh_pos.ne'

/-- The top of the central line. -/
def iH : ℂ := ⟨0, Hh⟩

@[simp] theorem iH_re : iH.re = 0 := rfl

@[simp] theorem iH_im : iH.im = Hh := rfl

theorem iH_eq : iH = (Hh : ℂ) * Complex.I := by apply Complex.ext <;> simp

theorem half_le_Hh : 1 / 2 ≤ Hh / 2 := by linarith [one_le_Hh]

/-- The rectangle, in units of its half-width divided by four. -/
def rect : Set ℂ := {z : ℂ | |z.re| < 4 ∧ z.im ∈ Ioo 0 Hh}
def withRails : Set ℂ := {z : ℂ | |z.re| < 4 ∧ z.im ∈ Icc 0 Hh}
def transverse : Set ℂ := {z ∈ withRails | z.re = 0}
def rCenter : ℂ := ⟨0, Hh / 2⟩

/-- A conformal rectangle in one prime-end coordinate system. Its
longitudinal coordinate increases towards the omitted cap. -/
abbrev Gate := ℂ → Sph

def Gate.clear (g : Gate) (d : ChordData) (δ : ℝ) :=
  ContinuousOn g withRails ∧ InjOn g withRails ∧ MapsTo g rect half ∧
  DifferentiableOn ℂ (value ∘ g) rect ∧
  (∀ z ∈ withRails \ rect, ∃ s : Side, ∃ x ∈ s.ray,
    g z = realPt x ∧ x ∉ d.w.marks) ∧
  let F := value ∘ d.f ∘ g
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

end IGBlueprint.Lib.Wid
