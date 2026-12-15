import IGBlueprint.Inward
import IGBlueprint.S33Visits

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! Dense visits to deterministic sites of an inward exploration.
Pin is the section of the unsigned regular field. Turn is added to
both *inward* marks. Changing both integers by one subtracts r in the
signed disk. The x-dependent origins of the integers are arbitrary. -/

structure InwardSurvey (p : Seed) (Ω Y : Type) where
  h : Ω → WPField p.r
  e : Ω → Inward
  labels : ℕ → ℂ
  history : ℝ → Ω → Y
  turn : ℕ → Ω → ℤ
  pin : ℕ → Ω → ℤ

variable {p : Seed} {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]

namespace InwardSurvey
variable (d : InwardSurvey p Ω Y)

def time (j : ℕ) (x : Ω) := (d.e x).visit (d.labels j)
def s (j : ℕ) (x : Ω) := (d.e x).A (d.time j x)
def active (j : ℕ) := {x | (d.e x).occurs (d.labels j)}
def law (P : Measure Ω) (j : ℕ) := P.restrict (d.active j)

def Z (j : ℕ) (x : Ω) :=
  (d.time j x, d.history (d.time j x) x, (d.e x).word p (d.s j x) (d.turn j x))

def earlier (j i : ℕ) (x : Ω) :=
  if x ∈ d.active i ∧ d.time i x ≤ d.time j x then
    some (d.Z i x, d.turn i x-d.turn j x, d.pin i x-d.pin j x) else none

def field (j : ℕ) (x : Ω) := shift (d.h x).rep (d.pin j x*p.r)
def chart (j : ℕ) (x : Ω) := (d.e x).diskField p (d.s j x) (d.field j x)
def tail (j : ℕ) (x : Ω) := (d.e x).future (d.s j x) (d.turn j x)

/-- On the survival event one can pin without seeing the field in V. -/
def exterior (Q : Measure Ω) (j : ℕ) :=
  ∀ V : Window,
    let B := win (closure (points V))ᶜ
    let ν := Q.restrict {x | insideCompactly V ((d.e x).U (d.s j x))}
    Recovers ν (fun x => (d.Z j x,(d.h x).part B))
      (fun x => restrictField B (d.field j x))

def valid (P : Measure Ω) :=
  HasLawOn P d.h (wpField p.r) ∧
  (∀ᵐ x ∂P, (d.e x).chain ∧ ∀ u ∈ (d.e x).I, ∀ t ∈ (d.e x).I, u < t →
    ∃ j, x ∈ d.active j ∧ d.time j x ∈ Ioo u t) ∧
  ∀ j, NullMeasurableSet (d.active j) P ∧
    let Q := d.law P j
    AEMeasurable (d.Z j) Q ∧ AEMeasurable (d.field j) Q ∧ d.exterior Q j ∧
    Recovers Q (d.Z j) (fun x => (d.e x).record (d.time j x)) ∧
    (∀ i, Recovers Q (d.Z j) (d.earlier j i)) ∧
    (∀ t, Recovers (Q.restrict {x | t ≤ d.time j x}) (d.Z j) (d.history t)) ∧
    (∀ᵐ x ∂Q, ∀ i, x ∈ d.active i →
      d.pin i x - d.pin j x = d.turn i x - d.turn j x)

def tests (P : Measure Ω) :=
  ∀ j, let Q := d.law P j
    ProjectionTest Q (readSigma Q (d.Z j)) (d.field j) 0
      (fun x => (d.e x).survivor (d.time j x)) ∧
    Given Q (d.Z j) (d.chart j) (fun z => gffLaw dWin (z.2.2.harmonic p.q (p.C+p.P)))

def restarts (P : Measure Ω) :=
  ∀ j, Given (d.law P j) (d.Z j) (fun x => (d.tail j x,d.chart j x))
    (fun z => diskK p.q p.b (p.C+p.P) z.2.2)

end InwardSurvey

/-- 34.2. Here K = p.q, A = p.a, r = (ρ+2)λ' = p.r. The
extra P in the disk constant is lost in the exterior pullback. -/
theorem n34_2 (P : Measure Ω) (hp : p.good) (hK : 4 < p.q) (hr : p.P/2 ≤ p.r)
    (d : InwardSurvey p Ω Y) (hd : d.valid P) (ht : d.tests P) :
    d.restarts P ∧ ∃ X : Ω → PlaneRay,
      HasLawOn P (fun x => (X x, invertedField p (d.h x))) (entrance p) ∧
      ∀ᵐ x ∂P, (d.e x).inverts (X x) := by
  sorry

end IGBlueprint
