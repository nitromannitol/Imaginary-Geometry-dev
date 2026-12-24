import IGBlueprint.OccupiedStrip

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! §46.2. At a successful test the visited pair may be used
with its integer marks. The period representative used in the
observation is pinned OUTSIDE the zero component. We do not keep
an absolute integer relative to an unseen global pin. -/

def sphericalArea (A : Region) :=
  ∫ z : ℂ in pt ⁻¹' A, 4/(1+‖z‖^2)^2 ∂volume

namespace Curve

def sTime (c : Curve) (t : ℝ) := sphericalArea (c.part 0 t).trace

def sPath (c : Curve) (t : ℝ) :=
  if t ≤ 0 then c.start else if c.sTime 1 ≤ t then c.finish else
    c.run (sInf {u ∈ unitInterval | t ≤ c.sTime u})

def areaRegular (c : Curve) :=
  StrictMonoOn c.sTime unitInterval ∧ ContinuousOn c.sTime unitInterval ∧
    Continuous c.sPath ∧ ∀ t ∈ unitInterval, c.sPath (c.sTime t) = c.run t

def cellFilling (c : Curve) (z : SeedList) :=
  let V := interior c.finiteTrace
  let W := c.finiteTrace \ V
  c.start = pole ∧ c.finish = pt 0 ∧ c.times (pt 0) = {1} ∧
    volume W = 0 ∧ Disjoint (range z) W ∧
    (∀ i, z i ∈ V → ∃! t, t ∈ c.times (pt (z i))) ∧
    (∀ᵐ x ∂volume.restrict V, ∃! t, t ∈ c.times (pt x)) ∧
    ∀ s t, 0 ≤ s → s < t → t ≤ 1 →
      (interior (c.part s t).finiteTrace).Nonempty

end Curve

def pinBasis := Classical.epsilon fun q : ℕ → ℂ × ℝ =>
  DenseRange q ∧ ∀ i, ratPoint (q i).1 ∧ ∃ r : ℚ, (q i).2 = r

def pinWindow (B : Window) :=
  let T := fun i => ballWin (pinBasis i).1 (pinBasis i).2
  T (sInf {i | 0 < (pinBasis i).2 ∧ insideCompactly (T i) B ∧
    (0 : ℂ) ∉ closure (points (T i))})

def exteriorIndex {r : ℝ} (h : WPField r) (B : Window) :=
  let C := pinWindow B
  Classical.epsilon fun j : ℤ => (restrictField C (shift h.rep (j*r))) (unitTest C) ∈ Ico 0 r

def exteriorPin {r : ℝ} (h : WPField r) (B : Window) :=
  shift h.rep (exteriorIndex h B * r)

def outerPatch {r : ℝ} (h : WPField r) (B : Window) : Patch :=
  ⟨B,restrictField B (exteriorPin h B)⟩

def fieldGrowth (A : Window) (M : PlaneField) :=
  HarmonicDist M (points A) ∧ (∃ t f, normalizedDisk A t f) ∧
    ∀ t f, normalizedDisk A t f → ∃ C : ℝ, 0 < C ∧ ∀ z ∈ D,
      |hvalue M (localCoord f z)| ≤ C*(1 - Real.log (1-‖z‖))

structure ConeVisits (p : Seed) (Ω : Type) where
  h : Ω → WPField p.r
  path : Ω → Curve
  z : SeedList
  chosen : Ω → ℕ → ℤ

namespace ConeVisits

variable {p : Seed} {Ω : Type} [MeasurableSpace Ω] (d : ConeVisits p Ω)

def visited (i : ℕ) := {x | d.z i ∈ (d.path x).finiteTrace}
def event (P : Measure Ω) (i : ℕ) := P.restrict (d.visited i)
def time (x : Ω) (i : ℕ) := (d.path x).firstTime {pt (d.z i)}
def prior (x : Ω) (j i : ℕ) := x ∈ d.visited j ∧ d.time x j ≤ d.time x i
def past (x : Ω) (i : ℕ) := (d.path x).part 0 (d.time x i)
def target (x : Ω) (i : ℕ) := win (pt ⁻¹' zeroComponent (d.past x i).trace)
def outside (x : Ω) (i : ℕ) := win (points (d.target x i))ᶜ

def logarithm (i : ℕ) (j : ℤ) := deck j (d.z i).log
def liftField (x : Ω) (n : ℤ) := shift (d.h x).rep (n*p.r)
def test (x : Ω) (i : ℕ) (n j : ℤ) := regularPair p (d.liftField x n) (d.logarithm i j)
def success (x : Ω) (i : ℕ) (n : ℤ) := d.test x i n (d.chosen x i+n)
def pin (x : Ω) (i : ℕ) := exteriorIndex (d.h x) (d.outside x i)
def realField (i : ℕ) (x : Ω) := d.liftField x (d.pin x i)

def kept (i : ℕ) (x : Ω) (j : ℕ) :=
  if d.prior x j i then some (d.success x j (d.pin x j)) else none

def record (i : ℕ) (x : Ω) :=
  let c := d.past x i
  (c.sTime 1,c.sPath,d.kept i x,outerPatch (d.h x) (d.outside x i))

def changes (i : ℕ) (x : Ω) (j : ℕ) :=
  if d.prior x j i then some (d.pin x j - d.pin x i) else none

def admissible (P : Measure Ω) :=
  IsProbabilityMeasure P ∧ HasLawOn P d.h (wpField p.r) ∧ AEMeasurable d.path P ∧
    AEMeasurable d.chosen P ∧ DenseRange d.z ∧ (∀ i, d.z i ≠ 0) ∧
    (∀ᵐ x ∂P, (d.path x).cellFilling d.z)

end ConeVisits

end IGBlueprint
