import IGBlueprint.Inherited
import IGBlueprint.HalfRays
import IGBlueprint.S19Data

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! §43. The forward chart runs from 0 to infinity. In this chart
the ordinary field is the NEGATIVE of the signed K-field. The label
of a color is the shore it matches. Thus 'left' is +π/2. -/

def Word.twoEnded (w : Word) (K : ℝ) :=
  w.legal ∧ ∀ e r, 0 ≤ r → w.cum e r < avoid K

def Word.unsigned (w : Word) (K : ℝ) : Steps := ⟨-w.heights K,w.breaks⟩

def Side.θ (s : Side) := -s.sign * π/2

/-- The derivative lift is -2 arg v. Subtract a half-period. -/
def exchangeField (k : ℝ) (h : HField) :=
  pullAdd hWin (fun z => -z⁻¹) (fun z => 2*chi k*z.arg-period k/2) h

def flipField (h : HField) :=
  Classical.epsilon fun G : HField => ∀ φ : Test hWin,
    G φ = -h (asTest hWin (fun z => φ (-star z)))

structure ArmInput where
  K : ℝ
  w : Word
  z : ℂ
  h : HField

namespace ArmInput

def k (a : ArmInput) := dual a.K
def b (a : ArmInput) := a.w.unsigned a.K
def mirrored (a : ArmInput) : ArmInput :=
  ⟨a.K,a.w.swap,-star a.z,flipField a.h⟩

def reversed (a : ArmInput) : ArmInput :=
  ⟨a.K,a.w.complement a.K,-a.z⁻¹,exchangeField a.k a.h⟩

def exchangedPositive (a : ArmInput) := a.reversed.mirrored

def incoming (a : ArmInput) (s : Side) := halfRay a.k s.θ a.b a.z a.h

def initial (a : ArmInput) (s : Side) := Ray.limitPath hWin a.z (a.incoming s)

def land (a : ArmInput) (s : Side) := (value (a.initial s).finish).re

def first (a : ArmInput) := a.initial .left
def x (a : ArmInput) := a.land .left
def wrong (a : ArmInput) := 0 < a.x
def large (a : ArmInput) := crit a.K < a.w.cum .right a.x

end ArmInput

/-- Inverse uniformization of the slit by the initial arm.
The real order is old opening, chosen access, seed, second access.
Hydrodynamic scale and branch are fixed at infinity. -/
structure ArmSlit where
  f : SphereMap
  arg : ℂ → ℝ
  opening : ℝ
  seed : ℝ
  other : ℝ
deriving Inhabited

namespace ArmSlit

def valid (l : ArmSlit) (a : ArmInput) :=
  Extended l.f half (half \ a.first.trace) ∧ l.f pole = pole ∧
    (∃ c : ℝ, Tendsto (fun z => localCoord l.f z - z)
      (cocompact ℂ ⊓ 𝓟 H) (𝓝 (c : ℂ))) ∧
    Lift H (localCoord l.f) l.arg ∧ Tendsto l.arg (cocompact ℂ ⊓ 𝓟 H) (𝓝 0) ∧
    l.opening < 0 ∧ 0 < l.seed ∧ l.seed < l.other ∧
    l.f (realPt l.opening) = pt 0 ∧ l.f (pt 0) = a.first.finish ∧
    (linePiece 0 l.seed).map l.f = a.first.rev ∧
    (linePiece l.seed l.other).map l.f = a.first

/-- M sends the opening to infinity. Its inverse adds 2π to
the derivative argument beyond q₀. -/
def q (l : ArmSlit) := -l.opening⁻¹
def M (l : ArmSlit) (x : ℝ) := l.q - (x-l.opening)⁻¹
def invM (l : ArmSlit) := translate l.opening ∘ exchange ∘ translate (-l.q)
def chart (l : ArmSlit) := l.f ∘ l.invM

def realAt (l : ArmSlit) (t : ℝ) := (value (l.chart (realPt t))).re

def actual (l : ArmSlit) (a : ArmInput) :=
  let g := coordField hWin (localCoord l.f) l.arg (chi a.k) (shift a.h (π/2*chi a.k))
  coordField hWin (localCoord l.invM) (fun z => -2*((l.q : ℂ)-z).arg) (chi a.k) g

def switches (l : ArmSlit) (a : ArmInput) :=
  let j := fun x : ℝ => Classical.epsilon fun r : ℝ => (r < 0 ∨ l.other < r) ∧
    l.f (realPt r) = realPt x
  {0,l.M l.seed,l.M l.other,l.q} ∪
    ((a.w.breaks.erase 0).image fun x => l.M (j x))

/-- Outward cumulatives A, the two slit values, C, and T from
the proof of 43.3. s is read on the genuine physical interval. -/
def cum (l : ArmSlit) (a : ArmInput) (t : ℝ) :=
  let s := a.w.cum (if l.q < t then .left else .right) |l.realAt t|
  if t < 0 then -2+a.k*(2+s)/4 else
    if t < l.M l.seed then 0 else
    if t < l.M l.other then 2-a.k else
    if t < l.q then -a.k*(2+s)/4 else a.k-4+a.k*s/4

def steps (l : ArmSlit) (a : ArmInput) : Steps :=
  ⟨fun t => (if t < 0 then -1 else 1)*(1+l.cum a t)*lam a.k, l.switches a⟩

def word (l : ArmSlit) (a : ArmInput) := (l.steps a).word a.k 0 0

def stage (l : ArmSlit) (a : ArmInput) :=
  sampleStage (a.k,l.word a,l.actual a)

def matchTimes (l : ArmSlit) (a : ArmInput) :=
  let y := l.stage a
  {t : ℝ≥0 | (t : ℝ≥0∞) ≤ y.life ∧ y.η t ∈ Complex.ofReal '' Ici l.q}

def hit (l : ArmSlit) (a : ArmInput) := sInf (l.matchTimes a)

def second (l : ArmSlit) (a : ArmInput) := RootData.stopped (l.stage a) (l.hit a)

def tail (l : ArmSlit) (a : ArmInput) := (l.second a).path.map l.chart

end ArmSlit

end IGBlueprint
