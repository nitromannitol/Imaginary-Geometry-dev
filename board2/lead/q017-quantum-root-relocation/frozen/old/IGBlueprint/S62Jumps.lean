import IGBlueprint.S61Compare

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! Western = left and eastern = right in the physical landing
chart. Work with real angle heights, before any recentering to
make one of the two possible launches. -/

def Word.returnRange (w : Word) (K : ℝ) :=
  w.legal ∧ ∀ s t, 0 ≤ t → w.cum s t ∈ Ioo (crit K) (avoid K)

def StepConstant (c : ℝ) : Steps := ⟨fun _ => c,∅⟩

def arriveHeight (k : ℝ) (n : ℤ) (s : Side) :=
  s.select (lam k-period k) (-lam k) + n * period k

def genuineJump (k c : ℝ) (n : ℤ) (s : Side) :=
  s.sign*(c-arriveHeight k n s)

def jumpWindow (k c : ℝ) (n : ℤ) :=
  ∀ s, genuineJump k c n s ∈ Ioo (-period k/2) (2*lam k-period k/2)

structure Arrival where
  k : ℝ
  θ : ℝ
  b : Steps
  z : ℂ
  h : HField

namespace Arrival

def ray (a : Arrival) := halfRay a.k a.θ a.b a.z a.h
def stem (a : Arrival) := halfPath a.k a.θ a.b a.z a.h
def x (a : Arrival) := (value a.stem.finish).re
def angleField (a : Arrival) := shift a.h (a.θ*chi a.k)
def angleData (a : Arrival) := a.b.withHeight (a.θ*chi a.k)
def c (a : Arrival) := a.angleData.value a.x

def landed (a : Arrival) :=
  Ray.closedAt hWin a.z a.ray a.stem ∧ a.stem.openTrace ⊆ half ∧
    a.stem.finish = realPt a.x

def regularHit (a : Arrival) := a.landed ∧ a.x ∉ a.b.changes

def unzipped (a : Arrival) := a.stem.hydroField a.k a.angleField

def atCorners (a : Arrival) (l r : ℝ) :=
  let F := a.stem.hydroChart
  l < r ∧ a.stem.halfCut.hydro 1 (a.stem.halfCut.cap 1) F ∧
    {v : ℝ | F (realPt v) = realPt a.x} = {l,r} ∧
    BijOn (fun v => (value (F (realPt v))).re) (Iio l) (Iio a.x) ∧
    BijOn (fun v => (value (F (realPt v))).re) (Ioi r) (Ioi a.x)

def corners (a : Arrival) :=
  Classical.epsilon fun p : ℝ × ℝ => a.atCorners p.1 p.2

def port (a : Arrival) (s : Side) := s.select a.corners.1 a.corners.2

def marked (a : Arrival) (n : ℤ) :=
  a.regularHit ∧ a.atCorners a.corners.1 a.corners.2 ∧
    ∃ ε > 0, ε < a.corners.2 - a.corners.1 ∧
    ∀ s : Side, let y := a.port s
                boundaryValue a.unzipped {t | s.sign*(t-y) ∈ Ioo 0 ε} a.c ∧
                boundaryValue a.unzipped {t | s.sign*(y-t) ∈ Ioo 0 ε} (arriveHeight a.k n s)

def index (a : Arrival) := Classical.epsilon a.marked

def jump (a : Arrival) := genuineJump a.k a.c a.index
def jumps (a : Arrival) := (a.jump .left,a.jump .right)

def cornerShift (a : Arrival) (s : Side) :=
  -s.sign*lam a.k - arriveHeight a.k a.index s

def forwardWeight (a : Arrival) (s : Side) :=
  s.sign*(a.c+a.cornerShift s)/lam a.k-1

def jumpLaw (a : Arrival) :=
  a.marked a.index ∧ (∀ n, a.marked n → n = a.index) ∧
    jumpWindow a.k a.c a.index ∧ a.jump .left + a.jump .right = 2*lam a.k-period a.k ∧
    ∀ s, a.forwardWeight s = a.jump s/lam a.k-2

end Arrival

/-- 62.1. The hypotheses of the first assertion constrain the
radial profile. The calculation for an ordinary incoming passage
only requires a regular finite landing. -/
theorem n62_1 (K : ℝ) (hK : narrow K) :
    let k := dual K
    (∀ w : Word, w.returnRange K → ∀ u ∈ H, ∀ᵐ g ∂w.field K,
      circleNull ((radialPath K w u g).trace ∩ unitCircle)) ∧
    ∀ b : Steps, b.valid → ∀ z ∈ H, ∀ θ : ℝ, ∀ᵐ h ∂b.law,
      let a : Arrival := ⟨k,θ,b,z,h⟩
      a.regularHit → a.jumpLaw := by
  sorry

/-- 62.2. The interval and landing integer are fixed before
sampling. No conditioning on landing at an individual point. -/
theorem n62_2 (k θ : ℝ) (z : ℂ) (b : Steps) (hk : k ∈ Ioo 2 4)
    (hz : z ∈ H) (hb : b.valid) :
    let A := fun h => (⟨k,θ,b,z,h⟩ : Arrival)
    (b.level → ∀ᵐ h ∂b.law, (A h).landed) ∧
    ∀ (l r c : ℝ) (n : ℤ), l < r → Disjoint (Ioo l r) (b.changes : Set ℝ) →
      (∀ x ∈ Ioo l r, b.value x + θ*chi k = c) → jumpWindow k c n →
      0 < b.law {h | (A h).x ∈ Ioo l r ∧ (A h).marked n} := by
  sorry

end IGBlueprint
