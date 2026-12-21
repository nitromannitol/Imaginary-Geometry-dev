import IGBlueprint.Profiles
import IGBlueprint.Couplings

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

/-! §9. The strip Cameron–Martin identity in physical wall order. -/

def Vstrip : Window := win {z : ℂ | |z.re| < 1}

def fromH (z : ℂ) := 2 * Complex.I / (π : ℂ) * Complex.log (-Complex.I * z)

def verticalMean (a b : ℝ) (z : ℂ) := (-a)*(1-z.re)/2 + b*(1+z.re)/2

def stripWeight (k a : ℝ) := a / lam k - 2 + k/4

/-- An H¹₀ solution of −Δφ/(2π) = f by the Dirichlet isometry.
This specifies the full distribution and works in unbounded domains. -/
def greenPotential {U : Window} (f : Test U) : Fld U :=
  Classical.epsilon fun φ : Fld U => ∀ g : Test U, φ g = greenCov (points U) f g

def shiftedUp (k a b : ℝ) (f : Test Vstrip) : Measure Curve :=
  let w := Word.adjacent (stripWeight k a) (stripWeight k b)
  (gffLaw Vstrip (verticalMean a b)).map fun h =>
    graphPath k w (coordField hWin fromH (fun z => π/2 - z.arg) (chi k) (h + greenPotential f))

/-- Downward coordinates are −z. Retain the physical source, then orient
the path upward again. -/
def shiftedDown (k a b : ℝ) (f : Test Vstrip) : Measure Curve :=
  let w := Word.adjacent (stripWeight k b) (stripWeight k a)
  (gffLaw Vstrip (fun z => -verticalMean a b z)).map fun h =>
    changeEnds (graphPath k w (coordField hWin (fun z => -fromH z)
      (fun z => π/2 - z.arg) (chi k) (h + greenPotential f)))

def stripSide (c : Curve) (s : Side) : Set ℂ :=
  {z ∈ points Vstrip | stripToH z ∈ points (incident c s.sign).dom}

/-- Bounded harmonic interpolant between ±2λ' at the incident bank and
−2a or +2b on the genuine wall. In a half-plane its wall harmonic
measure is arg/π on the left and 1 − arg/π on the right. -/
def differenceOnSide (k a b : ℝ) (c : Curve) (s : Side) (z : ℂ) : ℝ :=
  let p := incident c s.sign
  let ξ := value (InverseOn p.chart half (pt (stripToH z)))
  let d := ξ.arg / π
  let m := s.select d (1-d)
  2 * s.sign * (lp k + (s.select a b - lp k)*m)

def fieldDifference (k a b : ℝ) (c : Curve) (z : ℂ) : ℝ :=
  if z ∈ stripSide c .left then differenceOnSide k a b c .left z
  else if z ∈ stripSide c .right then differenceOnSide k a b c .right z else 0

def response (k a b : ℝ) (f : Test Vstrip) (c : Curve) : ℝ :=
  Real.exp (against (fun z => fieldDifference k a b c z - 2*verticalMean a b z) f)

/-- 9.5. Exact density, without a free multiplicative constant. -/
theorem n9_5 (k a b : ℝ) (hk : flowing k) (ha : lp k ≤ a) (hb : lp k ≤ b)
    (f : Test Vstrip) :
    IsProbabilityMeasure (shiftedUp k a b f) ∧ IsProbabilityMeasure (shiftedDown k a b f) ∧
    shiftedUp k a b f = weight (shiftedDown k a b f) (response k a b f) := by
  sorry

def assigned {n : ℕ} (f : Fin n → Test Vstrip) (s : Fin n → Side) : Set Curve :=
  {c | ∀ i, tsupport (f i) ⊆ stripSide c (s i)}

def sameConditional {X : Type} [MeasurableSpace X] (μ ν : Measure X) (A : Set X) : Prop :=
  (0 < μ A ↔ 0 < ν A) ∧
  (0 < μ A → normalize (μ.restrict A) = normalize (ν.restrict A))

/-- 9.8. An uncentered exponential fails. Conditioning on the support
assignment cancels the constant on each assignment event. -/
theorem n9_8 (k : ℝ) (hk : flowing k) :
    let a := lp k
    (∃ f : Test Vstrip, f ≠ 0 ∧ (∀ z, 0 ≤ f z) ∧
      tsupport f ⊆ {z | 0 < z.re ∧ z.re < 1/2} ∧
      shiftedUp k a a f ≠ weight (shiftedDown k a a f)
        (fun c => Real.exp (against (fieldDifference k a a c) f))) ∧
    ∀ (n : ℕ) (f : Fin n → Test Vstrip) (s : Fin n → Side),
      sameConditional (shiftedUp k a a (∑ i, f i)) (shiftedDown k a a (∑ i, f i)) (assigned f s) := by
  sorry

end IGBlueprint
