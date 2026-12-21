import IGBlueprint.Updates
import IGBlueprint.S09Tilt

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- Coordinates for the closed Jordan representative, including
the boundary value of the chart at infinity. -/
def cayley (p : Sph) : ℂ :=
  p.elim 1 (fun z => (z-Complex.I)/(z+Complex.I))

def turns (v : ℝ → ℂ) (z : ℂ) (n : ℤ) :=
  ∃ a : ℝ → ℝ, ContinuousOn a unitInterval ∧
    (∀ t ∈ unitInterval, ArgOf (a t) (v t-z)) ∧ a 1 - a 0 = 2*π*n

def onLeft (c : Curve) (z : ℂ) :=
  let loop := c.join (alongRay .left).rev
  turns (cayley ∘ loop.run) (cayley (pt (stripToH z))) 1

def sideStable (c : Curve) :=
  (∀ ε : ℝ, 0 < ε → ∃ y, Middle y ∧ c.fd y < ε) ∧
  ∀ z ∈ points Vstrip, pt (stripToH z) ∉ c.trace →
    ∃ δ : ℝ, 0 < δ ∧ ∀ y, Middle y → c.fd y < δ →
      (onLeft c z ↔ z ∈ stripSide y .left)

abbrev StripCoupling := Curve × Fld Vstrip × Fld Vstrip

def inDirection (q : ℝ) (cf down : Bool) (h : Fld Vstrip) :=
  let f := if down then fun w => -fromH w else fromH
  coordField hWin f (fun z => π/2 - z.arg) (chi q) (if cf then -h else h)

/-- q is the variance, w the common adjacent weight, a the upward
right wall height, and b the left value of the distributional difference. -/
def HasStripCoupling (q w a b : ℝ) (cf : Bool) :=
  ∃ P : Measure StripCoupling, IsProbabilityMeasure P ∧
    GFF P (fun z => z.2.1) (fun z => a*z.re) ∧
    GFF P (fun z => z.2.2) (fun z => -a*z.re) ∧
    PathOf q (.adjacent w w) P (fun z => inDirection q cf false z.2.1) Prod.fst ∧
    PathOf q (.adjacent w w) P (fun z => inDirection q cf true z.2.2) (changeEnds ∘ Prod.fst) ∧
    ∀ᵐ z ∂P, z.2.1 - z.2.2 = regular Vstrip (fun x => if onLeft z.1 x then b else -b)

def SideChance (μ : Measure Curve) (p : ℂ → ℝ) :=
  (∀ᵐ c ∂μ, sideStable c) ∧
    ∀ z ∈ points Vstrip, (∀ᵐ c ∂μ, pt (stripToH z) ∉ c.trace) ∧
      μ.real {c | onLeft c z} = p z

/-- 18.1. Fields in the additive convention, so the counterflow
parameter field in its own oriented strip is the negative. -/
theorem n18_1 (K : ℝ) (hK : narrow K) :
    let k := dual K
    SideChance (adjLaw k (avoid k) (avoid k)) (fun z => (1-z.re)/2) ∧
    SideChance (adjLaw K (crit K) (crit K)) (fun z => 1/2 + (k/4-1/2)*z.re) ∧
    HasStripCoupling k (avoid k) (lp k) (-2*lp k) false ∧
    HasStripCoupling K (crit K) (2*lp k - lam k) (2*lam k) true := by
  sorry

end IGBlueprint
