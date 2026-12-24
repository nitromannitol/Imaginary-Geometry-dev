import IGBlueprint.Geometry
import IGBlueprint.PlaneGrowth

/-!
# Node 77.4: the words of the chart of the annulus between two filled stubs
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N77_4FinTip

def innerFill (A : Curve) : Region := (connectedComponentIn A.traceᶜ pole)ᶜ
def outerFill (D : Curve) : Region := (connectedComponentIn D.traceᶜ (pt 0))ᶜ

def openStrip (m : ℝ) : Set ℂ := {z | z.re ∈ Ioo 0 m}
def closedStrip (m : ℝ) : Set ℂ := {z | z.re ∈ Icc 0 m}

noncomputable def period : ℂ := (fullTurn : ℂ) * Complex.I

/-- A conformal chart (ribbon charts must be conformal). `turn` fixes the direction of the angle. The name
`StripChart` is taken in Geometry.lean. -/
structure StubChart (A D : Curve) (m : ℝ) (φ : ℂ → Sph) : Prop where
  pos : 0 < m
  cont : ContinuousOn φ (closedStrip m)
  periodic : ∀ z, φ (z + period) = φ z
  onto : φ '' openStrip m = (innerFill A ∪ outerFill D)ᶜ
  deck : ∀ z ∈ openStrip m, ∀ w ∈ openStrip m, φ z = φ w → ∃ k : ℤ, w = z + (k : ℂ) * period
  left : φ '' {z | z.re = 0} = frontier (innerFill A)
  right : φ '' {z | z.re = m} = frontier (outerFill D)
  light : ∀ p, IsTotallyDisconnected (closedStrip m ∩ φ ⁻¹' {p})
  holo : ∀ z ∈ openStrip m, DifferentiableAt ℂ (fun w => value (φ w)) z
  turn : ∃ Θ : ℂ → ℝ, ContinuousOn Θ (openStrip m) ∧
    (∀ z ∈ openStrip m, Θ (z + period) = Θ z + fullTurn) ∧
    (∀ z ∈ openStrip m, ∀ v : ℂ, φ z = pt v → (‖v‖ : ℂ) * Complex.exp (Θ z * Complex.I) = v)

end IGBlueprint.Lib.N77_4FinTip
