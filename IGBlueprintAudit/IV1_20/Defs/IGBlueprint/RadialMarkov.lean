import IGBlueprintAudit.IV1_20.Defs.IGBlueprint.Radial

/-! Copies from `IGBlueprint/RadialMarkov.lean`: the declarations which the statement uses. -/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

/-- Law-free equation driven by a fixed Brownian sample in the
force-minus-driver sign. Includes both non-sticky endpoint conditions. -/
def GapEq (q ρ μ : ℝ) (B X : Angle) :=
  Continuous X ∧ X 0 ∈ Icc 0 (2*π) ∧
  ∀ t, X t ∈ Icc 0 (2*π) ∧ noCollisionTime X t ∧
    X t = X 0 + Real.sqrt q * B t - q*μ*t + (ρ+2)/2 * cotInt X t

def gapDensity (q ρ μ x : ℝ) :=
  Real.exp (-2*μ*x) * Real.sin (x/2) ^ (2*(ρ+2)/q)

def gapLaw (q ρ μ : ℝ) :=
  normalize (weight (volume.restrict (Ioo 0 (2*π))) (gapDensity q ρ μ))

end IGBlueprint

end

end
