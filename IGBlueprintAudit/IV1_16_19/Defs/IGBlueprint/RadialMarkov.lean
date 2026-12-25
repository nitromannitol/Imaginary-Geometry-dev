import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Radial

/-! Copies from `IGBlueprint/RadialMarkov.lean`: the declarations which the statement uses. -/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- A finite stopping time for the completed natural filtration. H is
the type of the entire retained history at a deterministic time. -/
def RecordStop {Ω H ι : Type} [MeasurableSpace Ω] [MeasurableSpace H]
    [MeasurableSpace ι] [LE ι] (P : Measure Ω) (past : Ω → ι → H) (τ : Ω → ι) :=
  AEMeasurable τ P ∧ ∀ t, Known P (observed (fun ω => past ω t)) {ω | τ ω ≤ t}

def Radial.record (r : Radial) (a : CircleWord) (t : ℝ≥0) :=
  (t,r.past t,r.atCut a t)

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
