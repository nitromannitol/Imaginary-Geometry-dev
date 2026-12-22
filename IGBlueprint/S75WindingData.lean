import IGBlueprint.S74ReversalData

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
def PlaneRay.physicalArg (e : PlaneRay) (θ : ℝ → ℝ) :=
  Continuous θ ∧ ∀ t, e.η t ≠ 0 ∧ cis (θ t) = e.η t / (‖e.η t‖ : ℂ)

def PlaneRay.reciprocalCorrection (e : PlaneRay) (t : ℝ) :=
  let f := localCoord (e.inv t)
  let log := logAt D (fun z => if z = 0 then 1 else z * f z / Real.exp t) 0 0
  (limUnder (𝓝[D] (cis (-(e.U t)))) log).im

def negativeAngle (e : PlaneRay) (θ : ℝ → ℝ) :=
  e.physicalArg (-θ)

/-- The reciprocal driver is the negative of PlaneRay.U.
Its force-minus-driver gap is the complementary angular gap. -/
def PlaneRay.reciprocalU (e : PlaneRay) (t : ℝ) := -e.U t
def PlaneRay.reciprocalGap (e : PlaneRay) (t : ℝ) := fullTurn-e.X t
def PlaneRay.reciprocalCenter (e : PlaneRay) (ρ t : ℝ) :=
  e.reciprocalU t + ρ*e.reciprocalGap t/(ρ+2)

end IGBlueprint
