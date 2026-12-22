import IGBlueprint.OutwardAssertions
import IGBlueprint.Lib.N42_1Strict

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

/-- 42.1. The last test may be the final stop or a hold forever.
Arbitrary earlier own cuts are included by using their stopping rule
as the final test. No limit on the number of automatic advances. -/
theorem n42_1 (k : ℝ) (b : Steps) (u : BoundaryPlan)
    (hk : flowing k) (hb : b.valid) (hu : u.valid) (ha : b.permits k u) :
    Sampler sampleStage ∧ (∀ᵐ h ∂b.law, Outward.works k b u h) ∧
    Outward.cutLaw k b (Outward.result k b u) ∧
    ∀ n, Outward.cutLaw k b (fun h => Outward.atStage k b u h n) := by
  exact Lib.N42_1Strict.n42_1_strict k b u hk hb hu ha

end IGBlueprint
