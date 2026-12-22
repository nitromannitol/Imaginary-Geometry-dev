import IGBlueprint.S41CollisionData
import IGBlueprint.Inward
import IGBlueprint.Lib.N41_1Fin

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

/-- 41.1. This uses the signed disk convention of (two banks).
The final display includes the derivative of exp in the physical,
unsigned logarithmic field. The periodic regular term cancels. -/
theorem n41_1 (p : Seed) (hp : p.colliding) :
    p.ρ ∈ Ico (crit p.q) (avoid p.q) ∧
    (∀ s n, RecordStop p.rayLaw PlaneRay.past (fun e => e.firstCollision s n)) ∧
    ExteriorRestart p (entrance p) ∧
    (∀ᵐ x ∂entrance p, ∀ s, x.1.lateCollisions p s) ∧
    ∀ z, p.logOffset (deck 1 z) = p.logOffset z - p.r := by
  exact Lib.N41_1Fin.n41_1 p hp

end IGBlueprint
