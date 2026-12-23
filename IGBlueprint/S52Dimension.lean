import IGBlueprint.S52DimensionData
import IGBlueprint.Lib.N52_1FinHeiTop

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- 52.1. Heights are minus the passage offsets. The deck
indices may select two translates of a single physical ray.
Taking both open sets equal to univ gives the global assertion. -/
theorem n52_1 {Ω : Type} [MeasurableSpace Ω] (p : Seed) (P : Measure Ω)
    (θ : Fin 2 → ℝ) (h : Ω → PlaneField) (γ : Ω → Fin 2 → Ray)
    (hp : p.good) (hk : p.q < 4) (hg : conicPair p P θ h γ) :
    ∀ᵐ x ∂P, ∀ i j : ℤ, θ 0*p.σ+i*p.r < θ 1*p.σ+j*p.r →
      dimensionLaw p.q (sheets p (θ 0) (γ x 0) i) (sheets p (θ 1) (γ x 1) j) := by
  exact Lib.N52_1Fin.n52_1 p P θ h γ hp hk hg

end IGBlueprint
