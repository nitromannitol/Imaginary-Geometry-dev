import IGBlueprint.OccupiedStrip
import IGBlueprint.Lib.N46_1Final

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- 46.1. Conditional law in the single occupied strip and a
first-contact description at every prescribed physical label. All
its deck lifts are tested before a visit is selected. -/
theorem n46_1 (K : ℝ) (p : Seed) (hK : 8 ≤ K) (hp : p.sector K) :
    let P := wpField p.r
    let F := sectorField p
    let Z := sectorWalls p ∘ F
    (∀ᵐ h ∂P, sectorShape K p (Z h)) ∧
    Conditional P Z F (highChordKernel K p) ∧
    ∀ z : ℂ, z ≠ 0 →
      (∀ u : ℂ, Complex.exp u = z → stripFromPair K p u) ∧
      ∀ᵐ h ∂P, pt z ∈ (highProjection K p h.rep).trace →
        ∃! j : ℤ, stripInside p (deck j z.log) h.rep := by
  exact IGBlueprint.Lib.N46_1.n46_1_of_nodes K p hK hp @n19_2 @n29_12 @n27_3 @n27_5 @n43_2 @n43_4 @n44_3 @n40_4

end IGBlueprint
