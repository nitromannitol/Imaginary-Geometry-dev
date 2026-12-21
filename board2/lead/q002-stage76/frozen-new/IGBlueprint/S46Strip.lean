import IGBlueprint.OccupiedStrip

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
  sorry

end IGBlueprint
