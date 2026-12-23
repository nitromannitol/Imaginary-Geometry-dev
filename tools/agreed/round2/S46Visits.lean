import IGBlueprint.S46VisitsData

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

/-- 46.2. Accumulated spherical area, all successful marks up to
the visit and the open exterior period field. No failures disclosed. -/
theorem n46_2 {Ω : Type} [MeasurableSpace Ω] (K : ℝ) (p : Seed)
    (P : Measure Ω) (d : ConeVisits p Ω) (hp : p.sector K)
    (ha : d.admissible P) (ht : d.tested P) :
    (∀ᵐ x ∂P, (d.path x).areaRegular) ∧ ∀ i, d.freshDomain P i := by
  sorry

end IGBlueprint
