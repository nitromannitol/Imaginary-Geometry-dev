import IGBlueprint.S34InwardData
import IGBlueprint.Inward
import IGBlueprint.S33Visits

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
variable {p : Seed} {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]

namespace InwardSurvey
variable (d : InwardSurvey p Ω Y)

end InwardSurvey

/-- 34.2. Here K = p.q, A = p.a, r = (ρ+2)λ' = p.r. The
extra P in the disk constant is lost in the exterior pullback. -/
theorem n34_2 (P : Measure Ω) (hp : p.good) (hK : 4 < p.q) (hr : p.P/2 ≤ p.r)
    (d : InwardSurvey p Ω Y) (hd : d.valid P) (ht : d.tests P) :
    d.restarts P ∧ ∃ X : Ω → PlaneRay,
      HasLawOn P (fun x => (X x, invertedField p (d.h x))) (entrance p) ∧
      ∀ᵐ x ∂P, (d.e x).inverts (X x) := by
  sorry

end IGBlueprint
