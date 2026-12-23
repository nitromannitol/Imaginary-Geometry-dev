import IGBlueprint.S30LatticeData
import IGBlueprint.Capacities
import IGBlueprint.Lib.N30_3FinClosed

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
variable {n m : ℕ} {Ω : Type} [MeasurableSpace Ω] {d : Survey n}

namespace Advances

variable {r : SurveyRun d m Ω} (g : Advances r)

end Advances

/-- 30.3. The law at a limit is on an entire coset, tested relative
to the realized vector. This includes its positive mass at every
translate in the language of finite-energy displacements. -/
theorem n30_3 (P : Measure Ω) (r : SurveyRun d m Ω) (hf : d.samples P r.h r.γ)
    (ho : d.ordinary) (ha : r.geometric P) (hc : r.compact P)
    (hp : ∀ᵐ x ∂P, x ∈ r.positive) (hr : r.relativeKnown P) :
    (∃ M, r.marked P M ∧ r.compactLaw P M) ∧
    ∀ g : Advances r, g.beforeJoin P → g.limitLaw P := by
  exact Lib.N30_3Fin.n30_3 P r hf ho ha hc hp hr

end IGBlueprint
