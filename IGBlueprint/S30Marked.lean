import IGBlueprint.S30MarkedData
import IGBlueprint.Capacity
import IGBlueprint.Lib.N30_2Fin

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
variable {n m : ℕ} {Ω : Type} [MeasurableSpace Ω]

namespace SurveyRun

variable {d : Survey n} (r : SurveyRun d m Ω)

end SurveyRun

/-- 30.2. Only the marked record remains in the Gaussian kernel.
The relative integer for two positive observations from the same
seed is measured even on the geometric record of those two alone. -/
theorem n30_2 {d : Survey n} (P : Measure Ω) (r : SurveyRun d m Ω)
    (hr : r.legal P) (hc : r.compact P) :
    (∃ M, r.marked P M) ∧ r.commonSeed P := by
  exact Lib.N30_2Fin.n30_2_of P r hr hc

end IGBlueprint
