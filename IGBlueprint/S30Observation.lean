import IGBlueprint.SurveyKernels
import IGBlueprint.Lib.N30_4Fin
import IGBlueprint.Lib.N30_5Fin

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
variable {n m : ℕ} {Ω : Type} [MeasurableSpace Ω]
    {d : Survey n} (P : Measure Ω) (r : SurveyRun d m Ω)

/-- 30.4. Only the ordinary case asserts continuation. In the
conical case a common positive source gives one component, hence
one absolute integer in a proper domain and none left in the plane. -/
theorem n30_4 (hr : r.legal P) (hc : r.compact P) :
    (∃ M, r.marked P M ∧ r.prescriptions P M ∧ r.mixture P M ∧
      (r.geometric P → r.compactLaw P M)) ∧
    (d.ordinary → r.resumes P) := by
  exact Lib.N30_4Fin.n30_4 P r hr hc

/-- 30.5. Requests after completed rays are allowed. The compact
escape hypothesis in a proper domain concerns the completed labels. -/
theorem n30_5 (hr : r.legal P) (he : r.escapes P) : r.terminal P := by
  exact Lib.N30_5Fin.n30_5 P r hr he

end IGBlueprint
