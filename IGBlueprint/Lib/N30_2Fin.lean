import IGBlueprint.Lib.N30_2FinClose
import IGBlueprint.Lib.N30_2FinC1

/-!
# Node 30.2: the marked law without the field germ

All steps are proved; 30.1 is used through the sealed node 28.2.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set

namespace IGBlueprint.Lib.N30_2Fin

open IGBlueprint

/-- **Node 30.2**, the frozen statement, without hypotheses. -/
theorem n30_2_of {n m : ℕ} {Ω : Type} [MeasurableSpace Ω] {d : Survey n} (P : Measure Ω) (r : SurveyRun d m Ω)
    (hr : r.legal P) (hc : r.compact P) : (∃ M, r.marked P M) ∧ r.commonSeed P :=
  n30_2_of_planeMean N30_2FinC1.plane_mean P r hr hc

end IGBlueprint.Lib.N30_2Fin
