import IGBlueprint.Lib.N30_2FinEnd
import IGBlueprint.Lib.N30_1Proof
import IGBlueprint.S28Returns

/-!
# Node 30.2 from the regularity of conditional means in the plane

30.1 is `N30_1Proof.n30_1_of_n28_2` at the sealed node 28.2. The one hypothesis left is `PlaneMean` (step C1).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set

namespace IGBlueprint.Lib.N30_2Fin

open IGBlueprint

/-- **Node 30.2**, the frozen statement, from `PlaneMean`. -/
theorem n30_2_of_planeMean (hPM : PlaneMean) {n m : ℕ} {Ω : Type} [MeasurableSpace Ω] {d : Survey n}
    (P : Measure Ω) (r : SurveyRun d m Ω) (hr : r.legal P) (hc : r.compact P) :
    (∃ M, r.marked P M) ∧ r.commonSeed P :=
  n30_2_of_mean (N30_1Proof.n30_1_of_n28_2 IGBlueprint.n28_2) hPM P r hr hc

end IGBlueprint.Lib.N30_2Fin
