import IGBlueprint.Lib.Stm30_1
import IGBlueprint.Lib.N30_2FinRO
import IGBlueprint.Lib.N30_2FinA1
import IGBlueprint.Lib.N30_2FinA2
import IGBlueprint.Lib.N30_2FinB1All
import IGBlueprint.Lib.N30_2FinB2
import IGBlueprint.Lib.N30_2FinC2
import IGBlueprint.Lib.N30_2FinD
import IGBlueprint.Lib.N30_2FinE
import IGBlueprint.Lib.N30_2FinF
import IGBlueprint.Lib.N30_2FinG
import IGBlueprint.Lib.N30_2FinJ

/-!
# Node 30.2 from the frozen 30.1 and the regularity of conditional means in the plane
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set

namespace IGBlueprint.Lib.N30_2Fin

open IGBlueprint

theorem one_request {n : ℕ} (d : Survey n) : OneRequest d := by
  by_cases h : d.b.U = ⊤
  · exact N30_2FinB2.one_request_plane d h
  · exact N30_2FinB1.one_request_proper d h

/-- **Node 30.2** from the frozen 30.1 and `PlaneMean` (step C1). -/
theorem n30_2_of_mean (h30_1 : IGBlueprint.Lib.Stm.n30_1) (hPM : PlaneMean) {n m : ℕ} {Ω : Type}
    [MeasurableSpace Ω] {d : Survey n} (P : Measure Ω) (r : SurveyRun d m Ω) (hr : r.legal P) (hc : r.compact P) :
    (∃ M, r.marked P M) ∧ r.commonSeed P :=
  n30_2_of_steps (one_request d) (N30_2FinA1.canonical d m) (N30_2FinA2.pull_back hr.1.1 hr.1.2.2.2.1)
    (N30_2FinJ.marked_of d m) (N30_2FinF.common_seed_of d m) (N30_2FinG.geomAll d m)
    (readOff_of (one_request d) (N30_2FinE.observed_thin d) N30_2FinD.seeds_removable h30_1 hPM
      N30_2FinC2.plane_unique) P r hr hc

end IGBlueprint.Lib.N30_2Fin
