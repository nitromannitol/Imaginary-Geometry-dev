import IGBlueprint.Lib.Stm30_4
import IGBlueprint.SurveyKernels
import IGBlueprint.Lib.N30_4FinTop2
import IGBlueprint.Lib.N30_4FinJoi
import IGBlueprint.Lib.N30_4FinCur
import IGBlueprint.Lib.N30_4FinOwR
import IGBlueprint.Lib.N30_4FinOwM
import IGBlueprint.Lib.N30_4FinSMe
import IGBlueprint.Lib.N30_4FinOwP
import IGBlueprint.Lib.N30_4FinOwG

/-!
# Node 30.4

`n30_4_of`: the frozen node from the step `OwnGraph` (at an own stop the ray goes on as a cap graph modulo the period).
`n30_4`: the frozen node, without hypotheses.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N30_4Fin
open IGBlueprint

/-- One survey: node 30.4 from the graph step for this survey. -/
theorem survey_of {n m : ℕ} {Ω : Type} [MeasurableSpace Ω] {d : Survey n} (hG : OwnGraph d) (P : Measure Ω)
    (r : SurveyRun d m Ω) (hr : r.legal P) (hc : r.compact P) :
    (∃ M, r.marked P M ∧ r.prescriptions P M ∧ r.mixture P M ∧ (r.geometric P → r.compactLaw P M)) ∧
      (d.ordinary → r.resumes P) :=
  n30_4_of_two N30_4FinJoi.oneMoreJoin
    (fun _ => N30_4FinCur.currentStarts_of (startsMeas d.p) (ownStops_of (N30_4FinOwR.ownRight d) (ownReads d) hG)) hr hc

/-- **Node 30.4 from `OwnGraph`.** -/
theorem n30_4_of (hG : ∀ {n : ℕ} (d : Survey n), OwnGraph d) : IGBlueprint.Lib.Stm.n30_4 :=
  fun {_ _ _} _ {d} P r hr hc => survey_of (hG d) P r hr hc

/-- **Node 30.4.** -/
theorem n30_4 : IGBlueprint.Lib.Stm.n30_4 :=
  n30_4_of fun d => ownGraph_of (N30_4FinOwG.planeCont d.p)

end IGBlueprint.Lib.N30_4Fin
