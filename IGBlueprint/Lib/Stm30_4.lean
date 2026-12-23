import IGBlueprint.SurveyKernels

/-! The statement of node 30.4 as a proposition, for the files which the file of that node imports. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.Stm

/-- The statement of node 30.4. -/
abbrev n30_4 : Prop :=
  ∀ {n m : ℕ} {Ω : Type} [MeasurableSpace Ω]
    {d : Survey n} (P : Measure Ω) (r : SurveyRun d m Ω) (hr : r.legal P) (hc : r.compact P),
    (∃ M, r.marked P M ∧ r.prescriptions P M ∧ r.mixture P M ∧
      (r.geometric P → r.compactLaw P M)) ∧
    (d.ordinary → r.resumes P)

end IGBlueprint.Lib.Stm
