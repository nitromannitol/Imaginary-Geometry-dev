import IGBlueprint.SurveyKernels

/-! The statement of node 30.5 as a proposition, for the files which the file of that node imports. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.Stm

/-- The statement of node 30.5. -/
abbrev n30_5 : Prop :=
  ∀ {n m : ℕ} {Ω : Type} [MeasurableSpace Ω]
    {d : Survey n} (P : Measure Ω) (r : SurveyRun d m Ω) (hr : r.legal P) (he : r.escapes P),
    r.terminal P

end IGBlueprint.Lib.Stm
