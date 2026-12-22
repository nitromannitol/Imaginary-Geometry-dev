import IGBlueprint.S30LatticeData
import IGBlueprint.Capacities

/-! The statement of node 30.3 as a proposition, for the files which the file of that node imports. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.Stm

/-- The statement of node 30.3. -/
abbrev n30_3 : Prop :=
  ∀ {n m : ℕ} {Ω : Type} [MeasurableSpace Ω] {d : Survey n} (P : Measure Ω) (r : SurveyRun d m Ω) (hf : d.samples P r.h r.γ)
    (ho : d.ordinary) (ha : r.geometric P) (hc : r.compact P)
    (hp : ∀ᵐ x ∂P, x ∈ r.positive) (hr : r.relativeKnown P),
    (∃ M, r.marked P M ∧ r.compactLaw P M) ∧
    ∀ g : Advances r, g.beforeJoin P → g.limitLaw P

end IGBlueprint.Lib.Stm
