import IGBlueprint.S31NetsData
import IGBlueprint.S30Observation

/-! The statement of node 31.2 as a proposition, for the files which the file of that node imports. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.Stm

/-- The statement of node 31.2. -/
abbrev n31_2 : Prop :=
  (∀ (U : Window) m k, properMean U m → flowing k →
      ∀ z ∈ points U, ∀ θ : ℝ,
        ∀ᵐ x ∂maximal (.flow k 0 0) (around U z) (fun w => m (w+z) + θ*chi k),
          Ray.escapes U z x.1) ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {n l : ℕ} {d : Survey n} (P : Measure Ω)
      (r : SurveyRun d l Ω), d.b.U ≠ ⊤ → d.ordinary → r.legal P → r.terminal P

end IGBlueprint.Lib.Stm
