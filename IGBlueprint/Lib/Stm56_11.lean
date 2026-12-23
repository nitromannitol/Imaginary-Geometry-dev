import IGBlueprint.S56ExamplesData
import IGBlueprint.S05

/-! The statement of node 56.11 as a proposition, for the files which the file of that node imports. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.Stm

/-- The statement of node 56.11. -/
abbrev n56_11 : Prop :=
  ∀ (μ w : ℝ),
    (∀ q ρ : ℝ, ordinary q → avoid q ≤ ρ → ∀ v ∈ Icc 0 fullTurn,
      ∀ᵐ a ∂OneRadial q ρ μ w v,
        a.openGap ∧ a.path.Simple ∧ a.path.openTrace ⊆ disc) ∧
    ∀ v, sidedStart v → ∀ᵐ a ∂OneRadial 6 2 μ w v,
      a.openGap ∧ dimH (a.path.finiteTrace ∩ a.original) = ENNReal.ofReal (2/3) ∧
      (a.path.exactLevel (D \ {0}) 2).Nonempty

end IGBlueprint.Lib.Stm
