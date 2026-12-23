import IGBlueprint.S56OrdinaryData

/-! The statement of node 56.6 as a proposition, for the files which the file of that node imports. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.Stm

/-- The statement of node 56.6. -/
abbrev n56_6 : Prop :=
  ∀ (k ρ μ : ℝ) (hk : flowing k) (hr : -2 < ρ),
    let r := (ρ+2)*lam k
    let M := sourceMax k r
    (∀ᵐ a ∂wpLaw k ρ μ, planeLevels k r a) ∧
    (∀ w, ∀ v ∈ Icc 0 fullTurn, ∀ᵐ a ∂OneRadial k ρ (-μ) w v, diskMultiplicity a M) ∧
    ordinaryCircle k ρ (-μ) M

end IGBlueprint.Lib.Stm
