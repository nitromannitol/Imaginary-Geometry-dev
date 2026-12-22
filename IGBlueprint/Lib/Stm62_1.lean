import IGBlueprint.S62JumpsData

/-! The statement of node 62.1 as a proposition, for the files which the file of that node imports. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.Stm

/-- The statement of node 62.1. -/
abbrev n62_1 : Prop :=
  ∀ (K : ℝ) (hK : narrow K),
    let k := dual K
    (∀ w : Word, w.returnRange K → ∀ u ∈ H, ∀ᵐ g ∂w.field K,
      circleNull ((radialPath K w u g).trace ∩ unitCircle)) ∧
    ∀ b : Steps, b.valid → ∀ z ∈ H, ∀ θ : ℝ, ∀ᵐ h ∂b.law,
      let a : Arrival := ⟨k,θ,b,z,h⟩
      a.regularHit → a.jumpLaw

end IGBlueprint.Lib.Stm
