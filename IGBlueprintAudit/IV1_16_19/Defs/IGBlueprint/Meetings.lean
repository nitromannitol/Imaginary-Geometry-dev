import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Traversals

/-! Copies from `IGBlueprint/Meetings.lean`: the declarations which the statement uses. -/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

def PairLift (U : Set ℂ) (f : ℂ → ℂ) (L : ℂ → ℂ → ℝ) :=
  ContinuousOn (Function.uncurry L) {z | z.1 ∈ U ∧ z.2 ∈ U ∧ z.1 ≠ z.2} ∧
  ∀ z ∈ U, ∀ w ∈ U, z ≠ w →
    ArgOf (L z w) ((f w - f z)/(w-z)) ∧ L z w = L w z

end IGBlueprint

end

end
