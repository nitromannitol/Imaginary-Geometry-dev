import IGBlueprint.Lib.InteriorArcs
import IGBlueprint.Lib.PrintedP17End
import IGBlueprint.Lib.PrintedP17InteriorMeets

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology InteractingSLE

/-! Premises 1 and 4 of the end of Theorem 1.7. -/

namespace IGBlueprint.PrintedIV.Domain

open IGBlueprint IGBlueprint.PrintedIV

theorem interiorArcs : InteriorArcs := IGBlueprint.Lib.interior_arcs

theorem interiorEveryPoint : InteriorEveryPoint := by
  intro b k Ω _ P z θ h γ hS
  filter_upwards [IGBlueprint.Lib.same_field_arcs b k P z θ h γ hS,
    interior_meets b k Ω P z θ h γ hS] with x ha hm
  exact ⟨ha, hm⟩

end IGBlueprint.PrintedIV.Domain
