import IGBlueprint.Lib.N78_MvcTxt
import IGBlueprint.Lib.N78_MvcNul

/-!
# Node 78.1, `ContSidesStep`: `PathWideStep` with a universally measurable set

`PathWideStep'`: the words of `PathWideStep` with `UMeas A` instead of `MeasurableSet A`. This is what `ContSidesStep` needs, and the natural set of good
pairs, a condition for all points of the plane, is universally measurable.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set

namespace IGBlueprint.Lib.N78_Mvc

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib

/-- The boundary line alone, without a stop, with a universally measurable set of good pairs. -/
def PathWideStep' : Prop :=
  ∀ q : ℝ, flowing q → ∃ A : Set (Word × Curve), UMeas A ∧ (∀ v : Word, v.ready → ∀ᵐ h ∂v.field q, (v, graphPath q v h) ∈ A) ∧
    ∀ v c, v.ready → (v, c) ∈ A → WideGood q v c

theorem PathWideStep.weaken (h : PathWideStep) : PathWideStep' := fun q hq => by
  obtain ⟨A, h1, h2, h3⟩ := h q hq
  exact ⟨A, .of h1, h2, h3⟩

end IGBlueprint.Lib.N78_Mvc
