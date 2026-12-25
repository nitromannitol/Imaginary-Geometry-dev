import Mathlib

/-! The Mecke formula, a premise of steps (5) and (6) of Lemma 76.5. -/

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal

namespace IGBlueprint.N765

/-- `L` is a law of point configurations with intensity `M` satisfying the Mecke formula. For a
finite `M` such a law is constructed in `N76_5Library`. -/
def MeckeIdentity {X : Type*} [MeasurableSpace X] (M : Measure X) (L : Measure (Measure X)) : Prop :=
  ∀ F : X → Measure X → ℝ≥0∞, (Measurable fun p : X × Measure X => F p.1 p.2) →
    ∫⁻ N, ∫⁻ x, F x N ∂N ∂L = ∫⁻ x, ∫⁻ N, F x (N + Measure.dirac x) ∂L ∂M

end IGBlueprint.N765
