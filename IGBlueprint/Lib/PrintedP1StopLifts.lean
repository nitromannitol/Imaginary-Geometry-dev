import IGBlueprint.Lib.PrintedP1BesideDefs
import IGBlueprint.Lib.PrintedIV1_1UniqueDefs

/-!
# The lifts at the exits on the event that a stopping time is past every exit time
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory

namespace IGBlueprint.PrintedIV.UpTo

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N22_1 (liftRay)

variable {U : Window}

/-- On the event that `σ` is not before the exit of any window the stop and lift of `F` at every
window is a lift of the path at its exit from that window. -/
def ExitLiftsEnd (p : Seed) (m : ℂ → ℝ) (W : ℕ → Window) (J : Measure (MaxPair U))
    (σ : Ray → WithTop ℝ) (F : MaxPair U → ℕ → ℝ × PlaneRay) : Prop :=
  ∀ i, ∃ N : ExitPair U → ℤ,
    LiftAt p m (J.map fun x => (x.1 i, x.2)) (fun e => e.exitTime (W i)) N ∧
    ∀ᵐ x ∂J, (∀ j, ((x.1 j).exitTime (W j) : WithTop ℝ) ≤ σ x.1) →
      (F x i).2 = liftRay ((x.1 i).noLift ((x.1 i).exitTime (W i))) (N (x.1 i, x.2))

end IGBlueprint.PrintedIV.UpTo
