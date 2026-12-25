import IGBlueprint.Capacity
import IGBlueprint.Meetings
import IGBlueprint.Arrivals
import IGBlueprint.Lenses
import IGBlueprint.S29Banks

/-!
# Two lines from the singularity: definitions

`LineFacts`, `SheetFacts` and `PlaneFacts` are the statements in which the pieces of the theorem
on two lines from the singularity are written.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.PrintedIV

open IGBlueprint

/-- A line in the logarithmic plane which starts at the singularity, with its secant argument
normalised there. -/
def LineFacts (a : Passage) : Prop :=
  a.I = univ ∧ Continuous a.pos ∧ Function.Injective a.pos ∧
    Tendsto (fun t => (a.pos t).re) atBot atBot ∧ Tendsto (fun t => (a.pos t).re) atTop atTop ∧
    liftedSecants univ a.pos a.arg ∧
    ∀ t, ∀ᶠ s in atBot, a.arg s t = (a.pos t - a.pos s).arg

/-- At every contact of `a` and `c`: no crossing, and the height gap is the difference of the
offsets, with no multiple of the period added. -/
def SheetFacts (a c : Passage) (k : ℝ) : Prop :=
  ∀ s ∈ a.I, ∀ t ∈ c.I, a.pos s = c.pos t →
    (∀ e, ¬ a.crossesAt c s t e) ∧
    (∀ e d, a.signed c k s t e d → d = c.offset - a.offset)

/-- What is needed of every pair of plane lines from the singularity. -/
def PlaneFacts (p : Seed) : Prop :=
  ∀ (θ : Fin 2 → ℝ), (∀ n : ℤ, θ 1 - θ 0 ≠ n * (p.r / p.σ)) →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : Ω → PlaneField) (γ : Ω → Fin 2 → Ray), conicPair p P θ h γ →
      ∀ᵐ x ∂P, ∀ m, SheetFacts (sheets p (θ 0) (γ x 0) m) (sheets p (θ 1) (γ x 1) 0) p.q

end IGBlueprint.PrintedIV
