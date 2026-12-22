import IGBlueprint.Lib.N30_4FinOwGA

/-!
# Node 30.4, `OwnGraph`: the plane law statement

`PlaneCont`: under the entrance law of the plane, the ray goes on after every record stop as the cap graph of the field, modulo
the period. The other files `N30_4FinOwP*` deduce `OwnGraph` from it.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory

namespace IGBlueprint.Lib.N30_4FinOwG
open IGBlueprint

/-- **The continuation at a record stop of the plane ray.** -/
def PlaneCont (p : Seed) : Prop :=
  CapVersion p.q (capGraph p.q) → p.good → p.q < 4 → ∀ τ : PlaneRay → ℝ, RecordStop p.rayLaw PlaneRay.past τ →
    ∀ᵐ x ∂entrance p, ∀ k : PlaneField, reduceField p.r k = x.2 → Cont p x.1 k (τ x.1)

end IGBlueprint.Lib.N30_4FinOwG
