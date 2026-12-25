import IGBlueprint.Lib.PrintedP16Root
import IGBlueprint.Lib.PrintedP16SameAtInfinityFrame

/-! # Closeness at infinity, said for the field of the statement -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin

/-- `counter_sameAtInfinity` for the field itself instead of the field in the frame of the seed. -/
theorem counter_sameAtInfinity_field (K α β : ℝ) (hK : 4 < K) (ha : α < chi K) (z : ℂ) :
    let p := Seed.counter K α β
    ∀ J : Measure (PlanePair p), CounterAt p z J → J.map Prod.fst = p.rayLaw →
      ∀ τ, CurveStop p.rayLaw τ → SameAtInfinity p J τ := by
  intro p J h1 h3 τ hτ
  obtain ⟨hp, -⟩ := counter_plane K α β hK ha z
  exact sameAtInfinity_counter p hp z J h1 h3 τ hτ

end IGBlueprint.PrintedIV
