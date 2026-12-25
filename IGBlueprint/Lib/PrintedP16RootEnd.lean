import IGBlueprint.Lib.PrintedP16RootMean
import IGBlueprint.Lib.PrintedP16U1Unique

/-! # Theorem 1.6 in the whole plane without premises -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin

/-- **Theorem 1.6 in the whole plane.** `K` is `κ′`, and `chi K = -χ`, so `α < chi K` is the print's
`α < -χ`. The one coupling `J` of the path from `z` and the field `h` (the field of the print
without its singularity, known modulo `p.r = -2π(χ + α)`) has: the law of the field and of the
path; the law of the field given the path up to every stopping time, `⊤` allowed; the angles
`±π/2` on the two sides and the values on the components which the path cuts off; uniqueness in
the class of `ClassCoupling`; and for `α ≤ -3χ/2` the field determines the path. The boundary
conditions at infinity are `counter_sameAtInfinity_field`. -/
theorem counter_END (K α β : ℝ) (hK : 4 < K) (ha : α < chi K) (z : ℂ) :
    let p := Seed.counter K α β
    ∃ J : Measure (PlanePair p),
      CounterAt p z J ∧ CurveCounterAt p z J ∧ J.map Prod.snd = wpField p.r ∧
      J.map Prod.fst = p.rayLaw ∧ PlaneLaw p.q p.ρ p.μ p.rayLaw ∧
      (∀ τ, CurveStop p.rayLaw τ → CounterLaw p z J τ) ∧
      CounterSides K α β J ∧
      (∀ J', CurveCounterAt p z J' → J'.map (markless p) = J.map (markless p)) ∧
      (∀ Q, ClassCoupling p z Q → Q = J.map (curveField p)) ∧
      (α ≤ -3 * chi (dual K) / 2 → Recovers J Prod.snd (PlaneRay.path ∘ Prod.fst)) :=
  counter_END_of_unique curveUnique K α β hK ha z

end IGBlueprint.PrintedIV
