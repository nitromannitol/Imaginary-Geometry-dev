import IGBlueprint.QScratch.BlockQ2

/-! The pinch of a self-touching stub. Deterministic plane topology over `orderedLifts`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

/-- The second path stays in the hull of an initial piece `c` of the first path until it first visits a double point
`q ≠ 0` of `c`.

On paper. `c.run` has no interval of constancy (constant clock speed, `c` not constant), so `c` passes through `q` at
two times of the first path. Read on the lift `a` of the first path: two times `u₁ < u₂` with
`a u₂ = a u₁ ± 2πi` (`a` is injective, and `a` and its shift by `2πi` do not cross, by the two `lower` clauses of
`orderedLifts`). The lift `b` of the second path lies in the closed strip between `a` and `a + 2πi`, which is pinched at
the contact point. The periodic line made of the translates of `a` on `[u₁, u₂]` runs along the boundary of the strip,
below on one side of the pinch and above on the other, and `b` cannot pass it except at the pinch. So `b` stays on the
side of `Re → -∞` until it reaches the pinch, and the points of that side are sent by `exp` into the hull of the loop,
which lies in the hull of `c`. In particular the second path does visit `q`. -/
theorem pinch_confines (x : DirectedPair) (a b : Passage) (hab : orderedLifts a b x) (c : Curve) (T : ℝ)
    (hT : T ∈ Icc (0 : ℝ) 1) (hc : c = x.1.part 0 T) (q : Sph) (hq0 : q ≠ pt 0) (m₁ m₂ : ℝ)
    (hm₁ : m₁ ∈ Icc (0 : ℝ) 1) (hm₂ : m₂ ∈ Icc (0 : ℝ) 1) (hne : m₁ ≠ m₂) (e₁ : c.run m₁ = q)
    (e₂ : c.run m₂ = q) :
    (x.2.through {q}).trace ∩ connectedComponentIn c.traceᶜ pole = ∅ := by
  sorry

end IGBlueprint.E3
