import IGBlueprint.Lib.BoundaryPointStmt

/-!
# No accumulation at a boundary point, with further force points

Any finite number of force points on both sides. `y > 0` is a point of the boundary, `r1` the sum of the
weights of the right force points before `y`, `r2` the sum of those up to and at `y`. If `-2 < r1` and
`κ / 2 - 4 < r2`, then the hits of the line on the right do not accumulate at `y` from below. A further force
point is at a positive distance from `y` because there are finitely many.

How it follows from the two-weight estimate by comparison of laws: after the force points of `[0, y)` are
absorbed, and while the driving function is close to the image of `y`, it stays away from the images of the
other force points. For a point left of `0`, the two images only move apart. For a point right of `y`, the
distance between the two images shrinks; it stays positive only because no point beyond `y` is hit before
`y` is swallowed. So on each of countably many such stretches of time the law is absolutely continuous with
respect to the law with the two weights `r1` and `r2 - r1`. The proof is `noAccumulationMany` in `P17ManyJoin`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set
open InteractingSLE
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.BoundaryPoint

/-- The hits do not accumulate at `y` from below, whatever the other force points are. -/
def NoAccumulationManyStmt : Prop :=
  ∀ (κ y : ℝ) {nL nR : ℕ} (xL : Fin nL → ℝ) (xR : Fin nR → ℝ) (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ),
    0 < κ → 0 < y →
    -2 < (∑ i with xR i < y, ρR i) → κ / 2 - 4 < (∑ i with xR i ≤ y, ρR i) →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (W : ℝ≥0 → Ω → ℝ) (VL : Fin nL → ℝ≥0 → Ω → ℝ)
      (VR : Fin nR → ℝ≥0 → Ω → ℝ) (B : ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞),
      IsIntegratedSLEEvolution κ xL xR ρL ρR P 𝓕 W VL VR B ζ →
      ∀ᵐ ω ∂P, ¬ ∀ x ∈ Ioo (0 : ℝ) y, ω ∈ HitsBefore W ζ x y

/-- The case of two force points, at `0⁺` and at `y`, is `NoAccumulationStmt`. -/
theorem noAccumulation_of_many (h : NoAccumulationManyStmt) : NoAccumulationStmt := by
  intro κ r1 ry y hκ h1 h2 hy Ω _ P _ 𝓕 W VL VR B ζ hE
  refine h κ y ![] ![0, y] ![] ![r1, ry] hκ hy ?_ ?_ P 𝓕 W VL VR B ζ hE
  · rw [Finset.sum_filter, Fin.sum_univ_two]
    simpa [hy] using h1
  · rw [Finset.sum_filter, Fin.sum_univ_two]
    simpa [hy.le] using h2

end IGBlueprint.Lib.BoundaryPoint
