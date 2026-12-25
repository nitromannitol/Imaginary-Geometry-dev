import IGBlueprint.Lib.PrintedP1Persist

/-!
# The mean near an old arc, uniformly in time (statement only)

At a point of the segment which is reached before the times `[t0, T)`, the difference of the means at
time `t` and at time `t0` is bounded near the point by one constant for all `t` in `[t0, T)`. The
half disk stays outside the trace before `T`; it may be lost at `T`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex

namespace IGBlueprint.PrintedP5
open IGBlueprint

/-- One bound for the change of the mean near a point of an old arc, for all times before `T`. -/
def MeanUniformBoundStmt : Prop :=
  ∀ (p : Seed), p.good → ∀ (e : PlaneRay) (B : ℝ), e.geometricTo B → ∀ (t0 T : ℝ), t0 < T → T ≤ B →
    ∀ (f : ℂ → ℂ) (z0 : ℂ) (R : ℝ), 0 < R → ContinuousOn f (closure (halfDisk R)) →
    InjOn f (closure (halfDisk R)) → DifferentiableOn ℂ f (halfDisk R) →
    (∀ t ∈ Ico t0 T, ∀ w ∈ halfDisk R, f w - z0 ∈ e.exterior t) →
    ∀ (x0 δ : ℝ), 0 < δ → Ioo (x0 - δ) (x0 + δ) ⊆ Ioo (-R) R → ∀ (τ : ℝ → ℝ),
    (∀ y ∈ Ioo (x0 - δ) (x0 + δ), τ y ≤ t0 ∧ f y - z0 = e.η (τ y)) →
    ∃ r > 0, ∃ M : ℝ, ∀ t ∈ Ico t0 T, ∀ w ∈ halfDisk R ∩ ball (x0 : ℂ) r,
      |e.mean p t (f w - z0) - e.mean p t0 (f w - z0)| ≤ M

end IGBlueprint.PrintedP5
