import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

set_option autoImplicit false

open Set Metric

namespace IGBlueprint.Lib.N27_4

/-- On a compact chart domain, injectivity makes the inverse continuous at a point:
inputs whose images are close are close. -/
theorem bank_radius {E : Set ℂ} (hc : IsCompact E) {F : ℂ → ℂ}
    (hf : ContinuousOn F E) (hi : InjOn F E) {x : ℂ} (hx : x ∈ E) {r : ℝ} (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ E, dist (F y) (F x) < δ → dist y x < r := by
  have hA : IsCompact (E \ ball x r) := hc.diff isOpen_ball
  have hFA : IsCompact (F '' (E \ ball x r)) := hA.image_of_continuousOn (hf.mono diff_subset)
  have hxA : F x ∈ (F '' (E \ ball x r))ᶜ := by
    rintro ⟨y, hy, hxy⟩
    have : y = x := hi hy.1 hx hxy
    exact hy.2 (this ▸ mem_ball_self hr)
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 hFA.isClosed.isOpen_compl _ hxA
  refine ⟨δ, hδ, fun y hy hd => ?_⟩
  by_contra hyr
  exact hsub (mem_ball.2 hd) ⟨y, ⟨hy, fun h => hyr (mem_ball.1 h)⟩, rfl⟩

end IGBlueprint.Lib.N27_4
