import IGBlueprint.Lib.N27_2Turn
import IGBlueprint.Lib.N29_1TurnConstant
import IGBlueprint.Lib.N27_1WallGap
import IGBlueprint.Lib.ArcTurn
import IGBlueprint.Lib.N27_1_BankForward

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

theorem OldReading {K : Set ℂ} {g : ℂ → ℂ} {e : Side} {J : Set ℝ} {p : ℝ → ℝ} {a : Passage}
    {L : ℂ → ℂ → ℝ}
    (hj : ∀ x ∈ J, (x : ℂ) ∈ K) (hp : ∀ x ∈ J, a.pos (p x) = g x)
    (ho : ∀ x ∈ J, ∀ y ∈ J, p x < p y ↔ 0 < e.sign * (x-y)) (hc : ContinuousOn p J)
    (hv : Convex ℝ J)
    (ha : ∀ x ∈ J, ∀ y ∈ J, p x < p y → a.arg (p x) (p y) = e.select 0 π + L x y)
    {x : ℝ} (hx : J ∈ 𝓝 x) :
    ∀ᶠ u in 𝓝[>] (p x), ∃ r : ℝ, (r : ℂ) ∈ K ∧ 0 < e.sign * (x-r) ∧
      g r = a.pos u ∧ a.arg (p x) u = e.select 0 π + L x r := by
  have hxJ : x ∈ J := mem_of_mem_nhds hx
  filter_upwards [BankForward ho hc hv hx, self_mem_nhdsWithin] with u h hu
  obtain ⟨r, hr, hpr, hsign⟩ := h
  refine ⟨r, hj r hr, hsign, ?_, ?_⟩
  · rw [← hp r hr, hpr]
  · rw [← hpr]
    exact ha x hxJ r hr (hpr.symm ▸ hu)

end IGBlueprint.Lib.N27_1
