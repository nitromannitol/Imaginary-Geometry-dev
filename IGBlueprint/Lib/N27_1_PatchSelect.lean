import IGBlueprint.Lib.N27_1CorridorFit

/-! Node 27.1, card 83: small closed intervals inside the good set. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

theorem PatchSelect {x y : ℝ} {P : ℝ → Prop} (hx : ∀ᶠ t in 𝓝 x, P t) (hy : ∀ᶠ t in 𝓝 y, P t) :
    ∃ r : ℝ, 0 < r ∧ ∀ u ∈ closedBall x r ∪ closedBall y r,
      ∃ d : ℝ, 0 < d ∧ ∀ t ∈ Ioo (u-d) (u+d), P t := by
  obtain ⟨e, he, hex⟩ := Metric.eventually_nhds_iff.1 hx
  obtain ⟨f, hf, hfy⟩ := Metric.eventually_nhds_iff.1 hy
  refine ⟨min e f / 2, by positivity, fun u hu => ?_⟩
  have ho : IsOpen (ball x e ∪ ball y f) := isOpen_ball.union isOpen_ball
  have hu' : u ∈ ball x e ∪ ball y f :=
    union_subset_union (closedBall_subset_ball (by have := min_le_left e f; linarith))
      (closedBall_subset_ball (by have := min_le_right e f; linarith)) hu
  obtain ⟨d, hd, hsub⟩ := Metric.isOpen_iff.1 ho u hu'
  refine ⟨d, hd, fun t ht => ?_⟩
  have : t ∈ ball u d := by
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  rcases hsub this with h | h
  · exact hex h
  · exact hfy h

end IGBlueprint.Lib.N27_1
