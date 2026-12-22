import IGBlueprint.Lib.N27_1CollarRef

/-! 27.1: the image caps of the shrinking charts lie in every ball around the limit. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric
open RefScale

def capImage (F : ℂ → ℂ) (x y : ℝ) : Set ℂ :=
  F '' ((affChart x y).2.1 '' (IGBlueprint.H ∩ ball (0 : ℂ) 3))

theorem CapSmall {xs ys : ℕ → ℝ} (hx : Tendsto xs atTop (𝓝 0)) (hy : Tendsto ys atTop (𝓝 0))
    (hp : ∀ n, 0 < ys n) {F : ℂ → ℂ} {p : ℂ}
    (hf : Tendsto F (𝓝[IGBlueprint.H] (0 : ℂ)) (𝓝 p)) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n in atTop, closure (capImage F (xs n) (ys n)) ⊆ ball p r := by

  have hr2 : 0 < r/2 := by linarith
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.1 (hf (ball_mem_nhds p hr2))
  have hlim : Tendsto (fun n => |xs n| + 3 * ys n) atTop (𝓝 (|(0:ℝ)| + 3*0)) :=
    hx.abs.add (hy.const_mul 3)
  filter_upwards [hlim.eventually
    (eventually_lt_nhds (show |(0:ℝ)| + 3*0 < ε by simpa using hε))] with n hn
  refine (closure_minimal ?_ Metric.isClosed_closedBall).trans
    (Metric.closedBall_subset_ball (show r/2 < r by linarith))
  rintro _ ⟨z, ⟨w, hw, rfl⟩, rfl⟩
  refine ball_subset_closedBall (hsub ⟨?_, ?_⟩)
  · rw [mem_ball_zero_iff]
    have h1 : (affChart (xs n) (ys n)).2.1 w = (xs n : ℂ) + (ys n : ℂ) * w := rfl
    rw [h1]
    refine lt_of_le_of_lt (norm_add_le _ _) ?_
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (hp n)]
    have hw3 : ‖w‖ < 3 := mem_ball_zero_iff.1 hw.2
    have := mul_le_mul_of_nonneg_left hw3.le (hp n).le
    linarith
  · show 0 < ((affChart (xs n) (ys n)).2.1 w).im
    rw [im_affChart]
    exact mul_pos (hp n) hw.1

end IGBlueprint.Lib.N27_1
