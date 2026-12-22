import IGBlueprint.Lib.N27_1RefScale
import IGBlueprint.Lib.N27_1_TrialDisk

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric
open RefScale

theorem ClosedFit {xs ys : ℕ → ℝ} (hx : Tendsto xs atTop (𝓝 0)) (hy : Tendsto ys atTop (𝓝 0))
    (hp : ∀ n, 0 < ys n) {V : Set ℂ} (hv : V ∈ 𝓝 (0 : ℂ)) :
    ∀ᶠ n in atTop, MapsTo (affChart (xs n) (ys n)).2.1 (closure trialDisk)
      (closure IGBlueprint.H ∩ V) := by
  obtain ⟨d, hd, hdV⟩ := Metric.mem_nhds_iff.1 hv
  have h0 : Tendsto (fun n => |xs n| + 3 * ys n) atTop (𝓝 0) := by
    simpa using hx.abs.add (hy.const_mul 3)
  filter_upwards [h0.eventually (gt_mem_nhds hd)] with n hn w hw
  have hwn : ‖w‖ ≤ 3 := mem_closedBall_zero_iff.1
    (closure_ball_subset_closedBall (closure_mono
      (inter_subset_right : trialDisk ⊆ ball (0 : ℂ) 3) hw))
  have hwH : w ∈ closure IGBlueprint.H :=
    closure_mono (inter_subset_left : trialDisk ⊆ IGBlueprint.H) hw
  have hmaps : MapsTo (affChart (xs n) (ys n)).2.1 IGBlueprint.H IGBlueprint.H := fun v hv => by
    show 0 < ((affChart (xs n) (ys n)).2.1 v).im
    rw [im_affChart]
    exact mul_pos (hp n) hv
  have hc : Continuous (affChart (xs n) (ys n)).2.1 := by
    show Continuous fun w : ℂ => (xs n : ℂ) + ys n * w
    fun_prop
  refine ⟨hmaps.closure hc hwH, hdV ?_⟩
  rw [mem_ball_zero_iff]
  show ‖(xs n : ℂ) + ys n * w‖ < d
  calc ‖(xs n : ℂ) + ys n * w‖ ≤ ‖(xs n : ℂ)‖ + ‖(ys n : ℂ) * w‖ := norm_add_le _ _
    _ = |xs n| + ys n * ‖w‖ := by
        rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos (hp n)]
    _ ≤ |xs n| + 3 * ys n := by nlinarith [hp n]
    _ < d := hn

end IGBlueprint.Lib.N27_1
