import IGBlueprint.Lib.N25_6GroundedRepresentative
import IGBlueprint.Lib.N25_6TerminalMatchBanks
import IGBlueprint.Lib.N22_1SeamPlateau

/-! 27.1: a property near the base point holds on small translated half discs. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric
open N25_6
open scoped N25Bank

theorem HalfTranslate {f : ℂ → ℂ} {c : ℝ} {ψ : ℂ → ℝ} {v : ℝ}
    (h : ∀ᶠ w in 𝓝[IGBlueprint.H] (c : ℂ), ψ (f w) = v) :
    ∃ d > 0, ∀ r : ℝ, r ≤ d → ∀ z ∈ (fun w : ℂ => f (w+c)) '' halfDisk r, ψ z = v := by

  obtain ⟨d, hd, hd'⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 h)
  refine ⟨d, hd, fun r hr z hz => ?_⟩
  obtain ⟨w, ⟨hwH, hwr⟩, rfl⟩ := hz
  refine hd' ?_ ?_
  · rw [dist_eq_norm, add_sub_cancel_right]
    exact lt_of_lt_of_le (mem_ball_zero_iff.1 hwr) hr
  · show 0 < (w + (c : ℂ)).im
    rw [Complex.add_im, Complex.ofReal_im, add_zero]
    exact hwH

end IGBlueprint.Lib.N27_1
