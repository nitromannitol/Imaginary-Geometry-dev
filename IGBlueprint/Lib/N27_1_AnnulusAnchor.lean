import IGBlueprint.Lib.N27_1_MeanPins
import IGBlueprint.Lib.N27_1_AnnulusLog

/-! Node 27.1, card 182. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib LQGMetric

theorem AnnulusAnchor {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    {B : ℂ → ℂ} {d : ℂ → ℝ}
    (hb : ContinuousOn B (closedBall (0 : ℂ) 1 \ ball 0 r))
    (hd : DifferentiableOn ℂ B (ball (0 : ℂ) 1 \ closedBall 0 r))
    (hc : ContinuousOn d (closedBall (0 : ℂ) 1 \ ball 0 r))
    (ha : ∀ z ∈ (closedBall (0 : ℂ) 1 \ ball 0 r), ArgOf (d z) (B z))
    (hp : ∀ z ∈ sphere (0 : ℂ) 1, ∃ t : ℝ, 0 < t ∧ B z = t)
    (hs : ∀ z ∈ sphere (0 : ℂ) r, |d z| ≤ 1) :
    ∀ z ∈ sphere (0 : ℂ) 1, d z = 0 := by
  refine MeanPins hr hr1 hc (AnnulusLog hr hr1 hb hd hc ha) (fun z hz => ?_) hs
  obtain ⟨t, ht, he⟩ := hp z hz
  have h0 : ArgOf 0 (B z) := by
    rw [he]
    refine ⟨by exact_mod_cast ht.ne', ?_⟩
    simp [cis, abs_of_pos ht]
  have hzA : z ∈ closedBall (0 : ℂ) 1 \ ball 0 r := by
    rw [mem_sphere_zero_iff_norm] at hz
    exact ⟨mem_closedBall_zero_iff.2 hz.le,
      by rw [mem_ball_zero_iff, hz]; exact not_lt.2 hr1.le⟩
  obtain ⟨n, hn⟩ := ArcTurn.argOf_sub (ha z hzA) h0
  exact ⟨n, by simpa using hn⟩

end IGBlueprint.Lib.N27_1
