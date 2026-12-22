import IGBlueprint.Lib.N29_1TurnConstant
import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Complex.Basic
import IGBlueprint.Lib.ArcTurn

/-! Node 27.1, card 180. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib LQGMetric

theorem MeanPins {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    {d : ℂ → ℝ} (hc : ContinuousOn d (closedBall (0 : ℂ) 1 \ ball 0 r))
    (hm : Real.circleAverage d 0 1 = Real.circleAverage d 0 r)
    (houter : ∀ z ∈ sphere (0 : ℂ) 1, ∃ n : ℤ, d z = n * fullTurn)
    (hinner : ∀ z ∈ sphere (0 : ℂ) r, |d z| ≤ 1) :
    ∀ z ∈ sphere (0 : ℂ) 1, d z = 0 := by
  intro z hz
  have hs1 : sphere (0 : ℂ) 1 ⊆ closedBall 0 1 \ ball 0 r := by
    intro w hw
    rw [mem_sphere_zero_iff_norm] at hw
    exact ⟨mem_closedBall_zero_iff.2 hw.le,
      by rw [mem_ball_zero_iff, hw]; exact not_lt.2 hr1.le⟩
  have hsr : sphere (0 : ℂ) r ⊆ closedBall 0 1 \ ball 0 r := by
    intro w hw
    rw [mem_sphere_zero_iff_norm] at hw
    exact ⟨mem_closedBall_zero_iff.2 (hw.le.trans hr1.le),
      by rw [mem_ball_zero_iff, hw]; exact lt_irrefl r⟩
  have hconn : IsPreconnected (sphere (0 : ℂ) 1) :=
    isPreconnected_sphere (by rw [Complex.rank_real_complex]; norm_num) _ _
  have hconst : ∀ w ∈ sphere (0 : ℂ) 1, d w = d z := fun w hw =>
    N29_1.connected_turn_constant hconn (hc.mono hs1) houter hw hz
  have havg : Real.circleAverage d 0 1 = d z :=
    Real.circleAverage_const_on_circle fun x hx => hconst x (by simpa using hx)
  have hci : CircleIntegrable d 0 r := (hc.mono hsr).circleIntegrable hr.le
  have hci' : CircleIntegrable |d| 0 r := (hc.mono hsr).abs.circleIntegrable hr.le
  have habs : |Real.circleAverage d 0 r| ≤ 1 :=
    Real.abs_circleAverage_le_circleAverage_abs.trans
      (Real.circleAverage_mono_on_of_le_circle hci' fun x hx =>
        hinner x (by simpa [abs_of_pos hr] using hx))
  rw [← hm, havg] at habs
  obtain ⟨n, hn⟩ := houter z hz
  have hn0 : n = 0 := by
    by_contra hne
    rw [hn, abs_mul] at habs
    have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    have h2 : |fullTurn| = 2 * π := by
      rw [fullTurn, abs_of_pos Real.two_pi_pos]
    rw [h2] at habs
    nlinarith [Real.pi_gt_three]
  rw [hn, hn0, Int.cast_zero, zero_mul]

end IGBlueprint.Lib.N27_1
