import IGBlueprint.Lib.N27_1_MeanImaginary
import Mathlib.Analysis.Complex.CauchyIntegral

/-! Node 27.1, card 179. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N27_1


theorem MeanAnnulus {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    {F : ℂ → ℂ} (hc : ContinuousOn F (closedBall (0 : ℂ) 1 \ ball 0 r))
    (hd : DifferentiableOn ℂ F (ball (0 : ℂ) 1 \ closedBall 0 r)) :
    Real.circleAverage (fun z => (F z).im) 0 1 = Real.circleAverage (fun z => (F z).im) 0 r := by
  have hs1 : sphere (0 : ℂ) 1 ⊆ closedBall 0 1 \ ball 0 r := by
    intro z hz
    rw [mem_sphere_zero_iff_norm] at hz
    exact ⟨mem_closedBall_zero_iff.2 hz.le,
      by rw [mem_ball_zero_iff, hz]; exact not_lt.2 hr1.le⟩
  have hsr : sphere (0 : ℂ) r ⊆ closedBall 0 1 \ ball 0 r := by
    intro z hz
    rw [mem_sphere_zero_iff_norm] at hz
    exact ⟨mem_closedBall_zero_iff.2 (hz.le.trans hr1.le),
      by rw [mem_ball_zero_iff, hz]; exact lt_irrefl r⟩
  rw [MeanImaginary one_pos (hc.mono hs1), MeanImaginary hr (hc.mono hsr)]
  congr 1
  rw [Real.circleAverage_eq_circleIntegral one_ne_zero, Real.circleAverage_eq_circleIntegral hr.ne']
  congr 1
  exact Complex.circleIntegral_sub_center_inv_smul_eq_of_differentiable_on_annulus_off_countable
    hr hr1.le countable_empty hc fun z hz =>
      hd.differentiableAt ((isOpen_ball.sdiff isClosed_closedBall).mem_nhds hz.1)

end IGBlueprint.Lib.N27_1
