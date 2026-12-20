import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N20_0

/-- For the reciprocal of a function with a simple zero, the maximum of the norm of the
regular part on the closed disc is bounded by its norm on the unit circle. -/
theorem norm_regularPart_le {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 1))
    (hgc : ContinuousOn g (closedBall 0 1)) (hg0 : g 0 = 0) (hd0 : deriv g 0 ≠ 0)
    (hgz : ∀ z ∈ closedBall (0 : ℂ) 1, z ≠ 0 → g z ≠ 0) {C : ℝ}
    (hbd : ∀ z ∈ sphere (0 : ℂ) 1, ‖(g z)⁻¹ - (deriv g 0)⁻¹ / z‖ ≤ C)
    {z : ℂ} (hz : z ∈ closedBall 0 1) (hz0 : z ≠ 0) :
    ‖(g z)⁻¹ - (deriv g 0)⁻¹ / z‖ ≤ C := by
  let q : ℂ → ℂ := dslope g 0
  have hball : ball (0 : ℂ) 1 ∈ 𝓝 0 := ball_mem_nhds 0 one_pos
  have hclosed : closedBall (0 : ℂ) 1 ∈ 𝓝 0 := mem_of_superset hball ball_subset_closedBall
  have hq0 : q 0 = deriv g 0 := dslope_same _ _
  have hq (w : ℂ) (hw : w ≠ 0) : q w = g w / w := by
    simp [q, dslope_of_ne _ hw, slope_def_field, hg0]
  have hqd : DifferentiableOn ℂ q (ball 0 1) :=
    (Complex.differentiableOn_dslope hball).2 hg
  have hqc : ContinuousOn q (closedBall 0 1) :=
    (continuousOn_dslope hclosed).2 ⟨hgc, hg.differentiableAt hball⟩
  have hqn (w : ℂ) (hw : w ∈ closedBall 0 1) : q w ≠ 0 := by
    rcases eq_or_ne w 0 with rfl | hn
    · simpa only [hq0] using hd0
    · rw [hq w hn]
      exact div_ne_zero (hgz w hw hn) hn
  let p : ℂ → ℂ := fun w => (q w)⁻¹
  have hpd : DifferentiableOn ℂ p (ball 0 1) :=
    hqd.inv fun w hw => hqn w (ball_subset_closedBall hw)
  have hpc : ContinuousOn p (closedBall 0 1) := hqc.inv₀ hqn
  let F : ℂ → ℂ := dslope p 0
  have hFd : DifferentiableOn ℂ F (ball 0 1) :=
    (Complex.differentiableOn_dslope hball).2 hpd
  have hFc : ContinuousOn F (closedBall 0 1) :=
    (continuousOn_dslope hclosed).2 ⟨hpc, hpd.differentiableAt hball⟩
  have heq (w : ℂ) (hw : w ≠ 0) : F w = (g w)⁻¹ - (deriv g 0)⁻¹ / w := by
    rw [show F = dslope p 0 from rfl, dslope_of_ne _ hw, slope_def_field, sub_zero]
    change ((q w)⁻¹ - (q 0)⁻¹) / w = _
    rw [hq w hw, hq0, inv_div, sub_div, div_eq_mul_inv w (g w),
      mul_div_cancel_left₀ _ hw]
  rw [← heq z hz0]
  have hcl : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball _ one_ne_zero
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    ⟨hFd, by simpa only [hcl] using hFc⟩ (fun w hw => ?_) (by simpa only [hcl] using hz)
  rw [frontier_ball _ one_ne_zero] at hw
  have hw0 : w ≠ 0 := by
    rintro rfl
    simp at hw
  rw [heq w hw0]
  exact hbd w hw

end IGBlueprint.Lib.N20_0
