import IGBlueprint.Lib.N4_1FixedCircle
import Mathlib.MeasureTheory.Integral.Prod

/-! The clock comparison uses one fixed circle on a time interval.
The evolution identity is only required for almost every angle so
that the two real endpoints need no separate time regularity. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Metric
open scoped Real

namespace IGBlueprint.Lib.N4_1

theorem integrated_velocity_zero {c : ℂ} {r a b : ℝ} {F G : ℂ → ℂ}
    (hr : 0 ≤ r) (hf : DifferentiableOn ℂ F (closedBall c r))
    (hg : DifferentiableOn ℂ G (closedBall c r))
    (V : ℝ → ℂ → ℂ)
    (hi : IntegrableOn (fun p : ℝ × ℝ =>
      deriv (circleMap c r) p.2 * V p.1 (circleMap c r p.2))
        (uIoc a b ×ˢ uIoc 0 (2*π)))
    (he : ∀ᵐ θ : ℝ, θ ∈ uIoc 0 (2*π) →
      (∫ t in a..b, V t (circleMap c r θ)) = G (circleMap c r θ) - F (circleMap c r θ)) :
    (∫ t in a..b, ∮ z in C(c,r), V t z) = 0 := by
  have hGF : DiffContOnCl ℂ (fun z => G z - F z) (ball c r) :=
    ((hg.sub hf).mono closure_ball_subset_closedBall).diffContOnCl
  rw [← hGF.circleIntegral_eq_zero hr]
  simp only [circleIntegral,smul_eq_mul]
  rw [MeasureTheory.intervalIntegral_intervalIntegral_swap
    (F := fun t θ => deriv (circleMap c r) θ * V t (circleMap c r θ)) hi]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [he] with θ hθ hm
  rw [intervalIntegral.integral_const_mul,hθ hm]

end IGBlueprint.Lib.N4_1
