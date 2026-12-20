import IGBlueprint.Lib.N4_1

/-! The time comparison on a fixed circle. The driver can move in the
interior while the circle used to integrate the time increments stays put. -/
set_option autoImplicit false
noncomputable section
open Complex Metric Set
open scoped Real
namespace IGBlueprint.Lib.N4_1

theorem clock_fixed_circle {O : Set ℂ} {c w : ℂ} {r : ℝ} {f : ℂ → ℂ}
    (ho : IsOpen O) (hsub : closedBall c r ⊆ O) (hw : w ∈ ball c r)
    (hf : DifferentiableOn ℂ f O) (hi : InjOn f O) (ha : deriv f w ≠ 0) (s t : ℂ)
    (hz : (∮ z in C(c,r), (2*s/(f z - f w) - 2*t*deriv f z/(z-w))) = 0) :
    s = deriv f w ^ 2 * t := by
  have hwO := hsub (ball_subset_closedBall hw)
  let g := fun z => 2*s / dslope f w z - 2*t*deriv f z
  have hg : DifferentiableOn ℂ g O :=
    ((differentiableOn_const (2*s)).div
      ((Complex.differentiableOn_dslope (ho.mem_nhds hwO)).mpr hf)
      (fun _ h => dslope_ne_zero hi hwO ha h)).sub
        ((differentiableOn_const (2*t)).mul (hf.deriv ho))
  have hr := dist_nonneg.trans_lt (mem_ball.mp hw)
  have he : EqOn (fun z => (z-w)⁻¹ • g z)
      (fun z => 2*s/(f z - f w) - 2*t*deriv f z/(z-w)) (sphere c r) := by
    intro z hm
    have hd := sub_ne_zero.mpr (sphere_disjoint_ball.ne_of_mem hm hw)
    have hn := dslope_ne_zero hi hwO ha (hsub (sphere_subset_closedBall hm))
    have e : f z - f w = (z-w) * dslope f w z := by
      rw [eq_add_mul_dslope f w z]
      ring
    simp only [g,smul_eq_mul,e]
    field_simp
  rw [← circleIntegral.integral_congr hr.le he,
    (hg.mono hsub).circleIntegral_sub_inv_smul hw, smul_eq_mul] at hz
  have hn : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero,I_ne_zero]
  have h := (mul_eq_zero.mp hz).resolve_left hn
  simp only [g,dslope_same] at h
  field_simp at h
  linear_combination h / 2

end IGBlueprint.Lib.N4_1
