import IGBlueprint.Lib.N4_1JumpBranch
import Mathlib.Analysis.Calculus.MeanValue

/-! On a convex piece of a reflected chart one uniform derivative
bound handles shared marks, including at collisions on the real line. -/

set_option autoImplicit false
noncomputable section
open Set Complex Metric
namespace IGBlueprint.Lib.N4_1

theorem im_bound_from_base {S : Set ℂ} {u g : ℂ → ℂ} {z : ℂ} {C : ℝ}
    (hc : Convex ℝ S) (hx : (z.re : ℂ) ∈ S) (hz : z ∈ S)
    (hb : (u z.re).im = 0) (hd : ∀ w ∈ S, HasDerivAt u (g w) w)
    (hC : ∀ w ∈ S, ‖g w‖ ≤ C) :
    |(u z).im| ≤ C * |z.im| := by
  have h := hc.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun w hw => (hd w hw).hasDerivWithinAt) hC hx hz
  have e : z - z.re = (z.im : ℂ) * I := by
    apply Complex.ext <;> simp
  have ht := (Complex.abs_im_le_norm _).trans h
  rwa [sub_im,hb,sub_zero,e,norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs] at ht

theorem shared_jump_bound {O S : Set ℂ} {f : ℂ → ℂ} {v z : ℂ} {C : ℝ}
    (ho : IsOpen O) (hc : Convex ℝ S) (hs : S ⊆ O)
    (hf : DifferentiableOn ℂ f O) (hi : InjOn f O) (hv : v ∈ O)
    (hx : (z.re : ℂ) ∈ S) (hz : z ∈ S)
    (h₀ : v.im < z.im) (h₁ : (f v).im < (f z).im)
    (hbase : arg (dslope f v (z.re : ℂ)) = 0)
    (hslit : ∀ w ∈ S, dslope f v w ∈ slitPlane)
    (hC : ∀ w ∈ S, ‖driverCorrection f w v‖ ≤ C) :
    |arg (f z - f v) - arg (z-v)| ≤ C * |z.im| := by
  rw [← (shared_jump h₀ h₁).2]
  exact im_bound_from_base (u := fun w => log (dslope f v w)) hc hx hz
    (by rw [log_im,hbase]) (fun w hw => deriv_shared_jump ho hf hi hv (hs hw) (hslit w hw)) hC

theorem derivative_jump_bound {O S : Set ℂ} {f : ℂ → ℂ} {z : ℂ} {C : ℝ}
    (ho : IsOpen O) (hc : Convex ℝ S) (hs : S ⊆ O)
    (hf : DifferentiableOn ℂ f O) (hx : (z.re : ℂ) ∈ S) (hz : z ∈ S)
    (hbase : arg (deriv f (z.re : ℂ)) = 0)
    (hslit : ∀ w ∈ S, deriv f w ∈ slitPlane)
    (hC : ∀ w ∈ S, ‖deriv (deriv f) w / deriv f w‖ ≤ C) :
    |arg (deriv f z)| ≤ C * |z.im| := by
  rw [← log_im]
  exact im_bound_from_base (u := fun w => log (deriv f w))
    (g := fun w => deriv (deriv f) w / deriv f w) hc hx hz
    (by rw [log_im,hbase])
    (fun w hw => ((hf.deriv ho).differentiableAt (ho.mem_nhds (hs hw))).hasDerivAt.clog
      (hslit w hw)) hC

end IGBlueprint.Lib.N4_1
