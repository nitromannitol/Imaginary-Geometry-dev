import IGBlueprint.Lib.N29_1OpeningClearance
import IGBlueprint.Lib.N29_1TestTransport

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open TopologicalSpace (Opens)

namespace IGBlueprint.Lib.N29_1
open IGBlueprint LQGMetric SupercriticalConformalCovariance
open QuantumZipper
open scoped Real

/-- The opening Möbius map extends to a conformal bijection from the whole
upper half-plane onto the full disk, including the image zero of its target. -/
theorem opening_full_disk (w v ρ : ℝ) (z : ℂ) (R x : ℝ) (hz : 0 < z.im) :
    IsConformalBijection (PlaneTurn.before w v ρ z R x).f (points hWin) (points dWin) := by
  let o := PlaneTurn.before w v ρ z R x
  let A := fun u : ℂ => (u-(z.re : ℂ))/(z.im : ℂ)
  let P := o.poleImage
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  have hb : (z.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hz.ne'
  have hPnorm : ‖P‖ = 1 := by
    change ‖cis w*star z/z‖ = 1
    rw [norm_div,norm_mul,show ‖cis w‖ = 1 from Complex.norm_exp_ofReal_mul_I _,norm_star,one_mul,
      div_self (norm_ne_zero_iff.2 hz0)]
  have hP : P ≠ 0 := norm_ne_zero_iff.1 (by rw [hPnorm]; norm_num)
  have hA : BijOn A QuantumZipper.H QuantumZipper.H := by
    refine ⟨fun u hu => ?_,fun u hu v hv h => ?_,fun u hu => ?_⟩
    · change 0 < u.im at hu
      change 0 < (A u).im
      dsimp [A]
      rw [Complex.div_ofReal_im,Complex.sub_im,Complex.ofReal_im,sub_zero]
      exact div_pos hu hz
    · dsimp [A] at h
      have he := (div_left_inj' hb).1 h
      linear_combination he
    · refine ⟨u*(z.im : ℂ)+(z.re : ℂ),?_,?_⟩
      · change 0 < (u*(z.im : ℂ)+(z.re : ℂ)).im
        simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_im,mul_zero,zero_add,add_zero,Complex.ofReal_re]
        exact mul_pos (show 0 < u.im from hu) hz
      · dsimp [A]
        rw [add_sub_cancel_right,mul_div_cancel_right₀ _ hb]
  have hrot : BijOn (fun u : ℂ => P*u) D D := by
    refine ⟨fun u hu => ?_,fun u _ v _ h => mul_left_cancel₀ hP h,fun u hu => ?_⟩
    · change P*u ∈ ball (0 : ℂ) 1
      rw [Metric.mem_ball,dist_zero_right,norm_mul,hPnorm,one_mul]
      exact mem_ball_zero_iff.1 hu
    · refine ⟨u/P,?_,?_⟩
      · change u/P ∈ ball (0 : ℂ) 1
        rw [Metric.mem_ball,dist_zero_right,norm_div,hPnorm,div_one]
        exact mem_ball_zero_iff.1 hu
      · change P*(u/P) = u
        rw [mul_comm,div_mul_cancel₀ _ hP]
  have hdiff : DifferentiableOn ℂ (fun u => P*CA.cayley (A u)) QuantumZipper.H := by
    have hC : DifferentiableOn ℂ CA.cayley QuantumZipper.H :=
      CA.differentiableOn_cayley_Hbar.mono (fun u h => (show 0 < u.im from h).le)
    have hA' : DifferentiableOn ℂ A QuantumZipper.H := ((differentiable_id.sub_const _).div_const _).differentiableOn
    exact (hC.comp hA' hA.mapsTo).const_mul _
  have he : EqOn (fun u => P*CA.cayley (A u)) o.f QuantumZipper.H := by
    intro u hu
    have hu0 : u-star z ≠ 0 := PlaneTurn.sub_star_ne z hz hu
    have h1 : A u+Complex.I ≠ 0 := CA.add_I_ne_zero_of_im_nonneg (show 0 < (A u).im from hA.mapsTo hu).le
    change P*((A u-Complex.I)/(A u+Complex.I)) = P*(u-z)/(u-star z)
    dsimp [A] at h1 ⊢
    have hZ : (z.re : ℂ)+(z.im : ℂ)*Complex.I = z := by apply Complex.ext <;> simp <;> ring
    have hZs : (z.re : ℂ)-(z.im : ℂ)*Complex.I = star z := by apply Complex.ext <;> simp <;> ring
    have hn : A u-Complex.I = (u-z)/(z.im : ℂ) := by
      calc
        _ = (u-((z.re : ℂ)+(z.im : ℂ)*Complex.I))/(z.im : ℂ) := by dsimp [A]; field_simp [hb]; ring
        _ = _ := by rw [hZ]
    have hd : A u+Complex.I = (u-star z)/(z.im : ℂ) := by
      calc
        _ = (u-((z.re : ℂ)-(z.im : ℂ)*Complex.I))/(z.im : ℂ) := by dsimp [A]; field_simp [hb]; ring
        _ = _ := by rw [hZs]
    rw [hn,hd,div_div_div_cancel_right₀ hb,mul_div_assoc]
    rfl
  have hdisk : points dWin = D := isOpen_ball.interior_eq
  have hhalf : points hWin = QuantumZipper.H := rfl
  rw [hhalf,hdisk]
  exact ⟨hdiff.congr he.symm,(hrot.comp (CA.bijOn_cayley_H.comp hA)).congr he⟩

end IGBlueprint.Lib.N29_1
