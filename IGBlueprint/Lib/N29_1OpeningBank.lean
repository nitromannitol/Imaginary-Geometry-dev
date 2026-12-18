import IGBlueprint.Lib.N29_1LineArg
import IGBlueprint.Lib.N21_1
import IGBlueprint.Lib.PlaneAlignment

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N29_1
open IGBlueprint

/-- The two tip-normalized logarithms satisfy their original analytic specifications. -/
theorem opening_log_specs (w v ρ : ℝ) (z : ℂ) (R x : ℝ) (hR : 0 < R) (hz : 8*R < z.im) :
    let o := PlaneTurn.before w v ρ z R x
    let U := Metric.ball (0 : ℂ) (3*R)
    (DifferentiableOn ℂ o.lift U ∧ o.lift 0 = (w : ℂ)*Complex.I ∧
      ∀ u ∈ U, Complex.exp (o.lift u) = o.f u) ∧
    (DifferentiableOn ℂ o.dlift U ∧ o.dlift 0 = (Real.log ‖deriv o.f 0‖ : ℂ)+((w : ℂ)+(π : ℂ)/2)*Complex.I ∧
      ∀ u ∈ U, Complex.exp (o.dlift u) = deriv o.f u) := by
  intro o U
  obtain ⟨⟨g,hg⟩,⟨d,hd⟩⟩ := PlaneTurn.logsExist w v ρ z R x hR hz
  constructor
  · exact Classical.epsilon_spec (p := fun l : ℂ → ℂ => DifferentiableOn ℂ l U ∧ l 0 = (w : ℂ)*Complex.I ∧
        ∀ u ∈ U, Complex.exp (l u) = o.f u) ⟨g,hg⟩
  · exact Classical.epsilon_spec (p := fun l : ℂ → ℂ => DifferentiableOn ℂ l U ∧
        l 0 = (Real.log ‖deriv o.f 0‖ : ℂ)+((w : ℂ)+(π : ℂ)/2)*Complex.I ∧
        ∀ u ∈ U, Complex.exp (l u) = deriv o.f u) ⟨d,hd⟩

/-- The derivative divided by the boundary value is a positive imaginary multiple. -/
theorem opening_real_ratio_positive (w v ρ : ℝ) (z : ℂ) (R x : ℝ) (hzim : 0 < z.im) (u : ℝ) :
    let o := PlaneTurn.before w v ρ z R x
    ∃ a > (0 : ℝ), deriv o.f (u : ℂ) / o.f (u : ℂ) = (a : ℂ)*Complex.I := by
  intro o
  have hz0 : z ≠ 0 := fun h => by simp [h] at hzim
  have hzn : (u : ℂ)-z ≠ 0 := by
    intro h
    have he := congrArg Complex.im h
    simp at he
    linarith
  have hczn : (u : ℂ)-star z ≠ 0 := by
    intro h
    have he := congrArg Complex.im h
    simp at he
    linarith
  have hP : Complex.exp (w*Complex.I)*star z/z ≠ 0 := div_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (star_ne_zero.2 hz0)) hz0
  have hf : o.f (u : ℂ) = Complex.exp (w*Complex.I)*star z/z*((u : ℂ)-z)/((u : ℂ)-star z) := rfl
  have hd := (PlaneTurn.hasDerivAt_f w v ρ z R x (hczn)).deriv
  change deriv o.f (u : ℂ) = _ at hd
  let a := 2*z.im/Complex.normSq ((u : ℂ)-z)
  have ha : 0 < a := div_pos (by positivity) (Complex.normSq_pos.2 (hzn))
  refine ⟨a,ha,?_⟩
  have hconj : (u : ℂ)-star z = star ((u : ℂ)-z) := by simp
  have hdiff : z-star z = 2*z.im*Complex.I := by apply Complex.ext <;> simp <;> ring
  rw [hf,hd,div_div_eq_mul_div,hdiff]
  have he : ((u : ℂ)-z)*((u : ℂ)-star z) = (Complex.normSq ((u : ℂ)-z) : ℂ) := by
    rw [hconj]; exact Complex.mul_conj _
  dsimp [a]
  push_cast
  rw [← he]
  field_simp [hP,hzn,hczn,hz0]
  ring
  change (z.im : ℂ)*(u : ℂ)*((u : ℂ)-star z)⁻¹ - (z.im : ℂ)*star z*((u : ℂ)-star z)⁻¹ = (z.im : ℂ)
  rw [← sub_mul,← mul_sub,mul_assoc,mul_inv_cancel₀ hczn,mul_one]

/-- In a reciprocal opening the real bank maps to the unit circle. Its derivative
is a positive multiple of i times the boundary value, so the two normalized real
argument lifts differ by π/2 throughout the real interval of the opening ball. -/
theorem opening_real_arguments (w v ρ : ℝ) (z : ℂ) (R x : ℝ) (hR : 0 < R) (hz : 8*R < z.im) :
    let o := PlaneTurn.before w v ρ z R x
    ∀ u ∈ Ioo (-(3*R)) (3*R), (o.lift (u : ℂ)).re = 0 ∧
      o.f (u : ℂ) = cis (o.lift (u : ℂ)).im ∧
      (o.dlift (u : ℂ)).im = (o.lift (u : ℂ)).im+π/2 := by
  intro o
  let U := Metric.ball (0 : ℂ) (3*R)
  let I := Ioo (-(3*R)) (3*R)
  obtain ⟨hLg,hDg⟩ := opening_log_specs w v ρ z R x hR hz
  have huU (u : ℝ) (hu : u ∈ I) : (u : ℂ) ∈ U := by
    rw [Metric.mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_lt]
    exact hu
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz; linarith
  have hzim : 0 < z.im := by linarith
  have hzn (u : ℝ) : (u : ℂ)-z ≠ 0 := by
    intro h
    have he := congrArg Complex.im h
    simp at he
    linarith
  have hczn (u : ℝ) : (u : ℂ)-star z ≠ 0 := by
    intro h
    have he := congrArg Complex.im h
    simp at he
    linarith
  have hnorm (u : ℝ) : ‖o.f (u : ℂ)‖ = 1 := by
    rw [show o.f (u : ℂ) = Complex.exp (w*Complex.I)*star z/z*((u : ℂ)-z)/((u : ℂ)-star z) from rfl]
    rw [norm_div,norm_mul,norm_div,norm_mul,Complex.norm_exp_ofReal_mul_I,norm_star,one_mul,div_self (norm_ne_zero_iff.2 hz0),one_mul]
    have he : (u : ℂ)-star z = star ((u : ℂ)-z) := by simp
    rw [he,norm_star,div_self (norm_ne_zero_iff.2 (hzn u))]
  have hreal (u : ℝ) (hu : u ∈ I) : (o.lift (u : ℂ)).re = 0 := by
    have he := congrArg norm (hLg.2.2 _ (huU u hu))
    rw [Complex.norm_exp,hnorm] at he
    exact (Real.exp_eq_one_iff _).1 he
  have hcis (u : ℝ) (hu : u ∈ I) : o.f (u : ℂ) = cis (o.lift (u : ℂ)).im := by
    rw [← hLg.2.2 _ (huU u hu)]
    unfold cis
    congr 1
    apply Complex.ext
    · change (o.lift (u : ℂ)).re = _
      simp [hreal u hu]
    · change (o.lift (u : ℂ)).im = _
      simp
  let A := fun u : ℝ => (o.dlift (u : ℂ)).im-(o.lift (u : ℂ)).im-π/2
  have hA : ContinuousOn A I := ((Complex.continuous_im.comp_continuousOn (hDg.1.continuousOn.comp
    Complex.continuous_ofReal.continuousOn huU)).sub (Complex.continuous_im.comp_continuousOn
    (hLg.1.continuousOn.comp Complex.continuous_ofReal.continuousOn huU))).sub continuousOn_const
  have hAint (u : ℝ) (hu : u ∈ I) : ∃ j : ℤ, A u = j*fullTurn := by
    obtain ⟨a,ha,he⟩ := opening_real_ratio_positive w v ρ z R x hzim u
    have hExp : Complex.exp (o.dlift (u : ℂ)-o.lift (u : ℂ)) = (a : ℂ)*Complex.I := by
      rw [Complex.exp_sub,hDg.2.2 _ (huU _ hu),hLg.2.2 _ (huU _ hu),he]
    have harg : ArgOf (π/2) ((a : ℂ)*Complex.I) := by
      have hci : cis (π/2) = Complex.I := by unfold cis; push_cast; exact Complex.exp_pi_div_two_mul_I
      refine ⟨mul_ne_zero (Complex.ofReal_ne_zero.2 ha.ne') Complex.I_ne_zero,?_⟩
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha,Complex.norm_I,mul_one,hci]
    have harg' := argOf_exp_im (o.dlift (u : ℂ)-o.lift (u : ℂ))
    rw [hExp,Complex.sub_im] at harg'
    exact ArcTurn.argOf_sub harg' harg
  have h0 : (0 : ℝ) ∈ I := ⟨by linarith,by linarith⟩
  have hA0 : A 0 = 0 := by
    change (o.dlift 0).im-(o.lift 0).im-π/2 = 0
    have hL0 : o.lift 0 = (w : ℂ)*Complex.I := hLg.2.1
    have hD0 : o.dlift 0 = (Real.log ‖deriv o.f 0‖ : ℂ)+((w : ℂ)+(π : ℂ)/2)*Complex.I := hDg.2.1
    rw [hL0,hD0]
    simp <;> ring
  intro u hu
  have he := connected_turn_constant (X := ℝ) (U := I) (d := A) isPreconnected_Ioo hA hAint hu h0
  rw [hA0] at he
  exact ⟨hreal _ hu,hcis _ hu,by dsimp [A] at he; linarith⟩

end IGBlueprint.Lib.N29_1
