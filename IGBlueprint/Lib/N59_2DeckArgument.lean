import IGBlueprint.Lib.N5_3LiftDivide
import IGBlueprint.Lib.N5_3LiftEdge

set_option autoImplicit false
noncomputable section
open Set Topology Complex
namespace IGBlueprint.Lib.N59_2
open N4_2 N5_3LiftDivide N5_3LiftEdge

theorem real_fractional_den_ne (t : ℝ) {z : ℂ} (hz : z∈H) : 1-(t:ℂ)*z≠0 := by
  intro h
  have him := congrArg Complex.im h
  simp only [sub_im,one_im,mul_im,ofReal_re,ofReal_im,zero_mul,add_zero,zero_sub,zero_im,neg_eq_zero] at him
  have ht : t=0 := (mul_eq_zero.1 him).resolve_right (ne_of_gt (show 0<z.im from hz))
  simp [ht] at h

theorem real_fractional_mem_H (t : ℝ) {z : ℂ} (hz : z∈H) : z/(1-(t:ℂ)*z)∈H := by
  change 0<(z/(1-(t:ℂ)*z)).im
  rw [div_im,← sub_div]
  have he : z.im*(1-(t:ℂ)*z).re-z.re*(1-(t:ℂ)*z).im=z.im := by
    simp only [sub_re,one_re,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,sub_im,one_im,mul_im,add_zero,zero_sub]
    ring
  rw [he]
  exact div_pos (show 0<z.im from hz) (normSq_pos.mpr (real_fractional_den_ne t hz))

/-- The real fractional shift preserves the exact argument identity on the upper half-plane. -/
theorem real_fractional_arg (t : ℝ) {z : ℂ} (hz : z∈H) :
    (z/(1-(t:ℂ)*z)).arg=z.arg-(1-(t:ℂ)*z).arg := by
  have hZ : z≠0 := fun h => by simpa [h,H,QuantumZipper.H] using hz
  have hD := real_fractional_den_ne t hz
  have hM := real_fractional_mem_H t hz
  apply eq_of_argOf_of_abs_sub_lt (argOf_arg (div_ne_zero hZ hD)) (argOf_quotient (argOf_arg hZ) (argOf_arg hD))
  have h1 := arg_nonneg_iff.2 (le_of_lt (show 0<z.im from hz))
  have h2 := arg_lt_pi_iff.2 (Or.inr (ne_of_gt (show 0<z.im from hz)))
  have h3 := arg_nonneg_iff.2 (le_of_lt (show 0<(z/(1-(t:ℂ)*z)).im from hM))
  have h4 := arg_lt_pi_iff.2 (Or.inr (ne_of_gt (show 0<(z/(1-(t:ℂ)*z)).im from hM)))
  rw [abs_lt]
  constructor <;> linarith [neg_pi_lt_arg (1-(t:ℂ)*z),arg_le_pi (1-(t:ℂ)*z)]

/-- An integral shift of the reciprocal coordinate changes the exponential-cover lift by a literal full turn. -/
theorem deck_argument_change (n : ℤ) {z : ℂ} (hz : z∈H) :
    let t := 2*Real.pi*(n:ℝ)
    let w := z/(1-(t:ℂ)*z)
    Real.pi-2*w.arg+(-I/w).im-2*(1-exp (-I/w)).arg-2*(1-(t:ℂ)*z).arg =
      Real.pi-2*z.arg+(-I/z).im-2*(1-exp (-I/z)).arg+t := by
  intro t w
  have hZ : z≠0 := fun h => by simpa [h,H,QuantumZipper.H] using hz
  have hD := real_fractional_den_ne t hz
  have hT : -I/w=-I/z+(t:ℂ)*I := by dsimp [w];field_simp [hZ,hD];ring
  have hE : exp (-I/w)=exp (-I/z) := by
    rw [hT,exp_add]
    have he : exp ((t:ℂ)*I)=1 := by
      dsimp [t]
      push_cast
      rw [show (2*(Real.pi:ℂ)*(n:ℂ))*I=(n:ℂ)*(2*(Real.pi:ℂ)*I) by ring]
      exact exp_int_mul_two_pi_mul_I n
    rw [he,mul_one]
  have hArg : w.arg=z.arg-(1-(t:ℂ)*z).arg := real_fractional_arg t hz
  rw [hArg,hE,hT]
  simp only [add_im,mul_im,ofReal_re,ofReal_im,I_re,I_im,mul_one,zero_mul,add_zero]
  ring

/-- A real translation in the reciprocal coordinate induces the fractional
map on the upper half-plane, with unchanged zero end. -/
theorem reciprocal_shift_value (t : ℝ) {z : ℂ} (hz : z∈H) :
    (exchange ∘ translate (t:ℂ) ∘ exchange) (pt z)=pt (z/(1-(t:ℂ)*z)) := by
  have hZ : z≠0 := fun e => by simpa [e,H,QuantumZipper.H] using hz
  have hD := real_fractional_den_ne t hz
  have hT : -z⁻¹+(t:ℂ)≠0 := by
    intro h
    apply hD
    have he := congrArg (fun q : ℂ => q*z) h
    simp only [add_mul,neg_mul,inv_mul_cancel₀ hZ,zero_mul] at he
    linear_combination -he
  unfold exchange invert dilation translate atInfinity
  simp only [Function.comp_apply,pt,OnePoint.elim_some,if_neg hZ,OnePoint.map_some,ofReal_neg,ofReal_one,neg_one_mul,if_neg hT]
  congr 1
  field_simp [hZ,hD,hT] <;> ring
  rw [show -1+z*(t:ℂ)=-(1-z*(t:ℂ)) by ring,inv_neg,neg_neg]

theorem reciprocal_shift_mem_half (t : ℝ) :
    MapsTo (exchange ∘ translate (t:ℂ) ∘ exchange) half half := by
  rintro _ ⟨z,hz,rfl⟩
  rw [reciprocal_shift_value t hz]
  exact ⟨_,real_fractional_mem_H t hz,rfl⟩

end IGBlueprint.Lib.N59_2
