import IGBlueprint.Lib.N59_2DeckArgument

set_option autoImplicit false
noncomputable section
open Complex Set Topology
namespace IGBlueprint.Lib.N59_2

/-- A real fractional-linear chart under the vertical bank rescaling.
The formula extends smoothly even at zero strip height away from its pole. -/
theorem rescaled_fractional_value (a b c d r : ℝ) (z : ℂ) (hr : r≠0)
    (hden : (c:ℂ)*((z.re:ℂ)+(r*z.im:ℝ)*I)+d≠0) :
    let v := (z.re:ℂ)+(r*z.im:ℝ)*I
    let q := ((a:ℂ)*v+b)/((c:ℂ)*v+d)
    (q.re:ℂ)+(q.im/r:ℝ)*I =
      (((a*z.re+b)*(c*z.re+d)+a*c*(r*z.im)^2)/((c*z.re+d)^2+c^2*(r*z.im)^2):ℝ) +
      (((a*d-b*c)*z.im)/((c*z.re+d)^2+c^2*(r*z.im)^2):ℝ)*I := by
  let v : ℂ := (z.re:ℂ)+(r*z.im:ℝ)*I
  let A : ℂ := (a:ℂ)*v+b
  let B : ℂ := (c:ℂ)*v+d
  have hAre : A.re=a*z.re+b := by simp [A,v,mul_re,mul_im]
  have hAim : A.im=a*(r*z.im) := by simp [A,v,mul_re,mul_im]
  have hBre : B.re=c*z.re+d := by simp [B,v,mul_re,mul_im]
  have hBim : B.im=c*(r*z.im) := by simp [B,v,mul_re,mul_im]
  have hN : normSq B=(c*z.re+d)^2+c^2*(r*z.im)^2 := by
    rw [normSq_apply,hBre,hBim]
    ring
  have hD : (c*z.re+d)^2+c^2*(r*z.im)^2≠0 := hN ▸ (normSq_pos.mpr hden).ne'
  change (((A/B).re:ℂ)+((A/B).im/r:ℝ)*I)=_
  apply Complex.ext
  · simp only [add_re,ofReal_re,mul_re,ofReal_im,I_re,I_im,mul_zero,zero_mul,sub_zero,add_zero]
    rw [div_re,hAre,hAim,hBre,hBim,hN]
    field_simp [hD] <;> ring
  · simp only [add_im,ofReal_im,mul_im,ofReal_re,I_re,I_im,mul_one,mul_zero,add_zero,zero_add,zero_mul]
    rw [div_im,hAre,hAim,hBre,hBim,hN]
    field_simp [hD,hr] <;> ring

end IGBlueprint.Lib.N59_2
