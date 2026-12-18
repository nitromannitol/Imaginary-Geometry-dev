import IGBlueprint.Lib.N6_3Nest

/-! A family of plane homeomorphisms preserving the upper half-plane and its
real boundary. The horizontal width can grow with height while the genuine
base interval stays fixed. The upper-half-plane formula is smooth. -/

set_option autoImplicit false
noncomputable section

open Set Topology Complex

namespace IGBlueprint.Lib.N4_6Flare

open IGBlueprint

/-- Smooth upper-half-plane expression for a flared vertical rescaling. -/
def flare (c m h : ℝ) (z : ℂ) : ℂ :=
  ((c+(1+m*z.im)*z.re : ℝ) : ℂ) + ((h*z.im : ℝ) : ℂ)*I

theorem flare_re (c m h : ℝ) (z : ℂ) : (flare c m h z).re = c+(1+m*z.im)*z.re := by
  simp [flare]

theorem flare_im (c m h : ℝ) (z : ℂ) : (flare c m h z).im = h*z.im := by
  simp [flare]

theorem flare_real (c m h x : ℝ) : flare c m h x = ((c+x : ℝ) : ℂ) := by
  simp [flare]

theorem contDiff_flare (c m h : ℝ) : ContDiff ℝ ⊤ (flare c m h) := by
  unfold flare
  exact (Complex.ofRealCLM.contDiff.comp (contDiff_const.add
    ((contDiff_const.add (contDiff_const.mul Complex.imCLM.contDiff)).mul Complex.reCLM.contDiff))).add
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul Complex.imCLM.contDiff)).mul contDiff_const)

/-- Extend the upper-half-plane formula across the real line using the
absolute height. This is a global homeomorphism for nonnegative flare and
positive vertical scale. -/
def flareHomeo (c m h : ℝ) (hm : 0 ≤ m) (hh : 0 < h) : ℂ ≃ₜ ℂ where
  toFun z := ((c+(1+m*|z.im|)*z.re : ℝ) : ℂ) + ((h*z.im : ℝ) : ℂ)*I
  invFun z := (((z.re-c)/(1+m*|z.im/h|) : ℝ) : ℂ) + ((z.im/h : ℝ) : ℂ)*I
  left_inv z := by
    have hn : 1+m*|z.im| ≠ 0 := by positivity
    apply Complex.ext
    · simp only [add_re,ofReal_re,mul_re,ofReal_im,I_re,I_im,mul_zero,sub_zero,add_zero,add_im,mul_im,zero_add,mul_one]
      rw [mul_div_cancel_left₀ _ hh.ne']
      field_simp
      ring
    · simp only [add_im,ofReal_im,mul_im,ofReal_re,I_re,I_im,mul_one,mul_zero,add_zero,zero_add]
      exact mul_div_cancel_left₀ _ hh.ne'
  right_inv z := by
    have hn : 1+m*|z.im/h| ≠ 0 := by positivity
    apply Complex.ext
    · simp only [add_re,ofReal_re,mul_re,ofReal_im,I_re,I_im,mul_zero,sub_zero,add_zero,add_im,mul_im,zero_add,mul_one]
      field_simp [hn]
      ring
    · simp only [add_im,ofReal_im,mul_im,ofReal_re,I_re,I_im,mul_one,mul_zero,add_zero,zero_add]
      exact mul_div_cancel₀ _ hh.ne'
  continuous_toFun := by fun_prop
  continuous_invFun := by
    have hd : Continuous (fun z : ℂ => 1+m*|z.im/h|) := by fun_prop
    have hn : ∀ z : ℂ, 1+m*|z.im/h| ≠ 0 := fun _ => by positivity
    exact (continuous_ofReal.comp ((continuous_re.sub continuous_const).div hd hn)).add
      ((continuous_ofReal.comp (continuous_im.div_const h)).mul continuous_const)

theorem flareHomeo_eq {c m h : ℝ} {hm : 0 ≤ m} {hh : 0 < h} {z : ℂ} (hz : 0 ≤ z.im) :
    flareHomeo c m h hm hh z = flare c m h z := by
  change ((c+(1+m*|z.im|)*z.re : ℝ) : ℂ) + ((h*z.im : ℝ) : ℂ)*I = _
  rw [abs_of_nonneg hz]
  rfl

theorem flareHomeo_im (c m h : ℝ) (hm : 0 ≤ m) (hh : 0 < h) (z : ℂ) :
    (flareHomeo c m h hm hh z).im = h*z.im := by
  change (((c+(1+m*|z.im|)*z.re : ℝ) : ℂ) + ((h*z.im : ℝ) : ℂ)*I).im = _
  simp

theorem flareHomeo_H (c m h : ℝ) (hm : 0 ≤ m) (hh : 0 < h) :
    flareHomeo c m h hm hh '' H = H := by
  let F := flareHomeo c m h hm hh
  ext z
  constructor
  · rintro ⟨w,hw,rfl⟩
    change 0 < (F w).im
    rw [flareHomeo_im]
    exact mul_pos hh hw
  · intro hz
    refine ⟨F.symm z,?_,F.apply_symm_apply z⟩
    have he : (F (F.symm z)).im = z.im := congrArg Complex.im (F.apply_symm_apply z)
    rw [flareHomeo_im] at he
    change 0 < (F.symm z).im
    exact (pos_of_mul_pos_right (he ▸ hz) hh.le)

end IGBlueprint.Lib.N4_6Flare
