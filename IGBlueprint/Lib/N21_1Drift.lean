import IGBlueprint.Lib.N21_1

set_option autoImplicit false
noncomputable section

open Complex

namespace IGBlueprint.Lib.N21_1

open IGBlueprint

/-! Node 21.1, deterministic drift cancellation in the field martingale (printed proof:
"Both `R² - 2xQ'(x)` and every bracket equal one by substitution"). With `Q = radQ`,
`x = g e^{-iw}`, `y_j = g e^{-iv_j} = s x` and `s = e^{i(w-v_j)}`, the cotangent factor is
`i cot((w-v_j)/2) = (1+s)/(1-s)`. -/

theorem radQ_sq_sub (x : ℂ) (hx : x ≠ 1) : radQ x ^ 2 - 2 * x * (2 / (1 - x) ^ 2) = 1 := by
  have h : (1 - x) ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  unfold radQ
  field_simp
  ring

theorem radQ_bracket (x s : ℂ) (hx : x ≠ 1) (hy : s * x ≠ 1) (hs : s ≠ 1) :
    radQ x * radQ (s * x) + (1 + s) / (1 - s) * (radQ (s * x) - radQ x) = 1 := by
  have h1 : (1 - x) ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  have h2 : (1 - s * x) ≠ 0 := sub_ne_zero.mpr (Ne.symm hy)
  have h3 : (1 - s) ≠ 0 := sub_ne_zero.mpr (Ne.symm hs)
  have h2' : (1 - x * s) ≠ 0 := by rw [mul_comm]; exact h2
  unfold radQ
  field_simp
  ring

/-- The cotangent factor: `i cot(θ/2) = (1 + e^{iθ})/(1 - e^{iθ})` off the zeros. -/
theorem I_cot_half (θ : ℝ) (h : cis θ ≠ 1) :
    I * (Real.cot (θ / 2) : ℂ) = (1 + cis θ) / (1 - cis θ) := by
  have hs : Real.sin (θ / 2) ≠ 0 := by
    intro hs
    apply h
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hs
    rw [cis_eq_one_iff]
    exact ⟨k, by linarith⟩
  have hd : (1 - cis θ) ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  rw [eq_div_iff hd, Real.cot_eq_cos_div_sin]
  set c := Real.cos (θ / 2)
  set s := Real.sin (θ / 2)
  have hcos : Real.cos θ = c ^ 2 - s ^ 2 := by
    rw [show θ = 2 * (θ / 2) by ring, Real.cos_two_mul]
    nlinarith [Real.sin_sq_add_cos_sq (θ / 2)]
  have hsin : Real.sin θ = 2 * s * c := by
    rw [show θ = 2 * (θ / 2) by ring, Real.sin_two_mul]
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    have := Real.sin_sq_add_cos_sq (θ / 2)
    linarith
  apply Complex.ext
  · simp only [cis, mul_re, I_re, I_im, ofReal_re, ofReal_im, sub_re, one_re,
      exp_ofReal_mul_I_re, sub_im, one_im, exp_ofReal_mul_I_im, add_re, mul_im, add_im]
    rw [hcos, hsin]
    field_simp
    linear_combination s * hcs
  · simp only [cis, mul_re, I_re, I_im, ofReal_re, ofReal_im, sub_re, one_re,
      exp_ofReal_mul_I_re, sub_im, one_im, exp_ofReal_mul_I_im, add_re, mul_im, add_im]
    rw [hcos, hsin]
    field_simp
    linear_combination (-c) * hcs

end IGBlueprint.Lib.N21_1
