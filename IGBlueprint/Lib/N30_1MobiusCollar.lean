import IGBlueprint.Lib.N30_1Approach

/-! Möbius coordinates taking either side of a small real interval to a circular collar. -/

set_option autoImplicit false
noncomputable section

open Set Metric Topology Complex

namespace IGBlueprint.Lib.N30_1MobiusCollar

/-- The point `0` maps to `p` and a real interval maps to the circle through `p` centered at `a`.
The sign of `c` chooses which side of the circle receives the upper half-disk. -/
def collarMap (a p : ℂ) (c : ℝ) (z : ℂ) : ℂ :=
  a + (p - a) * ((1 + I * (c : ℂ) * z) / (1 - I * (c : ℂ) * z))

private theorem mul_ne_one_on_closedBall {c : ℝ} (hc : |c| < 1) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) : I * (c : ℂ) * z ≠ 1 := by
  intro h
  have hn := congrArg norm h
  rw [norm_mul, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs, norm_one] at hn
  have hle := mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hz) (abs_nonneg c)
  rw [hn, mul_one] at hle
  exact hc.not_ge hle

/-- The collar coordinate is holomorphic throughout the closed parameter disk. -/
theorem differentiableAt_collarMap {a p : ℂ} {c : ℝ} (hc : |c| < 1) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) : DifferentiableAt ℂ (collarMap a p c) z := by
  unfold collarMap
  have h := (differentiableAt_const (I * (c : ℂ))).mul (differentiableAt_id (𝕜 := ℂ) (x := z))
  exact (differentiableAt_const a).add ((differentiableAt_const (p - a)).mul
    (((differentiableAt_const (1 : ℂ)).add h).div ((differentiableAt_const (1 : ℂ)).sub h)
      (sub_ne_zero.mpr (mul_ne_one_on_closedBall hc hz).symm)))

/-- The Möbius coordinate is one-to-one on the closed parameter disk. -/
theorem injOn_collarMap {a p : ℂ} {c : ℝ} (hc : |c| < 1) (hc0 : c ≠ 0) (hp : p ≠ a) :
    InjOn (collarMap a p c) (closedBall (0 : ℂ) 1) := by
  intro x hx y hy h
  have hx0 := sub_ne_zero.mpr (mul_ne_one_on_closedBall hc hx).symm
  have hy0 := sub_ne_zero.mpr (mul_ne_one_on_closedBall hc hy).symm
  have hquot := (mul_left_cancel₀ (sub_ne_zero.mpr hp)) (add_left_cancel h)
  rw [div_eq_div_iff hx0 hy0] at hquot
  have hab : (2 : ℂ) * (I * (c : ℂ)) * (x - y) = 0 := by linear_combination hquot
  rcases mul_eq_zero.mp hab with h0 | h0
  · exact False.elim ((mul_ne_zero (by norm_num) (mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr hc0))) h0)
  · exact sub_eq_zero.mp h0

private theorem normSq_one_add_sub (z : ℂ) (c : ℝ) :
    ‖1 + I * (c : ℂ) * z‖ ^ 2 - ‖1 - I * (c : ℂ) * z‖ ^ 2 = -4 * c * z.im := by
  rw [N30_1Approach.norm_sq_eq, N30_1Approach.norm_sq_eq]
  simp [Complex.mul_re, Complex.mul_im]
  ring

/-- The sign of the imaginary coordinate determines the side of the target circle. -/
theorem side_collarMap {a p : ℂ} {c : ℝ} (hc : |c| < 1) (hp : p ≠ a) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) :
    (‖collarMap a p c z - a‖ < ‖p - a‖ ↔ 0 < c * z.im) ∧
    (‖collarMap a p c z - a‖ = ‖p - a‖ ↔ c * z.im = 0) ∧
    (‖p - a‖ < ‖collarMap a p c z - a‖ ↔ c * z.im < 0) := by
  have hd : 0 < ‖1 - I * (c : ℂ) * z‖ := norm_pos_iff.mpr
    (sub_ne_zero.mpr (mul_ne_one_on_closedBall hc hz).symm)
  have hp0 : 0 < ‖p - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp)
  have hb : ‖collarMap a p c z - a‖ =
      ‖p - a‖ * (‖1 + I * (c : ℂ) * z‖ / ‖1 - I * (c : ℂ) * z‖) := by
    rw [collarMap, add_sub_cancel_left, norm_mul, norm_div]
  let u := ‖1 + I * (c : ℂ) * z‖
  let v := ‖1 - I * (c : ℂ) * z‖
  have hsq : u ^ 2 - v ^ 2 = -4 * c * z.im := normSq_one_add_sub z c
  change 0 < v at hd
  have hu : 0 ≤ u := norm_nonneg _
  rw [hb]
  change (‖p - a‖ * (u / v) < ‖p - a‖ ↔ _) ∧
    (‖p - a‖ * (u / v) = ‖p - a‖ ↔ _) ∧ (‖p - a‖ < ‖p - a‖ * (u / v) ↔ _)
  constructor
  · constructor
    · intro h
      have hlt : u / v < 1 := (mul_lt_mul_iff_right₀ hp0).mp (by simpa using h)
      have := (sq_lt_sq₀ hu hd.le).mpr ((div_lt_one hd).mp hlt)
      linarith
    · intro h
      have hl : u < v := (sq_lt_sq₀ hu hd.le).mp (by linarith)
      simpa using (mul_lt_mul_iff_right₀ hp0).mpr ((div_lt_one hd).mpr hl)
  · constructor
    · constructor
      · intro h
        have he : u / v = 1 := mul_left_cancel₀ hp0.ne' (by simpa using h)
        have : u = v := (div_eq_one_iff_eq hd.ne').mp he
        rw [this, sub_self] at hsq
        linarith
      · intro h
        have he : u ^ 2 = v ^ 2 := by linarith
        have : u = v := le_antisymm (le_of_sq_le_sq he.le hd.le)
          (le_of_sq_le_sq he.ge hu)
        simp [this, hd.ne']
    · constructor
      · intro h
        have hlt : 1 < u / v := (mul_lt_mul_iff_right₀ hp0).mp (by simpa using h)
        have := (sq_lt_sq₀ hd.le hu).mpr ((one_lt_div hd).mp hlt)
        linarith
      · intro h
        have hl : v < u := (sq_lt_sq₀ hd.le hu).mp (by linarith)
        simpa using (mul_lt_mul_iff_right₀ hp0).mpr ((one_lt_div hd).mpr hl)

end IGBlueprint.Lib.N30_1MobiusCollar
