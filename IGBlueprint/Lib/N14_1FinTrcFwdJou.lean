import IGBlueprint.Lib.N14_1FinTrcFwdLen

/-!
# The forward comparison: Joukowski coordinates

`J w = (w + 1/w) / 2` takes the exterior `Ex` of the unit half disc onto the closed upper half plane, and the half circle onto
`[-1, 1]`. `R` is the inverse, by two square roots, so it is continuous up to the boundary. `Sh T` is the multiplication by
`exp T` in the coordinate `w`: it takes the upper half plane onto the part outside an ellipse with the foci `-1`, `1`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N14_1FinTrcFwd

/-- The square root, on the closed upper half plane. -/
def rt (z : ℂ) : ℂ := z ^ (((2 : ℕ) : ℂ)⁻¹)

theorem rt_sq (z : ℂ) : rt z ^ 2 = z := Complex.cpow_nat_inv_pow z two_ne_zero

theorem rt_exp {z : ℂ} (h0 : z ≠ 0) : rt z = Complex.exp (Complex.log z / 2) := by
  unfold rt; rw [Complex.cpow_def_of_ne_zero h0]; congr 1

theorem rt_quad {z : ℂ} (hz : 0 ≤ z.im) : 0 ≤ (rt z).re ∧ 0 ≤ (rt z).im := by
  by_cases h0 : z = 0
  · have : rt z = 0 := by have := rt_sq z; rw [h0] at this ⊢; exact pow_eq_zero_iff two_ne_zero |>.1 this
    rw [this]; simp
  · have h1 := Complex.arg_nonneg_iff.2 hz
    have h2 := Complex.arg_le_pi z
    have e1 : (Complex.log z / 2).im = z.arg / 2 := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by simp, Complex.div_ofReal_im, Complex.log_im]
    rw [rt_exp h0, Complex.exp_re, Complex.exp_im, e1]
    exact ⟨mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩),
      mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))⟩

theorem rt_cont : ContinuousOn rt {z : ℂ | 0 ≤ z.im} := by
  intro z hz
  by_cases h0 : z = 0
  · subst h0
    exact (Complex.continuousAt_cpow_const_of_re_pos (Or.inl le_rfl) (by norm_num)).continuousWithinAt
  · have h1 : ContinuousWithinAt Complex.log {z : ℂ | 0 ≤ z.im} z := by
      by_cases h2 : z ∈ Complex.slitPlane
      · exact (continuousAt_clog h2).continuousWithinAt
      · rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at h2
        have h3 : z.re < 0 := lt_of_le_of_ne h2.1 fun e => h0 (Complex.ext e h2.2)
        exact Complex.continuousWithinAt_log_of_re_neg_of_im_zero h3 h2.2
    have h2 : ContinuousWithinAt (fun z => Complex.exp (Complex.log z / 2)) {z : ℂ | 0 ≤ z.im} z :=
      Complex.continuous_exp.continuousAt.comp_continuousWithinAt (h1.div_const 2)
    refine h2.congr_of_eventuallyEq ?_ (rt_exp h0)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds h0)] with w hw using rt_exp hw

theorem rt_diff {z : ℂ} (hz : 0 < z.im) : DifferentiableAt ℂ rt z :=
  (differentiableAt_id.cpow_const (Or.inr hz.ne') : DifferentiableAt ℂ (fun z : ℂ => id z ^ (((2 : ℕ) : ℂ)⁻¹)) z)

/-- The Joukowski map. -/
def J (w : ℂ) : ℂ := (w + w⁻¹) / 2

/-- The closed exterior of the unit half disc. -/
def Ex : Set ℂ := {w | 1 ≤ ‖w‖ ∧ 0 ≤ w.im}

theorem Ex.ne {w : ℂ} (h : w ∈ Ex) : w ≠ 0 := fun e => by have := h.1; rw [e, norm_zero] at this; linarith

theorem J_im (w : ℂ) : (J w).im = w.im * (1 - (‖w‖ ^ 2)⁻¹) / 2 := by
  unfold J
  rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by simp, Complex.div_ofReal_im, Complex.add_im, Complex.inv_im, Complex.normSq_eq_norm_sq]
  ring

theorem inv_le {w : ℂ} (h : 1 ≤ ‖w‖) : (‖w‖ ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ h)

theorem J_up {w : ℂ} (h : w ∈ Ex) : 0 ≤ (J w).im := by
  rw [J_im]
  have := inv_le h.1
  have := mul_nonneg h.2 (sub_nonneg.2 this)
  linarith

theorem J_pos {w : ℂ} (h : w ∈ Ex) : 0 < (J w).im ↔ 1 < ‖w‖ ∧ 0 < w.im := by
  rw [J_im]
  constructor
  · intro h1
    have h2 : 0 < w.im * (1 - (‖w‖ ^ 2)⁻¹) := by linarith
    have h3 := inv_le h.1
    refine ⟨h.1.lt_of_ne fun e => ?_, h.2.lt_of_ne fun e => ?_⟩
    · rw [← e] at h2; simp at h2
    · rw [← e] at h2; simp at h2
  · rintro ⟨h1, h2⟩
    have h3 : (‖w‖ ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ h1 two_ne_zero)
    have := mul_pos h2 (sub_pos.2 h3)
    linarith

theorem J_inj : InjOn J Ex := by
  intro w hw v hv h
  have h0 := Ex.ne hw
  have h1 := Ex.ne hv
  have h2 : (w - v) * (w * v - 1) = 0 := by
    unfold J at h
    field_simp at h
    linear_combination h
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact sub_eq_zero.1 h3
  · have h4 : w * v = 1 := sub_eq_zero.1 h3
    have h5 : ‖w‖ * ‖v‖ = 1 := by rw [← norm_mul, h4, norm_one]
    have h6 : ‖w‖ = 1 := by nlinarith [hw.1, hv.1]
    have h7 : v = w⁻¹ := by field_simp; linear_combination h4
    have h8 : v.im = -w.im := by
      rw [h7, Complex.inv_im, Complex.normSq_eq_norm_sq, h6]; simp
    have h9 : w.im = 0 := by linarith [hw.2, hv.2]
    rw [h7]
    apply Complex.ext
    · rw [Complex.inv_re, Complex.normSq_eq_norm_sq, h6]; simp
    · rw [Complex.inv_im, h9]; simp

/-- The inverse of the Joukowski map. -/
def R (z : ℂ) : ℂ := (rt (z - 1) + rt (z + 1)) ^ 2 / 2

theorem R_inv (z : ℂ) : R z * ((rt (z + 1) - rt (z - 1)) ^ 2 / 2) = 1 := by
  unfold R
  have h1 := rt_sq (z - 1)
  have h2 := rt_sq (z + 1)
  have h3 : rt (z + 1) ^ 2 - rt (z - 1) ^ 2 = 2 := by rw [h1, h2]; ring
  calc _ = (rt (z + 1) ^ 2 - rt (z - 1) ^ 2) ^ 2 / 4 := by ring
    _ = 1 := by rw [h3]; norm_num

theorem J_R (z : ℂ) : J (R z) = z := by
  have h0 : (R z)⁻¹ = (rt (z + 1) - rt (z - 1)) ^ 2 / 2 := inv_eq_of_mul_eq_one_right (R_inv z)
  unfold J
  rw [h0]
  unfold R
  linear_combination (1 / 2 : ℂ) * rt_sq (z - 1) + (1 / 2 : ℂ) * rt_sq (z + 1)

theorem R_mem {z : ℂ} (hz : 0 ≤ z.im) : R z ∈ Ex := by
  obtain ⟨a1, a2⟩ := rt_quad (z := z - 1) (by simpa using hz)
  obtain ⟨b1, b2⟩ := rt_quad (z := z + 1) (by simpa using hz)
  set a := rt (z - 1)
  set b := rt (z + 1)
  have h1 : ‖b - a‖ ^ 2 ≤ ‖a + b‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im]
    nlinarith [mul_nonneg a1 b1, mul_nonneg a2 b2]
  have h2 : ‖a + b‖ ^ 2 / 2 * (‖b - a‖ ^ 2 / 2) = 1 := by
    have := congrArg norm (R_inv z)
    unfold R at this
    rwa [norm_mul, norm_div, norm_div, norm_pow, norm_pow, norm_one, Complex.norm_two] at this
  have h3 : ‖R z‖ = ‖a + b‖ ^ 2 / 2 := by unfold R; rw [norm_div, norm_pow, Complex.norm_two]
  refine ⟨?_, ?_⟩
  · rw [h3]
    have h4 := sq_nonneg ‖b - a‖
    have h5 := sq_nonneg ‖a + b‖
    nlinarith
  · unfold R
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by simp, Complex.div_ofReal_im, sq, Complex.mul_im, Complex.add_re, Complex.add_im]
    have := mul_nonneg (add_nonneg a1 b1) (add_nonneg a2 b2)
    linarith

theorem R_J {w : ℂ} (hw : w ∈ Ex) : R (J w) = w := J_inj (R_mem (J_up hw)) hw (J_R _)

theorem R_cont : ContinuousOn R {z : ℂ | 0 ≤ z.im} := by
  have h1 : ContinuousOn (fun z : ℂ => rt (z - 1)) {z : ℂ | 0 ≤ z.im} :=
    rt_cont.comp (by fun_prop) fun z hz => by simpa using hz
  have h2 : ContinuousOn (fun z : ℂ => rt (z + 1)) {z : ℂ | 0 ≤ z.im} :=
    rt_cont.comp (by fun_prop) fun z hz => by simpa using hz
  exact ((h1.add h2).pow 2).div_const 2

theorem R_diff {z : ℂ} (hz : 0 < z.im) : DifferentiableAt ℂ R z := by
  have h1 : DifferentiableAt ℂ (fun z : ℂ => rt (z - 1)) z :=
    (rt_diff (z := z - 1) (by simpa using hz)).comp z (differentiableAt_id.sub_const 1)
  have h2 : DifferentiableAt ℂ (fun z : ℂ => rt (z + 1)) z :=
    (rt_diff (z := z + 1) (by simpa using hz)).comp z (differentiableAt_id.add_const 1)
  exact ((h1.add h2).pow 2).div_const 2

theorem R_big {z : ℂ} (hz : 0 ≤ z.im) : ‖z‖ ≤ ‖R z‖ := by
  have h := (R_mem hz).1
  have h1 : ‖z‖ ≤ (‖R z‖ + ‖R z‖⁻¹) / 2 := by
    conv_lhs => rw [← J_R z]
    unfold J
    rw [norm_div, Complex.norm_two, ← norm_inv]
    exact div_le_div_of_nonneg_right (norm_add_le _ _) zero_le_two
  have h2 : ‖R z‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h
  linarith

/-! ### The shift -/

/-- The shift in Joukowski coordinates. -/
def Sh (T : ℝ) (z : ℂ) : ℂ := J (Real.exp T * R z)

variable {T : ℝ}

theorem grow (hT : 0 ≤ T) {w : ℂ} (hw : w ∈ Ex) : (Real.exp T : ℂ) * w ∈ Ex ∧ ‖(Real.exp T : ℂ) * w‖ = Real.exp T * ‖w‖ := by
  have h1 : ‖(Real.exp T : ℂ) * w‖ = Real.exp T * ‖w‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have h2 : 1 ≤ Real.exp T := Real.one_le_exp hT
  refine ⟨⟨by rw [h1]; nlinarith [hw.1], ?_⟩, h1⟩
  rw [Complex.im_ofReal_mul]; exact mul_nonneg (Real.exp_pos _).le hw.2

theorem Sh_up (hT : 0 ≤ T) {z : ℂ} (hz : 0 ≤ z.im) : 0 ≤ (Sh T z).im := J_up (grow hT (R_mem hz)).1

theorem R_Sh (hT : 0 ≤ T) {z : ℂ} (hz : 0 ≤ z.im) : R (Sh T z) = Real.exp T * R z := R_J (grow hT (R_mem hz)).1

theorem Sh_inj (hT : 0 ≤ T) : InjOn (Sh T) {z : ℂ | 0 ≤ z.im} := fun z hz v hv h => by
  have h1 := R_Sh hT hz
  rw [h, R_Sh hT hv] at h1
  have h2 := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (Real.exp_pos T).ne') h1
  rw [← J_R z, ← J_R v, h2]

theorem Sh_cont (hT : 0 ≤ T) : ContinuousOn (Sh T) {z : ℂ | 0 ≤ z.im} := by
  have h1 : ContinuousOn (fun z => (Real.exp T : ℂ) * R z) {z : ℂ | 0 ≤ z.im} := continuousOn_const.mul R_cont
  exact (h1.add (h1.inv₀ fun z hz => Ex.ne (grow hT (R_mem hz)).1)).div_const 2

theorem Sh_diff (hT : 0 ≤ T) {z : ℂ} (hz : 0 < z.im) : DifferentiableAt ℂ (Sh T) z := by
  have h1 : DifferentiableAt ℂ (fun z => (Real.exp T : ℂ) * R z) z := (R_diff hz).const_mul _
  exact (h1.add (h1.inv (Ex.ne (grow hT (R_mem hz.le)).1))).div_const 2

theorem Sh_big (hT : 0 ≤ T) {z : ℂ} (hz : 0 ≤ z.im) : (‖z‖ - 1) / 2 ≤ ‖Sh T z‖ := by
  obtain ⟨h1, h2⟩ := grow hT (R_mem hz)
  have h3 := R_big hz
  have h4 : 1 ≤ Real.exp T := Real.one_le_exp hT
  unfold Sh J
  rw [norm_div, Complex.norm_two]
  refine div_le_div_of_nonneg_right ?_ zero_le_two
  have h5 := norm_sub_le ((Real.exp T : ℂ) * R z + ((Real.exp T : ℂ) * R z)⁻¹) ((Real.exp T : ℂ) * R z)⁻¹
  rw [add_sub_cancel_right, h2, norm_inv, h2] at h5
  have h6 : (Real.exp T * ‖R z‖)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by rw [← h2]; exact h1.1)
  have h7 : ‖z‖ ≤ Real.exp T * ‖R z‖ := h3.trans (by nlinarith [norm_nonneg (R z)])
  linarith

/-- **The image of the shift**: the points outside an ellipse. -/
theorem Sh_image (hT : 0 ≤ T) {z : ℂ} (hz : 0 ≤ z.im) : (∃ v : ℂ, 0 ≤ v.im ∧ Sh T v = z) ↔ Real.exp T ≤ ‖R z‖ := by
  have hE := Real.exp_pos T
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [R_Sh hT hv, (grow hT (R_mem hv)).2]
    nlinarith [(R_mem hv).1]
  · intro h
    have h1 : (Real.exp T : ℂ)⁻¹ * R z ∈ Ex := by
      refine ⟨?_, ?_⟩
      · rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hE.le, ← div_eq_inv_mul, one_le_div hE]; exact h
      · rw [← Complex.ofReal_inv, Complex.im_ofReal_mul]
        exact mul_nonneg (inv_pos.2 hE).le (R_mem hz).2
    refine ⟨J ((Real.exp T : ℂ)⁻¹ * R z), J_up h1, ?_⟩
    unfold Sh
    rw [R_J h1, mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.2 hE.ne'), J_R]

/-- The open half plane goes to the points strictly outside the ellipse and off the line. -/
theorem Sh_pos (hT : 0 < T) {z : ℂ} (hz : 0 ≤ z.im) : 0 < z.im ↔ 0 < (Sh T z).im ∧ Real.exp T < ‖R (Sh T z)‖ := by
  have h1 := R_mem hz
  have h2 := grow hT.le h1
  have hE := Real.exp_pos T
  have h3 : 1 < Real.exp T := Real.one_lt_exp_iff.2 hT
  rw [R_Sh hT.le hz, h2.2]
  have h4 := J_pos h1
  have h5 := J_pos h2.1
  rw [J_R] at h4
  rw [h4, show (Sh T z).im = (J (Real.exp T * R z)).im from rfl, h5, h2.2, Complex.im_ofReal_mul]
  constructor
  · rintro ⟨a1, a2⟩
    exact ⟨⟨by nlinarith, mul_pos hE a2⟩, by nlinarith⟩
  · rintro ⟨⟨-, a1⟩, a2⟩
    exact ⟨by by_contra h; nlinarith [not_lt.1 h], (mul_pos_iff_of_pos_left hE).1 a1⟩

end IGBlueprint.Lib.N14_1FinTrcFwd
