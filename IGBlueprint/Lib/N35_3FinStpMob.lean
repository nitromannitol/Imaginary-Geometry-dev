import IGBlueprint.Lib.N35_3FinStpDefs

/-!
# Node 35.3: automorphisms of the disk and their action on words

* `arg_key`: the argument of `1 - T d · cis (-x)` through the automorphism `T`.
* `harmonic_pull`: the mean of the moved word is the pulled mean minus the argument of the derivative.
* `lift_mono`: the action on lifted angles is strictly increasing and commutes with `2π`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N35_3

open IGBlueprint IGBlueprint.Lib

theorem cis_add35 (x y : ℝ) : cis (x + y) = cis x * cis y := by
  unfold cis; rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem star_cis35 (x : ℝ) : star (cis x) = cis (-x) := (N20_2.cis_neg_eq_conj x).symm

theorem cis_mul_neg35 (x : ℝ) : cis x * cis (-x) = 1 := by
  rw [← cis_add35, add_neg_cancel]; unfold cis; simp

theorem cis_turn35 (x : ℝ) (k : ℤ) : cis (x + 2*π*k) = cis x := by
  unfold cis
  rw [show ((x + 2*π*k : ℝ) : ℂ) * Complex.I = x*Complex.I + k*(2*π*Complex.I) by push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Points `1 + z` with `‖z‖ < 1` have argument of absolute value less than `π/2`. -/
theorem abs_arg_lt35 {z : ℂ} (hz : ‖z‖ < 1) : |(1 + z).arg| < π/2 := by
  refine Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl ?_)
  have h := (abs_le.1 (Complex.abs_re_le_norm z)).1
  rw [Complex.add_re, Complex.one_re]
  linarith

theorem one_add_ne35 {z : ℂ} (hz : ‖z‖ < 1) : 1 + z ≠ 0 := fun h => by
  have : z = -1 := by linear_combination h
  rw [this, norm_neg, norm_one] at hz
  exact lt_irrefl _ hz

theorem norm_star_mul35 {c d : ℂ} (hc : ‖c‖ < 1) (hd : ‖d‖ ≤ 1) : ‖star c * d‖ < 1 := by
  rw [norm_mul, norm_star]
  exact (mul_le_of_le_one_right (norm_nonneg _) hd).trans_lt hc

/-- `1 - ‖T d‖²` for the automorphism `T`. -/
theorem mob_norm35 (θ : ℝ) {c d : ℂ} (hc : ‖c‖ < 1) (hd : ‖d‖ ≤ 1) :
    1 - ‖mob35 θ c d‖^2 = (1-‖c‖^2)*(1-‖d‖^2)/‖1 + star c * d‖^2 := by
  have h0 := norm_ne_zero_iff.2 (one_add_ne35 (norm_star_mul35 hc hd))
  unfold mob35
  rw [norm_mul, Lib.norm_cis, one_mul, norm_div, div_pow, eq_div_iff (pow_ne_zero 2 h0), sub_mul,
    div_mul_cancel₀ _ (pow_ne_zero 2 h0), one_mul]
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
    Complex.one_re, Complex.one_im]
  ring

theorem mob_mem35 (θ : ℝ) {c d : ℂ} (hc : c ∈ D) (hd : d ∈ D) : mob35 θ c d ∈ D := by
  have hc' : ‖c‖ < 1 := mem_ball_zero_iff.1 hc
  have hd' : ‖d‖ < 1 := mem_ball_zero_iff.1 hd
  have h0 := norm_pos_iff.2 (one_add_ne35 (norm_star_mul35 hc' hd'.le))
  have h := mob_norm35 θ hc' hd'.le
  have h1 : 0 < (1-‖c‖^2)*(1-‖d‖^2)/‖1 + star c * d‖^2 := by
    refine div_pos (mul_pos ?_ ?_) (pow_pos h0 2)
    · nlinarith [norm_nonneg c]
    · nlinarith [norm_nonneg d]
  refine mem_ball_zero_iff.2 ?_
  rw [← h] at h1
  nlinarith [norm_nonneg (mob35 θ c d)]

theorem mob_closed35 (θ : ℝ) {c d : ℂ} (hc : c ∈ D) (hd : ‖d‖ ≤ 1) : ‖mob35 θ c d‖ ≤ 1 := by
  have hc' : ‖c‖ < 1 := mem_ball_zero_iff.1 hc
  have h := mob_norm35 θ hc' hd
  have h1 : 0 ≤ (1-‖c‖^2)*(1-‖d‖^2)/‖1 + star c * d‖^2 := by
    refine div_nonneg (mul_nonneg ?_ ?_) (by positivity)
    · nlinarith [norm_nonneg c]
    · nlinarith [norm_nonneg d]
  rw [← h] at h1
  nlinarith [norm_nonneg (mob35 θ c d)]

/-- The inverse automorphism. -/
def mobInv35 (θ : ℝ) (c : ℂ) : ℂ → ℂ := fun z => (cis (-θ) * z - c)/(1 - star c * (cis (-θ) * z))

theorem mobInv_eq35 (θ : ℝ) (c z : ℂ) : mobInv35 θ c z = mob35 0 (-c) (cis (-θ) * z) := by
  unfold mobInv35 mob35
  have h0 : cis 0 = 1 := by unfold cis; simp
  rw [h0, one_mul, star_neg]
  congr 1; ring

theorem mobInv_mem35 (θ : ℝ) {c z : ℂ} (hc : c ∈ D) (hz : z ∈ D) : mobInv35 θ c z ∈ D := by
  rw [mobInv_eq35]
  refine mob_mem35 0 (by simpa [D] using hc) ?_
  have hz' : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  exact mem_ball_zero_iff.2 (by rw [norm_mul, Lib.norm_cis, one_mul]; exact hz')

theorem mobInv_mob35 (θ : ℝ) {c d : ℂ} (hc : c ∈ D) (hd : ‖d‖ ≤ 1) : mobInv35 θ c (mob35 θ c d) = d := by
  have hc' : ‖c‖ < 1 := mem_ball_zero_iff.1 hc
  have h0 := one_add_ne35 (norm_star_mul35 hc' hd)
  have h1 := one_add_ne35 (z := -(star c * c)) (by
    rw [norm_neg]; exact norm_star_mul35 hc' hc'.le)
  have e : cis (-θ) * mob35 θ c d = (d + c)/(1 + star c * d) := by
    unfold mob35
    rw [← mul_assoc, mul_comm (cis (-θ)), cis_mul_neg35, one_mul]
  unfold mobInv35
  rw [e]
  have h2 : 1 - star c * ((d + c)/(1 + star c * d)) = (1 + -(star c * c))/(1 + star c * d) := by
    field_simp; ring
  rw [h2, div_eq_iff (div_ne_zero h1 h0), ← mul_left_inj' h0, sub_mul, div_mul_cancel₀ _ h0, mul_assoc,
    div_mul_cancel₀ _ h0]
  ring

theorem mob_mobInv35 (θ : ℝ) {c z : ℂ} (hc : c ∈ D) (hz : ‖z‖ ≤ 1) : mob35 θ c (mobInv35 θ c z) = z := by
  have hc' : ‖c‖ < 1 := mem_ball_zero_iff.1 hc
  set y := cis (-θ) * z with hy
  have hy1 : ‖y‖ ≤ 1 := by rw [hy, norm_mul, Lib.norm_cis, one_mul]; exact hz
  have h0 := one_add_ne35 (z := -(star c * y)) (by rw [norm_neg]; exact norm_star_mul35 hc' hy1)
  have h1 := one_add_ne35 (z := -(star c * c)) (by
    rw [norm_neg]; exact norm_star_mul35 hc' hc'.le)
  have h0' : 1 - star c * y ≠ 0 := by rwa [sub_eq_add_neg]
  have e : mobInv35 θ c z = (y - c)/(1 - star c * y) := rfl
  have h2 : 1 + star c * ((y - c)/(1 - star c * y)) = (1 + -(star c * c))/(1 - star c * y) := by
    field_simp; ring
  have h3 : (y - c)/(1 - star c * y) + c = y * (1 + -(star c * c))/(1 - star c * y) := by
    rw [← mul_left_inj' h0', add_mul, div_mul_cancel₀ _ h0', div_mul_cancel₀ _ h0']
    ring
  have hc1 : cis θ * y = z := by rw [hy, ← mul_assoc, cis_mul_neg35, one_mul]
  unfold mob35
  rw [e, h2, h3, div_div_div_cancel_right₀ h0', mul_div_assoc, div_self h1, mul_one, hc1]

theorem hasDerivAt_mob35 (θ : ℝ) {c d : ℂ} (hc : c ∈ D) (hd : d ∈ D) :
    HasDerivAt (mob35 θ c) (cis θ * ((1 - star c * c)/(1 + star c * d)^2)) d := by
  have hc' : ‖c‖ < 1 := mem_ball_zero_iff.1 hc
  have hd' : ‖d‖ < 1 := mem_ball_zero_iff.1 hd
  have h0 := one_add_ne35 (norm_star_mul35 hc' hd'.le)
  have h1 : HasDerivAt (fun y : ℂ => y + c) 1 d := (hasDerivAt_id d).add_const c
  have h2 : HasDerivAt (fun y : ℂ => 1 + star c * y) (star c) d := by
    simpa using ((hasDerivAt_id d).const_mul (star c)).const_add 1
  refine ((h1.div h2 h0).const_mul (cis θ)).congr_deriv ?_
  congr 2
  ring

/-- The argument of a mark through the automorphism. -/
theorem arg_key35 (θ : ℝ) {c d : ℂ} (hc : c ∈ D) (hd : d ∈ D) (x : ℝ) :
    2*(1 - mob35 θ c d * cis (-x)).arg =
      2*(1 - d * cis (-lift35 θ c x)).arg + (lift35 θ c x - x) + marg35 θ c d := by
  have hc' : ‖c‖ < 1 := mem_ball_zero_iff.1 hc
  have hd' : ‖d‖ < 1 := mem_ball_zero_iff.1 hd
  set y : ℂ := cis (x-θ) with hy
  have hyn : ‖y‖ = 1 := Lib.norm_cis _
  have hsy : star y = cis (-(x-θ)) := star_cis35 _
  have hyy : star y * y = 1 := by rw [hsy, mul_comm, hy]; exact cis_mul_neg35 _
  set b : ℂ := 1 - star c * y with hb
  have hcy : ‖-(star c * y)‖ < 1 := by rw [norm_neg]; exact norm_star_mul35 hc' hyn.le
  have hb0 : b ≠ 0 := by rw [hb, sub_eq_add_neg]; exact one_add_ne35 hcy
  have hsb : star b = 1 - c * star y := by rw [hb, star_sub, star_one, star_mul', star_star]
  have hsb0 : star b ≠ 0 := star_ne_zero.2 hb0
  have h0 := one_add_ne35 (norm_star_mul35 hc' hd'.le)
  -- the lifted angle
  have hl : cis (-lift35 θ c x) = star y * b/star b := by
    have h1 : cis (2*b.arg) * star b = b := by
      have := star_eq_cis b
      rw [this, mul_left_comm, cis_mul_neg35, mul_one]
    have h2 : -lift35 θ c x = -(x-θ) + 2*b.arg := by unfold lift35; rw [← hy, ← hb]; ring
    rw [h2, cis_add35, ← hsy, eq_div_iff hsb0, mul_assoc, h1]
  have hdl : ‖-(d * cis (-lift35 θ c x))‖ < 1 := by
    rw [norm_neg, norm_mul, Lib.norm_cis, mul_one]; exact hd'
  have hdl0 := one_add_ne35 hdl
  rw [← sub_eq_add_neg] at hdl0
  have hTx : ‖-(mob35 θ c d * cis (-x))‖ < 1 := by
    rw [norm_neg, norm_mul, Lib.norm_cis, mul_one]
    exact mem_ball_zero_iff.1 (mob_mem35 θ hc hd)
  have key : 1 - mob35 θ c d * cis (-x) = star b * (1 - d * cis (-lift35 θ c x))/(1 + star c * d) := by
    have h3 : cis θ * cis (-x) = star y := by rw [hsy, ← cis_add35]; congr 1; ring
    have h4 : mob35 θ c d * cis (-x) = (d + c)/(1 + star c * d) * star y := by
      unfold mob35
      rw [mul_right_comm, h3, mul_comm]
    rw [h4, hl, eq_div_iff h0, sub_mul, one_mul, mul_right_comm, div_mul_cancel₀ _ h0, mul_sub, mul_one,
      show star b * (d * (star y * b/star b)) = d * star y * b by field_simp, hsb, hb]
    linear_combination -(star c * d) * hyy
  have hang : ((1 - mob35 θ c d * cis (-x)).arg : Real.Angle) =
      ((-b.arg + (1 - d * cis (-lift35 θ c x)).arg - (1 + star c * d).arg : ℝ) : Real.Angle) := by
    rw [key, Complex.arg_div_coe_angle (mul_ne_zero hsb0 hdl0) h0,
      Complex.arg_mul_coe_angle hsb0 hdl0, Real.Angle.coe_sub, Real.Angle.coe_add, Real.Angle.coe_neg]
    congr 2
    rw [Complex.star_def, Complex.arg_conj_coe_angle]
  have b1 := abs_lt.1 (abs_arg_lt35 hTx)
  have b2 := abs_lt.1 (abs_arg_lt35 hcy)
  have b3 := abs_lt.1 (abs_arg_lt35 hdl)
  have b4 := abs_lt.1 (abs_arg_lt35 (norm_star_mul35 hc' hd'.le))
  rw [← sub_eq_add_neg] at b1 b2 b3
  rw [← hb] at b2
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hang
  have hpi := Real.pi_pos
  have k1 : (k : ℝ) < 1 := by nlinarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2, b4.1, b4.2]
  have k2 : (-1 : ℝ) < k := by nlinarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2, b4.1, b4.2]
  have k1' : k < 1 := by exact_mod_cast k1
  have k2' : -1 < k := by exact_mod_cast k2
  have k0 : k = 0 := by omega
  rw [k0, Int.cast_zero, mul_zero] at hk
  have h5 : lift35 θ c x - x = -θ - 2*b.arg := by unfold lift35; rw [← hy, ← hb]; ring
  rw [h5]
  unfold marg35
  linarith

/-- On the circle the automorphism is `lift35` backwards. -/
theorem cis_lift35 (θ : ℝ) {c : ℂ} (hc : c ∈ D) (x : ℝ) : mob35 θ c (cis (lift35 θ c x)) = cis x := by
  have hc' : ‖c‖ < 1 := mem_ball_zero_iff.1 hc
  have h : cis (lift35 θ c x) = mobInv35 θ c (cis x) := by
    set y : ℂ := cis (x-θ) with hy
    have hyn : ‖y‖ = 1 := Lib.norm_cis _
    have hsy : star y = cis (-(x-θ)) := star_cis35 _
    have hyy : star y * y = 1 := by rw [hsy, mul_comm, hy]; exact cis_mul_neg35 _
    set b : ℂ := 1 - star c * y with hb
    have hcy : ‖-(star c * y)‖ < 1 := by rw [norm_neg]; exact norm_star_mul35 hc' hyn.le
    have hb0 : b ≠ 0 := by rw [hb, sub_eq_add_neg]; exact one_add_ne35 hcy
    have hsb : star b = 1 - c * star y := by rw [hb, star_sub, star_one, star_mul', star_star]
    have h1 : cis (-(2*b.arg)) * b = star b := by rw [star_eq_cis, mul_comm]
    have h2 : lift35 θ c x = (x-θ) + -(2*b.arg) := by unfold lift35; rw [← hy, ← hb]; ring
    have h3 : cis (-θ) * cis x = y := by rw [hy, ← cis_add35]; congr 1; ring
    unfold mobInv35
    rw [h3, ← hb, eq_div_iff hb0, h2, cis_add35, ← hy, mul_assoc, h1, hsb]
    linear_combination (-c) * hyy
  rw [h, mob_mobInv35 θ hc (Lib.norm_cis x).le]

end IGBlueprint.Lib.N35_3
