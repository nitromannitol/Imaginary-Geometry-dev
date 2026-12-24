import IGBlueprint.Lib.N72_0FinJrb
import IGBlueprint.Lib.N72_5FinFid

/-!
# Node 72.7, `StartStep`: the opening in turns

`op U x R` is the opening of 72.0 with the pole `x + i`, for a word which starts at `0`. `tT x y` is the point `y` of the half-plane in turns: `exp (2 π i tT) = f` (`tT_exp`).
`aT` is the argument of its derivative, zero on the line (`aT_lift`, `aT_real`). `tT` is small (`tT_le`), symmetric, injective, and its inverse is `inv` (`tT_inv`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped ComplexConjugate Real NNReal

namespace IGBlueprint.Lib.N72_7Fin.Fst

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N24_1Fin
open IGBlueprint.Lib.N72_0Fin.Loj (op op_im norm_op_z norm_inv_lt)

variable {U : CircleWord} {x R : ℝ} {y : ℂ}

/-- The pole. -/
def zP (x : ℝ) : ℂ := (x : ℂ) + Complex.I

theorem zP_norm (x : ℝ) : 1 ≤ ‖zP x‖ := by
  have := Complex.abs_im_le_norm (zP x)
  simpa [zP] using this

theorem zP_ne (x : ℝ) : zP x ≠ 0 := norm_pos_iff.1 (one_pos.trans_le (zP_norm x))

theorem zP_conj_norm (x : ℝ) : 1 ≤ ‖conj (zP x)‖ := by rw [Complex.norm_conj]; exact zP_norm x

theorem zP_conj_ne (x : ℝ) : conj (zP x) ≠ 0 := norm_pos_iff.1 (one_pos.trans_le (zP_conj_norm x))

/-- The logarithm of the opening chart. -/
def lT (x : ℝ) (y : ℂ) : ℂ := poleLog (zP x) y - poleLog (conj (zP x)) y

/-- The point in turns. -/
def tT (x : ℝ) (y : ℂ) : ℂ := lT x y / (2 * π * Complex.I)

/-- The argument of the derivative of `tT`. -/
def aT (x : ℝ) (y : ℂ) : ℝ := -(poleLog (zP x) y + poleLog (conj (zP x)) y).im

theorem two_pi_I_ne : (2 * π * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]

theorem tT_mul (x : ℝ) (y : ℂ) : 2 * π * Complex.I * tT x y = lT x y := by unfold tT; rw [mul_div_cancel₀ _ two_pi_I_ne]

theorem one_sub_ne {a : ℂ} (ha : 1 ≤ ‖a‖) (hy : ‖y‖ < 1) : 1 - y / a ≠ 0 := fun h => by
  have ha0 : a ≠ 0 := norm_pos_iff.1 (one_pos.trans_le ha)
  have h1 : y = a := by have := sub_eq_zero.1 h; rw [eq_div_iff ha0] at this; linear_combination -this
  rw [h1] at hy; linarith

/-- **The chart in turns.** -/
theorem tT_exp (h : U.w = 0) (hy : ‖y‖ < 1) : Complex.exp (2 * π * Complex.I * tT x y) = (op U x R).f y := by
  have h1 := one_sub_ne (zP_norm x) hy
  have h2 := one_sub_ne (zP_conj_norm x) hy
  rw [tT_mul, lT, Complex.exp_sub, exp_poleLog (hy.trans_le (zP_norm x)), exp_poleLog (hy.trans_le (zP_conj_norm x))]
  unfold Opening.f Opening.poleImage
  show _ = cis U.w * conj (zP x) / zP x * (y - zP x) / (y - conj (zP x))
  have h3 := zP_ne x
  have h4 := zP_conj_ne x
  have h5 : y - conj (zP x) ≠ 0 := fun e => h2 (by rw [sub_eq_zero.1 e, div_self h4, sub_self])
  have h6 : conj (zP x) - y ≠ 0 := fun e => h5 (by linear_combination -e)
  rw [h, show cis 0 = 1 by simp [cis], one_sub_div h3, one_sub_div h4, div_div_div_eq, div_mul_eq_mul_div, div_div, div_eq_div_iff (mul_ne_zero h3 h6) (mul_ne_zero h3 h5)]
  ring

theorem lT_le (hy : ‖y‖ ≤ 1 / 2) : ‖lT x y‖ ≤ 4 * ‖y‖ := by
  have key : ∀ a : ℂ, 1 ≤ ‖a‖ → ‖poleLog a y‖ ≤ 2 * ‖y‖ := fun a ha => by
    have h1 : ‖-(y / a)‖ ≤ ‖y‖ := by rw [norm_neg, norm_div]; exact div_le_self (norm_nonneg _) ha
    have h2 := Complex.norm_log_one_add_half_le_self (z := -(y / a)) (h1.trans hy)
    unfold poleLog
    rw [sub_eq_add_neg]
    linarith [norm_nonneg y]
  have h1 := norm_sub_le (poleLog (zP x) y) (poleLog (conj (zP x)) y)
  have h2 := key _ (zP_norm x)
  have h3 := key _ (zP_conj_norm x)
  unfold lT; linarith

theorem tT_le (hy : ‖y‖ ≤ 1 / 2) : ‖tT x y‖ ≤ ‖y‖ := by
  have h1 := lT_le (x := x) hy
  have h2 : ‖(2 * π * Complex.I : ℂ)‖ = 2 * π := by simp [abs_of_pos Real.pi_pos]
  unfold tT
  rw [norm_div, h2, div_le_iff₀ (by positivity)]
  nlinarith [Real.pi_gt_three, norm_nonneg y]

theorem poleLog_diff {a : ℂ} (ha : 1 ≤ ‖a‖) : DifferentiableOn ℂ (poleLog a) (ball 0 1) := differentiableOn_poleLog ha

theorem tT_diff (x : ℝ) : DifferentiableOn ℂ (tT x) (ball 0 1) :=
  ((poleLog_diff (zP_norm x)).sub (poleLog_diff (zP_conj_norm x))).div_const _

theorem tT_zero (x : ℝ) : tT x 0 = 0 := by unfold tT lT; rw [poleLog_zero, poleLog_zero, sub_zero, zero_div]

theorem log_conj (x : ℝ) (hy : ‖y‖ < 1) : poleLog (conj (zP x)) (conj y) = conj (poleLog (zP x) y) := by
  have h := poleLog_conj (a := conj (zP x)) (w := y) (hy.trans_le (zP_conj_norm x))
  rwa [Complex.conj_conj] at h

theorem tT_real {t : ℝ} (ht : |t| < 1) : (tT x t).im = 0 := by
  have h1 := log_conj (y := (t : ℂ)) x (by rwa [Complex.norm_real])
  rw [Complex.conj_ofReal] at h1
  have h2 : lT x t = ((2 * (poleLog (zP x) t).im : ℝ) : ℂ) * Complex.I := by
    unfold lT; rw [h1]; apply Complex.ext <;> simp; ring
  have h3 : tT x t = ((2 * (poleLog (zP x) t).im / (2 * π) : ℝ) : ℂ) := by
    unfold tT; rw [h2, mul_div_mul_right _ _ Complex.I_ne_zero]; push_cast; rfl
  rw [h3, Complex.ofReal_im]

theorem aT_real {t : ℝ} (ht : |t| < 1) : aT x t = 0 := by
  have h1 := log_conj (y := (t : ℂ)) x (by rwa [Complex.norm_real])
  rw [Complex.conj_ofReal] at h1
  unfold aT; rw [h1]; simp

theorem aT_cont (x : ℝ) : ContinuousOn (aT x) (ball 0 1) :=
  (Complex.continuous_im.comp_continuousOn ((poleLog_diff (zP_norm x)).add (poleLog_diff (zP_conj_norm x))).continuousOn).neg

/-- **The argument of the derivative.** -/
theorem aT_lift (x : ℝ) : Lift (ball 0 1) (tT x) (aT x) := by
  refine ⟨aT_cont x, fun y hy => ?_⟩
  have hy1 : ‖y‖ < 1 := mem_ball_zero_iff.1 hy
  have key : ∀ a : ℂ, 1 ≤ ‖a‖ → HasDerivAt (poleLog a) (-a⁻¹ / (1 - y / a)) y := fun a ha => by
    have h0 : a ≠ 0 := norm_pos_iff.1 (one_pos.trans_le ha)
    have hs : 1 - y / a ∈ Complex.slitPlane := by
      rw [sub_eq_add_neg]
      refine Complex.mem_slitPlane_of_norm_lt_one ?_
      rw [norm_neg, norm_div]; exact (div_le_self (norm_nonneg _) ha).trans_lt hy1
    have h1 : HasDerivAt (fun w : ℂ => 1 - w / a) (-a⁻¹) y := by
      simpa [div_eq_mul_inv] using ((hasDerivAt_id y).div_const a).const_sub 1
    exact h1.clog hs
  have n1 := one_sub_ne (zP_norm x) hy1
  have n2 := one_sub_ne (zP_conj_norm x) hy1
  have z1 := zP_ne x
  have z2 := zP_conj_ne x
  have hzc : conj (zP x) - zP x = -(2 * Complex.I) := by unfold zP; apply Complex.ext <;> simp; norm_num
  have e1 : deriv (tT x) y = ((1 / (π * Complex.normSq (zP x)) : ℝ) : ℂ) * Complex.exp (-(poleLog (zP x) y + poleLog (conj (zP x)) y)) := by
    have h := (((key _ (zP_norm x)).sub (key _ (zP_conj_norm x))).div_const (2 * π * Complex.I)).deriv
    rw [show deriv (tT x) y = _ from h, Complex.exp_neg, Complex.exp_add, exp_poleLog (hy1.trans_le (zP_norm x)), exp_poleLog (hy1.trans_le (zP_conj_norm x))]
    have hq : (Complex.normSq (zP x) : ℂ) = zP x * conj (zP x) := (Complex.mul_conj _).symm
    have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    push_cast
    rw [hq]
    have e2 : -(zP x)⁻¹ / (1 - y / zP x) - -(conj (zP x))⁻¹ / (1 - y / conj (zP x)) =
        -(conj (zP x) - zP x) / (zP x * conj (zP x) * ((1 - y / zP x) * (1 - y / conj (zP x)))) := by
      have n1' : zP x - y ≠ 0 := fun e => n1 (by rw [← sub_eq_zero.1 e, div_self z1, sub_self])
      have n2' : conj (zP x) - y ≠ 0 := fun e => n2 (by rw [← sub_eq_zero.1 e, div_self z2, sub_self])
      rw [one_sub_div z1, one_sub_div z2]
      field_simp
      ring
    rw [e2, hzc]
    field_simp
  have hr : 0 < 1 / (π * Complex.normSq (zP x)) := one_div_pos.2 (mul_pos Real.pi_pos (Complex.normSq_pos.2 z1))
  set c : ℝ := 1 / (π * Complex.normSq (zP x)) with hc
  set s : ℂ := -(poleLog (zP x) y + poleLog (conj (zP x)) y) with hs
  rw [e1]
  refine ⟨mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (Complex.exp_ne_zero _), ?_⟩
  have e3 : aT x y = s.im := by rw [hs, Complex.neg_im]; rfl
  rw [e3, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, Complex.norm_exp, Complex.ofReal_mul, Complex.ofReal_exp, mul_assoc]
  unfold cis
  rw [← Complex.exp_add, Complex.re_add_im]

/-! ### The inverse -/

/-- The word without marks which starts at `0`. -/
def U0 : CircleWord := ⟨0, []⟩

theorem z0 (U : CircleWord) (x R : ℝ) : 0 < (op U x R).z.im := by rw [op_im]; exact one_pos

theorem tT_inj (x : ℝ) : InjOn (tT x) {y | 0 ≤ y.im ∧ ‖y‖ < 1} := fun y hy y' hy' h => by
  have h1 := tT_exp (U := U0) (x := x) (R := 1) rfl hy.2
  rw [h, tT_exp (U := U0) rfl hy'.2] at h1
  have h2 := congrArg (op U0 x 1).inv h1
  rwa [inv_f (z0 _ _ _) hy'.1, inv_f (z0 _ _ _) hy.1, eq_comm] at h2

theorem norm_exp_turn (c : ℂ) : ‖Complex.exp (2 * π * Complex.I * c)‖ = Real.exp (-(2 * π * c.im)) := by
  rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re, Complex.mul_im]

theorem tT_up (hy : 0 < y.im) (hy1 : ‖y‖ < 1) : 0 < (tT x y).im := by
  have h1 := f_mem_D (z0 U0 x 1) hy
  rw [← tT_exp (U := U0) rfl hy1, D, mem_ball_zero_iff, norm_exp_turn, Real.exp_lt_one_iff] at h1
  nlinarith [Real.pi_pos]

theorem inv_half {v : ℂ} (hv : ‖v‖ ≤ 1) (hp : v ≠ (op U x R).poleImage) : 0 ≤ ((op U x R).inv v).im := by
  have hz := z0 U x R
  have hc : ContinuousOn (fun v => ((op U x R).inv v).im) {v | v ≠ (op U x R).poleImage} := by
    refine Complex.continuous_im.comp_continuousOn ?_
    unfold Opening.inv
    exact ContinuousOn.div (by fun_prop) (by fun_prop) fun v hv => sub_ne_zero.2 hv
  have hd : v ∈ closure (ball (0 : ℂ) 1) := by rw [closure_ball _ one_ne_zero]; exact mem_closedBall_zero_iff.2 hv
  have ho : IsOpen {v : ℂ | v ≠ (op U x R).poleImage} := isOpen_ne
  have h1 : v ∈ closure (ball (0 : ℂ) 1 ∩ {v | v ≠ (op U x R).poleImage}) := by
    rw [inter_comm]; exact ho.inter_closure ⟨hp, hd⟩
  have h2 := (hc.continuousWithinAt hp).mono (s := ball (0 : ℂ) 1 ∩ {v | v ≠ (op U x R).poleImage}) inter_subset_right
  refine isClosed_Ici.closure_subset (h2.mem_closure h1 ?_)
  rintro w ⟨hw, hw'⟩
  show 0 ≤ ((op U x R).inv w).im
  rw [inv_eq _ hw']
  exact (IGBlueprint.Lib.SW.im_mob_pos hz (norm_pole hz) (mem_ball_zero_iff.1 hw)).le

theorem exp_near {c : ℂ} (hR1 : 8 * R < 1) (hR : 0 < R) (hc : ‖c‖ < R / 200) : dist (Complex.exp (2 * π * Complex.I * c)) 1 < R / 4 / 2 := by
  have h2 : ‖(2 * π * Complex.I * c : ℂ)‖ ≤ 7 * ‖c‖ := by
    have : ‖(2 * π * Complex.I : ℂ)‖ = 2 * π := by simp [abs_of_pos Real.pi_pos]
    rw [norm_mul, this]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_d2]) (norm_nonneg _)
  have h3 := Complex.norm_exp_sub_one_le (x := 2 * π * Complex.I * c) (by linarith)
  rw [dist_eq_norm]; linarith

/-- **The inverse of the chart in turns**, near the start. -/
theorem tT_inv (h : U.w = 0) (hx : x ∈ Icc (0 : ℝ) 1) (hR : 0 < R) (hR1 : 8 * R < 1) {c : ℂ} (hc : ‖c‖ < R / 200) (hi : 0 ≤ c.im) :
    ‖(op U x R).inv (Complex.exp (2 * π * Complex.I * c))‖ < R / 4 ∧ 0 ≤ ((op U x R).inv (Complex.exp (2 * π * Complex.I * c))).im ∧
      tT x ((op U x R).inv (Complex.exp (2 * π * Complex.I * c))) = c := by
  set v := Complex.exp (2 * π * Complex.I * c) with hv
  have hd := exp_near hR1 hR hc
  have h1 : ‖(op U x R).inv v‖ < R / 4 := norm_inv_lt (U := U) (R := R / 4) (by linarith) hx (by linarith) (by rw [h, show cis 0 = 1 by simp [cis]]; exact hd)
  have hz := z0 U x R
  have hp : v ≠ (op U x R).poleImage := fun e => by
    have h2 : dist (op U x R).poleImage 1 < 1 / 2 := by rw [← e]; linarith
    have h3 : (op U x R).poleImage * zP x = conj (zP x) := by
      unfold Opening.poleImage
      show cis U.w * conj (zP x) / zP x * zP x = _
      rw [div_mul_cancel₀ _ (zP_ne x), h, show cis 0 = 1 by simp [cis], one_mul]
    have h4 : ((op U x R).poleImage - 1) * zP x = -(2 * Complex.I) := by
      rw [sub_mul, h3, one_mul]; unfold zP; apply Complex.ext <;> simp; norm_num
    have h5 := congrArg norm h4
    rw [norm_mul, ← dist_eq_norm, norm_neg, norm_mul, Complex.norm_I] at h5
    have h6 : ‖zP x‖ ≤ 2 := by
      have := norm_add_le (x : ℂ) Complex.I
      rw [Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg hx.1] at this
      unfold zP; linarith [hx.2]
    have h7 : ‖(2 : ℂ)‖ = 2 := by simp
    rw [h7] at h5
    nlinarith [zP_norm x, dist_nonneg (x := (op U x R).poleImage) (y := 1)]
  have hv1 : ‖v‖ ≤ 1 := by rw [hv, norm_exp_turn, Real.exp_le_one_iff]; have := mul_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) hi; linarith
  have h2 := inv_half (x := x) (R := R) (U := U) hv1 hp
  refine ⟨h1, h2, ?_⟩
  have hy1 : ‖(op U x R).inv v‖ < 1 := by linarith
  have h3 := tT_exp (x := x) (R := R) h hy1
  rw [f_inv hz hp, hv, Complex.exp_eq_exp_iff_exists_int] at h3
  obtain ⟨n, hn⟩ := h3
  have h4 : tT x ((op U x R).inv v) = c + n := by
    have : 2 * π * Complex.I * tT x ((op U x R).inv v) = 2 * π * Complex.I * (c + n) := by rw [hn]; ring
    exact mul_left_cancel₀ two_pi_I_ne this
  have h5 : ‖tT x ((op U x R).inv v)‖ ≤ _ := tT_le (x := x) (by linarith)
  have h6 : (n : ℂ) = tT x ((op U x R).inv v) - c := by rw [h4]; ring
  have h7 : ‖(n : ℂ)‖ < 1 := by rw [h6]; linarith [norm_sub_le (tT x ((op U x R).inv v)) c]
  rw [Complex.norm_intCast] at h7
  have h8 : n = 0 := by have : |n| < 1 := by exact_mod_cast h7
                        exact Int.abs_lt_one_iff.1 this
  rw [h4, h8, Int.cast_zero, add_zero]

end IGBlueprint.Lib.N72_7Fin.Fst
