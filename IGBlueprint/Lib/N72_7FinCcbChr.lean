import IGBlueprint.Lib.N72_7FinCcpDefs
import IGBlueprint.Lib.N33_1FinBase

/-!
# Node 72.7, `CcpBank`: the coordinate of the chord at the last mark

`lam y τ w`: the angle of the point `circ y τ (pt w)` of the disc, near `w = 0` (`lam_exp`). It is `y` at `0`, real below `y` on the negative line, and in the open half-plane there.
`kc_lam`: on the half disc of the corner `lam y τ ∘ kc ρ τ = y + ρ hdc`. `kc_onto`: each point near `0` is a value of `kc ρ τ` on the half disc.
(The computation with the tangent is an ADAPTED COPY from `N72_7FinAbkMob`, `N72_7FinAbkKh`, the one with `hdc` from `N72_7FinCcgHdc`.)
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N72_7Fin.Ccb

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_5Fin (mE mE_mem mE_kE kE sE sE_eq sE_im)
open IGBlueprint.Lib.N6_3Nest (cdisk)

variable {ρ τ y : ℝ} {u w : ℂ}

theorem den_ne (hu : 0 ≤ u.im) : 1 + τ * u - Complex.I * u ≠ 0 := fun h => by
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp at h1 h2
  have h3 : u.re = τ * u.im := by linarith
  rw [h3] at h1
  nlinarith [mul_nonneg (mul_self_nonneg τ) hu]

theorem norm_eq (τ : ℝ) (u : ℂ) : Complex.normSq (1 + τ * u + Complex.I * u) = Complex.normSq (1 + τ * u - Complex.I * u) - 4 * u.im := by
  simp only [Complex.normSq_apply]; simp; ring

/-- The linear fraction in `circ`. -/
def mb (τ : ℝ) (u : ℂ) : ℂ := (1 + τ * u + Complex.I * u) / (1 + τ * u - Complex.I * u)

theorem mb_zero : mb τ 0 = 1 := by unfold mb; simp

theorem mb_inj (hu : 0 ≤ u.im) (hw : 0 ≤ w.im) (h : mb τ u = mb τ w) : u = w := by
  unfold mb at h
  rw [div_eq_div_iff (den_ne hu) (den_ne hw)] at h
  have h1 : (2 * Complex.I) * (u - w) = 0 := by linear_combination h
  exact sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left (by simp))

theorem mb_sq (hu : 0 ≤ u.im) : ‖mb τ u‖ ^ 2 = 1 - 4 * u.im / Complex.normSq (1 + τ * u - Complex.I * u) := by
  have h2 := Complex.normSq_pos.2 (den_ne (τ := τ) hu)
  rw [← Complex.normSq_eq_norm_sq, mb, Complex.normSq_div, norm_eq, sub_div, div_self h2.ne']

theorem mb_le (hu : 0 ≤ u.im) : ‖mb τ u‖ ≤ 1 := by
  have h2 := Complex.normSq_pos.2 (den_ne (τ := τ) hu)
  have h3 := mb_sq (τ := τ) hu
  have : 0 ≤ 4 * u.im / Complex.normSq (1 + τ * u - Complex.I * u) := by positivity
  rw [← sq_le_one_iff₀ (norm_nonneg _)]; linarith

theorem mb_lt (hu : 0 < u.im) : ‖mb τ u‖ < 1 := by
  have h2 := Complex.normSq_pos.2 (den_ne (τ := τ) hu.le)
  have h3 := mb_sq (τ := τ) hu.le
  have : 0 < 4 * u.im / Complex.normSq (1 + τ * u - Complex.I * u) := by positivity
  rw [← sq_lt_one_iff₀ (norm_nonneg _)]; linarith

theorem mb_cont (hu : 0 ≤ u.im) : ContinuousAt (mb τ) u := by
  unfold mb; exact ContinuousAt.div (by fun_prop) (by fun_prop) (den_ne hu)

theorem circ_mb (y τ : ℝ) (u : ℂ) : circ y τ (pt u) = pt (cis y * mb τ u) := by
  unfold circ mb; rw [ite_eq_right (show ¬ pt u = pole from OnePoint.coe_ne_infty u)]; rfl

/-- The angle. -/
def lam (y τ : ℝ) (w : ℂ) : ℂ := y - Complex.I * Complex.log (mb τ w)

theorem lam_zero : lam y τ 0 = y := by unfold lam; rw [mb_zero, Complex.log_one, mul_zero, sub_zero]

theorem lam_re (w : ℂ) : (lam y τ w).re = y + (mb τ w).arg := by unfold lam; simp [Complex.log_im]

theorem lam_im (w : ℂ) : (lam y τ w).im = -Real.log ‖mb τ w‖ := by unfold lam; simp [Complex.log_re]

theorem lam_exp (h : mb τ w ≠ 0) : Complex.exp (Complex.I * lam y τ w) = cis y * mb τ w := by
  unfold lam
  rw [mul_sub, ← mul_assoc, Complex.I_mul_I, neg_one_mul, sub_neg_eq_add, Complex.exp_add, Complex.exp_log h, mul_comm Complex.I]; rfl

theorem lam_up (hw : 0 ≤ w.im) : 0 ≤ (lam y τ w).im := by
  rw [lam_im]; exact neg_nonneg.2 (Real.log_nonpos (norm_nonneg _) (mb_le hw))

theorem lam_pos (h : mb τ w ≠ 0) (hw : 0 < w.im) : 0 < (lam y τ w).im := by
  rw [lam_im]; exact neg_pos.2 (Real.log_neg (norm_pos_iff.2 h) (mb_lt hw))

/-- The angles near `0`: no zero, continuous, close to `y`. -/
theorem lam_near (y τ : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ w : ℂ, ‖w‖ < δ → 0 ≤ w.im → mb τ w ≠ 0 ∧ ContinuousAt (lam y τ) w ∧ ‖lam y τ w - y‖ < ε ∧ 0 < 1 + τ * w.re := by
  have h0 : (0 : ℝ) ≤ (0 : ℂ).im := le_rfl
  have hc : ContinuousAt (lam y τ) 0 := by
    unfold lam
    exact continuousAt_const.sub (continuousAt_const.mul ((mb_cont h0).clog (by rw [mb_zero]; exact Complex.one_mem_slitPlane)))
  have h1 : ∀ᶠ w in 𝓝 (0 : ℂ), mb τ w ∈ Complex.slitPlane := (mb_cont h0).eventually_mem (Complex.isOpen_slitPlane.mem_nhds (by rw [mb_zero]; exact Complex.one_mem_slitPlane))
  have h2 : ∀ᶠ w in 𝓝 (0 : ℂ), ‖lam y τ w - y‖ < ε := by
    have := hc.eventually_mem (Metric.ball_mem_nhds _ hε)
    rw [lam_zero] at this
    filter_upwards [this] with w hw
    rwa [← dist_eq_norm]
  have h3 : ∀ᶠ w in 𝓝 (0 : ℂ), 0 < 1 + τ * w.re := by
    have h4 : Continuous fun w : ℂ => 1 + τ * w.re := by fun_prop
    exact h4.continuousAt.eventually_mem (isOpen_Ioi.mem_nhds (by simp))
  obtain ⟨δ, hδ, h5⟩ := Metric.eventually_nhds_iff.1 (h1.and (h2.and h3))
  refine ⟨δ, hδ, fun w hw hw0 => ?_⟩
  obtain ⟨a, b, c⟩ := h5 (by rwa [dist_zero_right])
  refine ⟨Complex.slitPlane_ne_zero a, ?_, b, c⟩
  unfold lam
  exact continuousAt_const.sub (continuousAt_const.mul ((mb_cont hw0).clog a))

/-- The negative line. -/
theorem lam_neg {x : ℝ} (hx : x < 0) (h : 0 < 1 + τ * x) : ∃ ξ < y, lam y τ (x : ℂ) = ((ξ : ℝ) : ℂ) := by
  have h0 : (0 : ℝ) ≤ (x : ℂ).im := by simp
  have h1 : ‖mb τ (x : ℂ)‖ = 1 := by
    have := mb_sq (τ := τ) h0
    rw [Complex.ofReal_im, mul_zero, zero_div, sub_zero] at this
    nlinarith [norm_nonneg (mb τ (x : ℂ))]
  refine ⟨y + (mb τ (x : ℂ)).arg, ?_, Complex.ext (by rw [lam_re, Complex.ofReal_re]) (by rw [lam_im, h1, Real.log_one, neg_zero, Complex.ofReal_im])⟩
  have h2 : (mb τ (x : ℂ)).im < 0 := by
    have h3 := Complex.normSq_pos.2 (den_ne (τ := τ) h0)
    have h4 : (mb τ (x : ℂ)).im = 2 * ((1 + τ * x) * x) / Complex.normSq (1 + τ * (x : ℂ) - Complex.I * x) := by
      unfold mb; rw [Complex.div_im]
      have a1 : (1 + τ * (x : ℂ) + Complex.I * x).re = 1 + τ * x := by simp
      have a2 : (1 + τ * (x : ℂ) + Complex.I * x).im = x := by simp
      have a3 : (1 + τ * (x : ℂ) - Complex.I * x).re = 1 + τ * x := by simp
      have a4 : (1 + τ * (x : ℂ) - Complex.I * x).im = -x := by simp
      rw [a1, a2, a3, a4]; ring
    rw [h4]; exact div_neg_of_neg_of_pos (by nlinarith) h3
  linarith [Complex.arg_neg_iff.2 h2]

/-! ### `kc` -/

theorem cos_ne (h0 : 0 < ρ) (h1 : ρ < 1) {ζ : ℂ} (hζ : ζ ∈ cdisk 1) : Complex.cos (ρ * ζ / 2) ≠ 0 := fun h => by
  obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.1 h
  have h2 : ‖(ρ : ℂ) * ζ / 2‖ < 1 := by
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg h0.le]
    have := hζ.2
    simp only [Complex.norm_ofNat]
    nlinarith [norm_nonneg ζ]
  have h3 : ‖(2 * (k : ℂ) + 1) * π / 2‖ = |(2 * (k : ℝ) + 1)| * π / 2 := by
    rw [show (2 * (k : ℂ) + 1) * π / 2 = (((2 * (k : ℝ) + 1) * π / 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul,
      abs_of_pos Real.pi_pos, abs_two]
  rw [hk, h3] at h2
  have h4 : (1 : ℝ) ≤ |2 * (k : ℝ) + 1| := by
    have : (1 : ℤ) ≤ |2 * k + 1| := Int.one_le_abs (by omega)
    exact_mod_cast this
  nlinarith [Real.pi_gt_three]

theorem tan_exp {a : ℂ} (h : Complex.cos a ≠ 0) : (1 + Complex.I * Complex.tan a) * Complex.cos a = Complex.exp (Complex.I * a) ∧
    (1 - Complex.I * Complex.tan a) * Complex.cos a = Complex.exp (-(Complex.I * a)) := by
  have h1 : Complex.tan a * Complex.cos a = Complex.sin a := Complex.tan_mul_cos h
  constructor
  · rw [mul_comm Complex.I a, Complex.exp_mul_I]; linear_combination Complex.I * h1
  · rw [show -(Complex.I * a) = (-a) * Complex.I by ring, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; linear_combination -Complex.I * h1

theorem tan_ne (h0 : 0 < ρ) (h1 : ρ < 1) (hc : ∀ s ∈ Icc (-1 : ℝ) 1, 0 < 1 - τ * Real.tan (ρ * s / 2)) {ζ : ℂ} (hζ : ζ ∈ cdisk 1) :
    1 - τ * Complex.tan (ρ * ζ / 2) ≠ 0 := fun h => by
  set a : ℂ := ρ * ζ / 2 with ha
  obtain ⟨e1, e2⟩ := tan_exp (cos_ne h0 h1 hζ)
  have hτ : (τ : ℂ) ≠ 0 := fun e => by rw [e] at h; simp at h
  have ht : Complex.tan a = ((τ⁻¹ : ℝ) : ℂ) := by
    push_cast; rw [eq_comm, inv_eq_iff_eq_inv]
    exact eq_inv_of_mul_eq_one_left (by linear_combination -h)
  have h3 : ‖1 + Complex.I * Complex.tan a‖ = ‖1 - Complex.I * Complex.tan a‖ := by
    rw [ht, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
    simp
  have h4 : ‖Complex.exp (Complex.I * a)‖ = ‖Complex.exp (-(Complex.I * a))‖ := by rw [← e1, ← e2, norm_mul, norm_mul, h3]
  rw [Complex.norm_exp, Complex.norm_exp] at h4
  have h5 := Real.exp_injective h4
  have h6 : a.im = 0 := by simp at h5; linarith
  have h7 : ζ.im = 0 := by
    rw [ha, show (ρ : ℂ) * ζ / 2 = ((ρ / 2 : ℝ) : ℂ) * ζ by push_cast; ring, Complex.im_ofReal_mul] at h6
    exact (mul_eq_zero.1 h6).resolve_left (by positivity)
  have h8 : ζ = (ζ.re : ℂ) := Complex.ext rfl (by simpa using h7)
  have h9 : ζ.re ∈ Icc (-1 : ℝ) 1 := abs_le.1 ((Complex.abs_re_le_norm ζ).trans hζ.2)
  have h10 := hc _ h9
  rw [ha, h8] at h
  have h11 : ((1 - τ * Real.tan (ρ * ζ.re / 2) : ℝ) : ℂ) = 0 := by push_cast; exact h
  exact h10.ne' (Complex.ofReal_eq_zero.1 h11)

/-- **The coordinate `kc` has the angle `y + ρ hdc`.** -/
theorem kc_lam (y : ℝ) (h0 : 0 < ρ) (h1 : ρ < 1) (hc : ∀ s ∈ Icc (-1 : ℝ) 1, 0 < 1 - τ * Real.tan (ρ * s / 2)) {z : Sph} (hz : hdc z ∈ cdisk 1) :
    ∃ u : ℂ, 0 ≤ u.im ∧ kc ρ τ z = pt u ∧ lam y τ u = (y : ℂ) + ρ * hdc z ∧ mb τ u ≠ 0 := by
  set ζ := hdc z with hζd
  set t := Complex.tan (ρ * ζ / 2) with ht
  have hd : 1 - τ * t ≠ 0 := tan_ne h0 h1 hc hz
  have hcs := cos_ne h0 h1 hz
  obtain ⟨e1, e2⟩ := tan_exp hcs
  have hm : 1 - Complex.I * t ≠ 0 := fun h => by rw [← ht, h, zero_mul] at e2; exact Complex.exp_ne_zero _ e2.symm
  have k1 : 1 + τ * (t / (1 - τ * t)) + Complex.I * (t / (1 - τ * t)) = (1 + Complex.I * t) / (1 - τ * t) := by field_simp; ring
  have k2 : 1 + τ * (t / (1 - τ * t)) - Complex.I * (t / (1 - τ * t)) = (1 - Complex.I * t) / (1 - τ * t) := by field_simp; ring
  have h2 : mb τ (t / (1 - τ * t)) = Complex.exp (Complex.I * (ρ * ζ)) := by
    unfold mb
    rw [k1, k2, div_div_div_cancel_right₀ hd, div_eq_iff hm]
    refine mul_right_cancel₀ hcs ?_
    rw [mul_assoc, e1, e2, ← Complex.exp_add]
    congr 1; ring
  have h3 : ‖Complex.exp (Complex.I * (ρ * ζ))‖ ≤ 1 := by
    rw [Complex.norm_exp, Real.exp_le_one_iff]
    have : 0 ≤ ζ.im := hz.1
    simp; positivity
  have hre : |(ρ : ℝ) * ζ.re| < 1 := by
    rw [abs_mul, abs_of_pos h0]
    have := (Complex.abs_re_le_norm ζ).trans hz.2
    nlinarith [abs_nonneg ζ.re]
  refine ⟨t / (1 - τ * t), ?_, rfl, ?_, by rw [h2]; exact Complex.exp_ne_zero _⟩
  · have h4 := norm_eq τ (t / (1 - τ * t))
    have h5 := Complex.normSq_pos.2 (show 1 + τ * (t / (1 - τ * t)) - Complex.I * (t / (1 - τ * t)) ≠ 0 by rw [k2]; exact div_ne_zero hm hd)
    rw [← h2, ← sq_le_one_iff₀ (norm_nonneg _), ← Complex.normSq_eq_norm_sq, mb, Complex.normSq_div, div_le_one h5] at h3
    linarith
  · unfold lam
    have h6 := abs_lt.1 hre
    have h7 := Real.pi_gt_three
    have h8 : (Complex.I * (ρ * ζ)).im = ρ * ζ.re := by simp
    rw [h2, Complex.log_exp (by rw [h8]; linarith) (by rw [h8]; linarith), ← mul_assoc, Complex.I_mul_I]; ring

theorem jb_eq {z : ℂ} (h : 16 - 2 * z ≠ 0) : hdc (pt z) = mE (pt (z / (16 - 2 * z))) := by
  unfold hdc
  congr 1
  by_cases h0 : z = 0
  · subst h0
    rw [N33_1Fin.exchange_zero, show translate 2 (dilation 16 pole) = pole from rfl, N33_1Fin.exchange_pole, zero_div]
  · rw [N33_1Fin.exchange_pt h0, show translate 2 (dilation 16 (pt (-z⁻¹))) = pt (((16 : ℝ) : ℂ) * -z⁻¹ + 2) from rfl]
    have h1 : ((16 : ℝ) : ℂ) * -z⁻¹ + 2 = -((16 - 2 * z) / z) := by push_cast; field_simp; ring
    rw [h1, N33_1Fin.exchange_pt (neg_ne_zero.2 (div_ne_zero h h0))]
    congr 1; rw [inv_neg, neg_neg, inv_div]

/-- On the half disc of radius `2` the coordinate is in the half disc. -/
theorem hdc_disk {z : ℂ} (hz : 0 ≤ z.im) (h : ‖z‖ < 2) : hdc (pt z) ∈ cdisk 1 := by
  have h1 : 16 - 2 * z ≠ 0 := fun e => by
    have h2 : z = 8 := by linear_combination -(1 / 2 : ℂ) * e
    rw [h2] at h; norm_num at h
  rw [jb_eq h1]
  refine mE_mem (N4_1.pt_mem_closure_half ?_)
  have h2 : (z / (16 - 2 * z)).im = 16 * z.im / Complex.normSq (16 - 2 * z) := by
    rw [Complex.div_im]
    have a1 : (16 - 2 * z).re = 16 - 2 * z.re := by simp
    have a2 : (16 - 2 * z).im = -(2 * z.im) := by simp
    rw [a1, a2]; ring
  rw [h2]; exact div_nonneg (by linarith) (Complex.normSq_nonneg _)

/-- **Each point near `0` is a value of `kc`.** -/
theorem kc_onto (h0 : 0 < ρ) (h1 : ρ < 1) (hc : ∀ s ∈ Icc (-1 : ℝ) 1, 0 < 1 - τ * Real.tan (ρ * s / 2)) :
    ∃ δ > 0, ∀ w : ℂ, ‖w‖ < δ → 0 ≤ w.im → ∃ z ∈ Metric.ball (0 : ℂ) 1, 0 ≤ z.im ∧ kc ρ τ (pt z) = pt w := by
  set f : ℂ → ℂ := fun m => 16 * (m / (1 + m ^ 2)) / (1 + 2 * (m / (1 + m ^ 2))) with hf
  have hfc : ContinuousAt f 0 := by
    have h2 : ContinuousAt (fun m : ℂ => m / (1 + m ^ 2)) 0 := ContinuousAt.div (by fun_prop) (by fun_prop) (by simp)
    exact ContinuousAt.div (continuousAt_const.mul h2) (continuousAt_const.add (continuousAt_const.mul h2)) (by simp)
  have hsc : ContinuousAt (fun m : ℂ => 1 + 2 * (m / (1 + m ^ 2))) 0 :=
    continuousAt_const.add (continuousAt_const.mul (ContinuousAt.div (by fun_prop) (by fun_prop) (by simp)))
  have e1 : ∀ᶠ m in 𝓝 (0 : ℂ), f m ∈ Metric.ball (0 : ℂ) 1 := hfc.eventually_mem (Metric.isOpen_ball.mem_nhds (by simp [hf]))
  have e2 : ∀ᶠ m in 𝓝 (0 : ℂ), 1 + 2 * (m / (1 + m ^ 2)) ∈ ({0}ᶜ : Set ℂ) := hsc.eventually_mem (isOpen_compl_singleton.mem_nhds (by simp))
  obtain ⟨r, hr, h2⟩ := Metric.eventually_nhds_iff.1 (e1.and e2)
  obtain ⟨δ, hδ, h3⟩ := lam_near 0 τ (ε := ρ * min r 1) (by positivity)
  refine ⟨δ, hδ, fun w hw hw0 => ?_⟩
  obtain ⟨b1, -, b2, -⟩ := h3 w hw hw0
  rw [Complex.ofReal_zero, sub_zero] at b2
  set m : ℂ := lam 0 τ w / ρ with hm
  have hρ' : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h0.ne'
  have hmn : ‖m‖ < min r 1 := by
    rw [hm, norm_div, Complex.norm_real, Real.norm_of_nonneg h0.le, div_lt_iff₀ h0, mul_comm]; exact b2
  have hm0 : 0 ≤ m.im := by
    rw [hm, show lam 0 τ w / (ρ : ℂ) = ((ρ⁻¹ : ℝ) : ℂ) * lam 0 τ w by push_cast; field_simp, Complex.im_ofReal_mul]
    exact mul_nonneg (by positivity) (lam_up hw0)
  have hm1 : ‖m‖ < 1 := hmn.trans_le (min_le_right _ _)
  obtain ⟨c1, c2⟩ := h2 (show dist m 0 < r by rw [dist_zero_right]; exact hmn.trans_le (min_le_left _ _))
  have hq : 1 + m ^ 2 ≠ 0 := fun h => by
    have : ‖m ^ 2‖ = 1 := by rw [show m ^ 2 = -1 by linear_combination h, norm_neg, norm_one]
    rw [norm_pow] at this; nlinarith [norm_nonneg m]
  set s := m / (1 + m ^ 2) with hs
  have hs1 : 1 + 2 * s ≠ 0 := c2
  have hsi : 0 ≤ s.im := by
    have := sE_im m
    rw [sE_eq] at this
    rw [hs, this]
    exact mul_nonneg (mul_nonneg (by have := Complex.normSq_nonneg (1 + m ^ 2); positivity) (by nlinarith [norm_nonneg m])) hm0
  have hzz : 16 - 2 * f m = 16 / (1 + 2 * s) := by simp only [hf, ← hs]; field_simp; ring
  have hz1 : 16 - 2 * f m ≠ 0 := by rw [hzz]; exact div_ne_zero (by norm_num) hs1
  have hz2 : f m / (16 - 2 * f m) = s := by
    rw [hzz, show f m = s * (16 / (1 + 2 * s)) by simp only [hf, ← hs]; ring]
    exact mul_div_cancel_right₀ _ (div_ne_zero (by norm_num) hs1)
  have hzi : 0 ≤ (f m).im := by
    have : (f m).im = 16 * s.im / Complex.normSq (1 + 2 * s) := by
      simp only [hf, ← hs]
      rw [Complex.div_im]
      have a1 : (1 + 2 * s).re = 1 + 2 * s.re := by simp
      have a2 : (1 + 2 * s).im = 2 * s.im := by simp
      have a3 : (16 * s).re = 16 * s.re := by simp
      have a4 : (16 * s).im = 16 * s.im := by simp
      rw [a1, a2, a3, a4]; ring
    rw [this]; exact div_nonneg (by linarith) (Complex.normSq_nonneg _)
  have hdm : hdc (pt (f m)) = m := by
    rw [jb_eq hz1, hz2]
    have : kE m = pt s := by unfold N72_5Fin.kE; rw [ite_eq_right (fun h => hm1.ne (by rw [h, Complex.norm_I])), sE_eq]
    rw [← this]; exact mE_kE ⟨hm0, hm1.le⟩
  refine ⟨f m, c1, hzi, ?_⟩
  obtain ⟨u, hu0, hu1, hu2, h7⟩ := kc_lam 0 h0 h1 hc (z := pt (f m)) (by rw [hdm]; exact ⟨hm0, hm1.le⟩)
  rw [hu1]
  congr 1
  rw [hdm, hm, mul_div_cancel₀ _ hρ', Complex.ofReal_zero, zero_add] at hu2
  refine mb_inj (τ := τ) hu0 hw0 ?_
  have h8 := lam_exp (y := 0) h7
  rw [hu2, lam_exp b1] at h8
  exact (mul_left_cancel₀ (Complex.exp_ne_zero _) h8).symm

end IGBlueprint.Lib.N72_7Fin.Ccb
