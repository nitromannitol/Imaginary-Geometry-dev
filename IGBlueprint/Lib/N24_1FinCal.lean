import IGBlueprint.Lib.N24_1FinWord
import IGBlueprint.Lib.PlaneAlignment
import IGBlueprint.Lib.N37_3Opening

/-!
# Node 24.1: the calibrated mean of the opening

`cal_eq`: on the half disk of radius `3R` of the opening, the disk mean pulled back by the chart,
with the correction of the opening and minus its calibration, is the mean of the chordal word plus
the harmonic profile of the pole.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Set Topology Metric InteractingSLE
open scoped NNReal ENNReal ComplexConjugate Interval

namespace IGBlueprint.Lib.N24_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.SW

variable (o : Opening)

theorem norm_z_gt (hz : 8 * o.R < o.z.im) (hR : 0 < o.R) : 3 * o.R < ‖o.z‖ := by
  have := Complex.abs_im_le_norm o.z
  rw [abs_of_pos (by linarith)] at this
  linarith

theorem sub_z_ne (hz : 8 * o.R < o.z.im) (hR : 0 < o.R) {w : ℂ} (hw : ‖w‖ < 3 * o.R) :
    w - o.z ≠ 0 ∧ w - conj o.z ≠ 0 := by
  have h := norm_z_gt o hz hR
  constructor
  · intro h0
    have : w = o.z := sub_eq_zero.1 h0
    rw [this] at hw; linarith
  · intro h0
    have : w = conj o.z := sub_eq_zero.1 h0
    rw [this, Complex.norm_conj] at hw; linarith

theorem differentiableOn_poleLog {a : ℂ} {ρ : ℝ} (ha : ρ ≤ ‖a‖) :
    DifferentiableOn ℂ (poleLog a) (ball 0 ρ) := by
  intro w hw
  rw [mem_ball_zero_iff] at hw
  have h : DifferentiableAt ℂ (fun w : ℂ => 1 - w / a) w :=
    (differentiableAt_const _).sub (differentiableAt_fun_id.div_const a)
  exact (h.clog (slit_of_norm_lt (hw.trans_le ha))).differentiableWithinAt

theorem exp_poleLog {a w : ℂ} (h : ‖w‖ < ‖a‖) : Complex.exp (poleLog a w) = 1 - w / a := by
  rw [poleLog, Complex.exp_log (Complex.slitPlane_ne_zero (slit_of_norm_lt h))]

theorem poleLog_zero (a : ℂ) : poleLog a 0 = 0 := by simp [poleLog]

/-- The lift of the chart. -/
theorem lift_eq (hz : 8 * o.R < o.z.im) (hR : 0 < o.R) {w : ℂ} (hw : ‖w‖ < 3 * o.R) :
    o.lift w = o.a.w * Complex.I + poleLog o.z w - poleLog (conj o.z) w := by
  have h3 := norm_z_gt o hz hR
  have hz0 := z_ne (o := o) (by linarith)
  have hzc : conj o.z ≠ 0 := by simpa using hz0
  have h3c : 3 * o.R < ‖conj o.z‖ := by rwa [Complex.norm_conj]
  refine PlaneTurn.logAt_unique (convex_ball _ _).isPreconnected
    (mem_ball_self (by linarith)) (g := fun w => o.a.w * Complex.I + poleLog o.z w -
      poleLog (conj o.z) w) ⟨?_, ?_, ?_⟩ (mem_ball_zero_iff.2 hw)
  · exact ((differentiableOn_const _).add (differentiableOn_poleLog h3.le)).sub
      (differentiableOn_poleLog h3c.le)
  · simp [poleLog_zero]
  · intro x hx
    rw [mem_ball_zero_iff] at hx
    rw [Complex.exp_sub, Complex.exp_add, exp_poleLog (hx.trans h3), exp_poleLog (hx.trans h3c)]
    obtain ⟨h1, h2⟩ := sub_z_ne o hz hR hx
    have h4 : 1 - x / conj o.z ≠ 0 := by
      rw [← exp_poleLog (hx.trans h3c)]; exact Complex.exp_ne_zero _
    have h5 : conj o.z - x ≠ 0 := by rw [← neg_sub]; exact neg_ne_zero.2 h2
    unfold Opening.f Opening.poleImage cis
    simp only [Complex.star_def]
    have e1 : 1 - x / o.z = -(x - o.z) / o.z := by field_simp; ring
    have e2 : 1 - x / conj o.z = -(x - conj o.z) / conj o.z := by field_simp; ring
    rw [e1, e2]
    field_simp

theorem deriv_f {w : ℂ} (hw : w - conj o.z ≠ 0) :
    deriv o.f w = o.poleImage * (o.z - conj o.z) / (w - conj o.z) ^ 2 := by
  have h : HasDerivAt o.f ((o.poleImage * 1 * (w - star o.z) - o.poleImage * (w - o.z) * 1) /
      (w - star o.z) ^ 2) w := by
    refine HasDerivAt.div ?_ ?_ hw
    · exact ((hasDerivAt_id w).sub_const _).const_mul _
    · exact (hasDerivAt_id w).sub_const _
  rw [h.deriv, Complex.star_def]
  congr 1
  ring

theorem poleImage_conj (hz : 0 < o.z.im) : o.poleImage * o.z = cis o.a.w * conj o.z := by
  unfold Opening.poleImage
  rw [Complex.star_def, div_mul_cancel₀ _ (z_ne hz)]

/-- The derivative of the chart at the tip. -/
theorem deriv_f_zero (hz : 0 < o.z.im) :
    deriv o.f 0 = Complex.exp ((Real.log ‖deriv o.f 0‖ : ℂ) +
      (o.a.w + Real.pi / 2) * Complex.I) := by
  have hz0 := z_ne hz
  have hzc : conj o.z ≠ 0 := by simpa using hz0
  have e : deriv o.f 0 = ((2 * o.z.im / Complex.normSq o.z : ℝ) : ℂ) * (cis o.a.w * Complex.I) := by
    rw [deriv_f o (by rw [zero_sub]; exact neg_ne_zero.2 hzc)]
    have h1 : o.z - conj o.z = (2 * o.z.im : ℝ) * Complex.I := by
      rw [Complex.sub_conj]
    have h2 : (Complex.normSq o.z : ℂ) = o.z * conj o.z := by rw [Complex.mul_conj]
    have h3 : (Complex.normSq o.z : ℂ) ≠ 0 := by rw [h2]; exact mul_ne_zero hz0 hzc
    unfold Opening.poleImage
    rw [h1, Complex.star_def, Complex.ofReal_div, h2]
    field_simp
    ring
  have hpos : 0 < 2 * o.z.im / Complex.normSq o.z :=
    div_pos (by linarith) (Complex.normSq_pos.2 hz0)
  have hn : ‖deriv o.f 0‖ = 2 * o.z.im / Complex.normSq o.z := by
    rw [e, norm_mul, norm_mul, norm_cis, Complex.norm_I, mul_one, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hpos]
  rw [hn, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hpos, add_mul, Complex.exp_add,
    Complex.exp_pi_div_two_mul_I, e]
  rfl

/-- The lift of the derivative of the chart. -/
theorem dlift_eq (hz : 8 * o.R < o.z.im) (hR : 0 < o.R) {w : ℂ} (hw : ‖w‖ < 3 * o.R) :
    o.dlift w = (Real.log ‖deriv o.f 0‖ : ℂ) + (o.a.w + Real.pi / 2) * Complex.I -
      2 * poleLog (conj o.z) w := by
  have hz1 : 0 < o.z.im := by linarith
  have h3 := norm_z_gt o hz hR
  have hz0 := z_ne hz1
  have hzc : conj o.z ≠ 0 := by simpa using hz0
  have h3c : 3 * o.R < ‖conj o.z‖ := by rwa [Complex.norm_conj]
  refine PlaneTurn.logAt_unique (convex_ball _ _).isPreconnected
    (mem_ball_self (by linarith)) (g := fun w => (Real.log ‖deriv o.f 0‖ : ℂ) +
      (o.a.w + Real.pi / 2) * Complex.I - 2 * poleLog (conj o.z) w) ⟨?_, ?_, ?_⟩
    (mem_ball_zero_iff.2 hw)
  · exact (differentiableOn_const _).sub
      ((differentiableOn_const _).mul (differentiableOn_poleLog h3c.le))
  · simp [poleLog_zero]
  · intro x hx
    rw [mem_ball_zero_iff] at hx
    obtain ⟨h1, h2⟩ := sub_z_ne o hz hR hx
    have h4 : 1 - x / conj o.z ≠ 0 := by
      rw [← exp_poleLog (hx.trans h3c)]; exact Complex.exp_ne_zero _
    rw [Complex.exp_sub, ← deriv_f_zero o hz1, two_mul, Complex.exp_add,
      exp_poleLog (hx.trans h3c), deriv_f o h2, deriv_f o (by
        rw [zero_sub]; exact neg_ne_zero.2 hzc)]
    have e2 : 1 - x / conj o.z = -(x - conj o.z) / conj o.z := by field_simp; ring
    rw [e2]
    field_simp
    ring

theorem im_log_pole {a w : ℂ} (h : ‖w‖ < ‖a‖) : |(poleLog a w).im| < Real.pi / 2 := by
  rw [poleLog, Complex.log_im, Complex.abs_arg_lt_pi_div_two_iff]
  left
  have ha : 0 < ‖a‖ := (norm_nonneg _).trans_lt h
  have h1 : ‖w / a‖ < 1 := by rwa [norm_div, div_lt_one ha]
  have := (Complex.re_le_norm (w / a)).trans_lt h1
  simp only [Complex.sub_re, Complex.one_re]
  linarith

/-- The angle of the pole seen from the chart. -/
theorem ang_f (hz : 8 * o.R < o.z.im) (hR : 0 < o.R) {w : ℂ} (hw : ‖w‖ < 3 * o.R)
    (hwi : 0 < w.im) :
    ang (th0 o) (o.f w) = (1 - o.z / conj o.z).arg - (poleLog (conj o.z) w).im := by
  have hz1 : 0 < o.z.im := by linarith
  have h3 := norm_z_gt o hz hR
  have hz0 := z_ne hz1
  have hzc : conj o.z ≠ 0 := by simpa using hz0
  have h3c : 3 * o.R < ‖conj o.z‖ := by rwa [Complex.norm_conj]
  have hP := pole_ne_zero hz1
  obtain ⟨-, h2⟩ := sub_z_ne o hz hR hw
  set X : ℂ := 1 - o.f w * cis (-(th0 o)) with hX
  set Y : ℂ := 1 - w / conj o.z with hY
  have hYs := slit_of_norm_lt (hw.trans h3c)
  have hci : cis (-(th0 o)) = o.poleImage⁻¹ := by
    rw [← (pivot_spec o hz1).2]
    unfold cis
    rw [← Complex.exp_neg]
    congr 1
    push_cast
    ring
  have hfP : o.f w * o.poleImage⁻¹ = (w - o.z) / (w - conj o.z) := by
    unfold Opening.f
    rw [Complex.star_def]
    field_simp
  have hprod : X * Y = 1 - o.z / conj o.z := by
    rw [hX, hci, hfP, hY]
    field_simp
    ring
  have hx1 : |X.arg| < Real.pi / 2 := by
    have := abs_ang_lt (φ := th0 o) (mem_ball_zero_iff.1 (f_mem_D hz1 hwi))
    exact this
  have hy1 : |Y.arg| < Real.pi / 2 := by
    have := im_log_pole (hw.trans h3c)
    rwa [poleLog, Complex.log_im] at this
  have hY0 : Y ≠ 0 := Complex.slitPlane_ne_zero hYs
  have hX0 : X ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hprod
    have h5 : o.z = conj o.z := by
      have := sub_eq_zero.1 hprod.symm
      field_simp at this
      exact this.symm
    have := congrArg Complex.im h5
    simp only [Complex.conj_im] at this
    linarith
  have hm := Complex.arg_mul hX0 hY0 ⟨by
    linarith [(abs_lt.1 hx1).1, (abs_lt.1 hy1).1], by
    linarith [(abs_lt.1 hx1).2, (abs_lt.1 hy1).2]⟩
  rw [hprod] at hm
  rw [poleLog, Complex.log_im]
  show X.arg = _
  linarith

/-- The constant of the calibration. -/
def calC (q C b : ℝ) : ℝ :=
  C + (Real.pi + (∑ i, o.a.ρ i * o.a.offset i) / 2) / Real.sqrt q -
    (2 + ∑ i, o.a.ρ i) / (2 * Real.sqrt q) * (th0 o + 2 * (1 - o.z / conj o.z).arg) +
    o.a.strength q * o.a.w - chi q * (o.a.w + Real.pi / 2) + b * 0

theorem relpos_zero (hz : 0 < o.z.im) (i : o.a.Idx) (hm : ∀ i, cis (o.a.v i) ≠ o.poleImage) :
    o.z.im * Real.cot ((th0 o - (o.a.v i + o.a.offset i)) / 2) -
      o.z.im * Real.cot ((th0 o - o.a.w) / 2) = o.location i := by
  rw [location_eq o hz hm, re_eq o hz, CircleWord.gap, th0, add_sub_cancel_left]
  have e : (o.a.w + o.pivot - (o.a.v i + o.a.offset i)) / 2 =
      (o.pivot - (o.a.v i + o.a.offset i - o.a.w)) / 2 := by ring
  rw [e]
  ring

/-- **The mean of the opening before calibration.** -/
theorem mean_pre (hz : 8 * o.R < o.z.im) (hR : 0 < o.R) (hord : o.a.ordered)
    (hm : ∀ i, cis (o.a.v i) ≠ o.poleImage) (q b C : ℝ) {w : ℂ} (hw : ‖w‖ < 3 * o.R)
    (hwi : 0 < w.im) :
    o.a.harmonic q C (o.f w) + o.correction q b w =
      lHarm q o.a.ρ (Rt o) o.location w + poleFun (o.a.strength q) b o.z w + calC o q C b := by
  have hz1 : 0 < o.z.im := by linarith
  have hp := (pivot_spec o hz1).1
  have hd : th0 o - o.a.w = o.pivot := by rw [th0]; ring
  have hg : ∀ i, th0 o - (o.a.v i + o.a.offset i) = o.pivot - o.a.gap i := fun i => by
    rw [th0, CircleWord.gap]; ring
  have h1 := harmonic_chart (R := Rt o) (ρ := o.a.ρ) (v := o.a.v) (o := o.a.offset) q C
    (A := o.z.im) (C := o.z.re) (θ := th0 o) (w := o.a.w) hz1 (by rw [hd]; exact hp)
    (fun i y => by
      have := ang_add_turn (o.a.v i) (o.a.turns i) y
      exact this)
    (fun i hi => by
      rw [hg]
      have h2 : o.a.gap i < o.pivot := hi
      exact ⟨by linarith, by linarith [hp.2, (hord.2 i).1]⟩)
    (fun i hi => by
      rw [hg]
      have h2 : o.pivot < o.a.gap i :=
        lt_of_le_of_ne (not_lt.1 hi) (gap_ne_pivot hz1 hm i).symm
      exact ⟨by linarith [hp.1, (hord.2 i).2], by linarith⟩)
    (y := o.f w) (mem_ball_zero_iff.1 (f_mem_D hz1 hwi))
  have h0 : o.z.im * Real.cot ((th0 o - o.a.w) / 2) + o.z.re = 0 := by
    rw [hd, re_eq o hz1]; ring
  have hinv : mob o.z.im o.z.re (cis (th0 o)) (o.f w) = w := by
    rw [(pivot_spec o hz1).2, ← inv_eq o (f_ne_pole hz1 hwi.le), inv_f hz1 hwi.le]
  rw [h0, hinv, Complex.ofReal_zero, sub_zero] at h1
  simp only [relpos_zero o hz1 _ hm] at h1
  rw [harmonic_eq, h1, ang_f o hz hR hw hwi, Opening.correction, lift_eq o hz hR hw,
    dlift_eq o hz hR hw, calC]
  have hσ : o.a.strength q = chi q + (2 + ∑ i, o.a.ρ i) / (2 * Real.sqrt q) := rfl
  have e1 : ((o.a.w : ℂ) * Complex.I + poleLog o.z w - poleLog (conj o.z) w).im =
      o.a.w + (poleLog o.z w).im - (poleLog (conj o.z) w).im := by simp
  have e2 : ((o.a.w : ℂ) * Complex.I + poleLog o.z w - poleLog (conj o.z) w).re =
      (poleLog o.z w).re - (poleLog (conj o.z) w).re := by simp
  have e3 : ((Real.log ‖deriv o.f 0‖ : ℂ) + (o.a.w + Real.pi / 2) * Complex.I -
      2 * poleLog (conj o.z) w).im = o.a.w + Real.pi / 2 - 2 * (poleLog (conj o.z) w).im := by
    have : (o.a.w + Real.pi / 2 : ℂ) = ((o.a.w + Real.pi / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this]
    simp
  have e4 : poleFun (o.a.strength q) b o.z w = o.a.strength q *
      ((poleLog o.z w).im + (poleLog (conj o.z) w).im) +
      b * ((poleLog o.z w).re - (poleLog (conj o.z) w).re) := by
    unfold poleFun
    simp
  rw [e1, e2, e3, e4, hσ]
  ring

end IGBlueprint.Lib.N24_1Fin
