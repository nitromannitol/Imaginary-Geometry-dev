import IGBlueprint.Lib.N72_2FinFoG

/-!
# Node 72.2, FollowStep: the change of mean on the window

`cH_win`: on the window the change of mean is `strength * arg f + b log |f| - chi * arg f' - calC`, for the branch of the window. This is the
calibration of `N24_1FinCal` on the whole half-plane.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Set Topology Metric InteractingSLE
open scoped NNReal ENNReal ComplexConjugate Interval

namespace IGBlueprint.Lib.N72_2Fin.Fo

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.SW IGBlueprint.Lib.WinDet IGBlueprint.Lib.GapPath
  IGBlueprint.Lib.ChartPath IGBlueprint.Lib.N21_1Pair
open QuantumZipper (fwdMap fwdHull)
open InteractingSLE.MartChar.RealFlow (rightImg)
open IGBlueprint.Lib.N24_1Fin

/-- The angle of the pole seen from the chart, on the whole half-plane. -/
theorem ang_full {o : Opening} (hz1 : 0 < o.z.im) {w : ℂ} (hwi : 0 < w.im) :
    ang (th0 o) (o.f w) = (1 - o.z / conj o.z).arg - (poleLog (conj o.z) w).im := by
  have hz0 := z_ne hz1
  have hzc : conj o.z ≠ 0 := by simpa using hz0
  have hP := pole_ne_zero hz1
  have h2 : w - conj o.z ≠ 0 := fun h => by
    have := congrArg Complex.im h
    simp only [Complex.sub_im, Complex.conj_im, Complex.zero_im] at this
    linarith
  have h3 : o.z - conj o.z ≠ 0 := fun h => by
    have := congrArg Complex.im h
    simp only [Complex.sub_im, Complex.conj_im, Complex.zero_im] at this
    linarith
  set X : ℂ := 1 - o.f w * cis (-(th0 o)) with hX
  set Y : ℂ := 1 - w / conj o.z with hY
  set B : ℂ := 1 - o.z / conj o.z with hB
  have hYs := slit_conj hz1 hwi.le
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
  set E : ℂ := (w - conj o.z) / (o.z - conj o.z) with hE
  have hE0 : E ≠ 0 := div_ne_zero h2 h3
  have hB0 : B ≠ 0 := by
    rw [hB, one_sub_div hzc]
    exact div_ne_zero (by rw [← neg_sub]; exact neg_ne_zero.2 h3) hzc
  have hXE : X = E⁻¹ := by
    rw [hX, hci, hfP, hE, inv_div, one_sub_div h2]
    congr 1; ring
  have hYE : Y = E * B := by
    rw [hY, hE, hB, one_sub_div hzc, one_sub_div hzc]
    have h5 : conj o.z - o.z ≠ 0 := by rw [← neg_sub]; exact neg_ne_zero.2 h3
    field_simp
    ring
  have hEr : 0 < E.re := by
    have e1 : o.z - conj o.z = (2 * o.z.im : ℝ) * Complex.I := by rw [Complex.sub_conj]
    have e2 : ∀ A D : ℝ, A * (2 * o.z.im) = w.im + o.z.im → D * (2 * o.z.im) = w.re - o.z.re →
        E = (A : ℂ) - (D : ℂ) * Complex.I := fun A D h5 h6 => by
      rw [hE, e1, div_eq_iff (by rw [← e1]; exact h3)]
      apply Complex.ext
      · simp; linarith
      · simp; linarith
    have h7 : 2 * o.z.im ≠ 0 := by positivity
    rw [e2 ((w.im + o.z.im) / (2 * o.z.im)) ((w.re - o.z.re) / (2 * o.z.im)) (div_mul_cancel₀ _ h7) (div_mul_cancel₀ _ h7)]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im,
      zero_mul, sub_zero]
    positivity
  have hBr : 0 < B.re := by
    have e1 : ‖o.z / conj o.z‖ = 1 := by
      rw [norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.2 hz0)]
    have e2 : (o.z / conj o.z).re < 1 := by
      refine lt_of_le_of_ne ((Complex.re_le_norm _).trans e1.le) fun h => ?_
      have h4 := Complex.normSq_apply (o.z / conj o.z)
      rw [Complex.normSq_eq_norm_sq, e1, h] at h4
      have h5 : (o.z / conj o.z).im = 0 := by nlinarith
      exact hB0 (by rw [hB]; apply Complex.ext <;> simp [h, h5])
    rw [hB]; simpa using e2
  have hEa := (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hEr))
  have hBa := (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hBr))
  have hpi := Real.pi_pos
  have a1 : X.arg = -E.arg := by
    rw [hXE, Complex.arg_inv, ite_eq_right]
    have := (abs_lt.1 hEa).2; intro h; linarith
  have a2 : Y.arg = E.arg + B.arg := by
    rw [hYE]
    exact Complex.arg_mul hE0 hB0 ⟨by linarith [(abs_lt.1 hEa).1, (abs_lt.1 hBa).1], by
      linarith [(abs_lt.1 hEa).2, (abs_lt.1 hBa).2]⟩
  rw [poleLog, Complex.log_im]
  show X.arg = B.arg - Y.arg
  linarith

/-- **The disk mean in the chart, on the whole half-plane.** -/
theorem harm_full {o : Opening} (hz1 : 0 < o.z.im) (hord : o.a.ordered) (hm : ∀ i, cis (o.a.v i) ≠ o.poleImage) (q C : ℝ)
    {w : ℂ} (hwi : 0 < w.im) : o.a.harmonic q C (o.f w) = lHarm q o.a.ρ (Rt o) o.location w +
      2 * o.a.strength q * (poleLog (conj o.z) w).im + chi q * (o.a.w + Real.pi / 2 - 2 * (poleLog (conj o.z) w).im) -
      o.a.strength q * o.a.w + calC o q C 0 := by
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
  rw [harmonic_eq, h1, ang_full hz1 hwi, calC]
  have hσ : o.a.strength q = chi q + (2 + ∑ i, o.a.ρ i) / (2 * Real.sqrt q) := rfl
  rw [hσ]
  ring

variable {o : Wop}

/-- The argument of the chart, for the branch of the window. -/
def aw (o : Wop) (w : ℂ) : ℝ := o.a.w + (o.ℓ w).im - (poleLog (conj o.z) w).im

/-- The argument of the derivative of the chart. -/
def dw (o : Wop) (w : ℂ) : ℝ := o.a.w + Real.pi / 2 - 2 * (poleLog (conj o.z) w).im

theorem f_polar (g : Geo o) {w : ℂ} (hw : w ∈ o.N) (hwi : 0 ≤ w.im) (hne : w ≠ o.z) :
    o.f w = (‖o.f w‖ : ℂ) * cis (aw o w) ∧ Real.log ‖o.f w‖ = (o.ℓ w).re - (poleLog (conj o.z) w).re := by
  have hz0 := z_ne g.z_pos
  have hzc : conj o.z ≠ 0 := by simpa using hz0
  have hs := slit_conj g.z_pos hwi
  have h4 : 1 - w / conj o.z ≠ 0 := Complex.slitPlane_ne_zero hs
  have h2 : w - conj o.z ≠ 0 := fun h => by
    apply h4; rw [sub_eq_zero.1 h, div_self hzc, sub_self]
  have key : o.f w = Complex.exp (((o.ℓ w).re - (poleLog (conj o.z) w).re : ℝ) + (aw o w : ℝ) * Complex.I) := by
    have e : (((o.ℓ w).re - (poleLog (conj o.z) w).re : ℝ) + (aw o w : ℝ) * Complex.I : ℂ) =
        o.a.w * Complex.I + o.ℓ w - poleLog (conj o.z) w := by
      apply Complex.ext
      · simp [aw]
      · simp [aw]
    rw [e, Complex.exp_sub, Complex.exp_add, g.br_exp w hw, exp_poleLog' hs]
    have h5 : conj o.z - w ≠ 0 := by rw [← neg_sub]; exact neg_ne_zero.2 h2
    unfold Opening.f Opening.poleImage cis
    simp only [Complex.star_def]
    have e1 : 1 - w / o.z = -(w - o.z) / o.z := by field_simp; ring
    have e2 : 1 - w / conj o.z = -(w - conj o.z) / conj o.z := by field_simp; ring
    rw [e1, e2]
    field_simp
  have hn : ‖o.f w‖ = Real.exp ((o.ℓ w).re - (poleLog (conj o.z) w).re) := by
    rw [key, Complex.exp_add, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, ← Complex.ofReal_exp, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine ⟨?_, by rw [hn, Real.log_exp]⟩
  rw [hn, Complex.ofReal_exp]
  conv_lhs => rw [key]
  rw [Complex.exp_add]; rfl

theorem df_polar (g : Geo o) {w : ℂ} (hwi : 0 ≤ w.im) : deriv o.f w = (‖deriv o.f w‖ : ℂ) * cis (dw o w) := by
  have hz1 := g.z_pos
  have hz0 := z_ne hz1
  have hzc : conj o.z ≠ 0 := by simpa using hz0
  have hs := slit_conj g.z_pos hwi
  have h4 : 1 - w / conj o.z ≠ 0 := Complex.slitPlane_ne_zero hs
  have h2 : w - conj o.z ≠ 0 := fun h => by
    apply h4; rw [sub_eq_zero.1 h, div_self hzc, sub_self]
  set c : ℝ := Real.log ‖deriv o.f 0‖ - 2 * (poleLog (conj o.z) w).re with hc
  have key : deriv o.f w = Complex.exp ((c : ℂ) + (dw o w : ℝ) * Complex.I) := by
    have e : ((c : ℂ) + (dw o w : ℝ) * Complex.I : ℂ) =
        (Real.log ‖deriv o.f 0‖ : ℂ) + (o.a.w + Real.pi / 2) * Complex.I - 2 * poleLog (conj o.z) w := by
      have e2 : (o.a.w + Real.pi / 2 : ℂ) = ((o.a.w + Real.pi / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [e2]
      apply Complex.ext
      · simp [dw, hc]
      · simp [dw]
    rw [e, Complex.exp_sub, ← deriv_f_zero o hz1, two_mul, Complex.exp_add, exp_poleLog' hs, deriv_f o h2, deriv_f o (by
        rw [zero_sub]; exact neg_ne_zero.2 hzc)]
    have e2 : 1 - w / conj o.z = -(w - conj o.z) / conj o.z := by field_simp; ring
    rw [e2]
    field_simp
    ring
  have hn : ‖deriv o.f w‖ = Real.exp c := by
    rw [key, Complex.exp_add, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, ← Complex.ofReal_exp, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rw [hn, Complex.ofReal_exp]
  conv_lhs => rw [key]
  rw [Complex.exp_add]; rfl

/-- **The change of mean on the window.** -/
theorem cH_win (g : Geo o) (q b C : ℝ) {w : ℂ} (hw : w ∈ o.N) (hwi : 0 < w.im) (hne : w ≠ o.z) :
    cH g q b C w = o.a.strength q * aw o w + b * Real.log ‖o.f w‖ - chi q * dw o w - calC o q C 0 := by
  have hmu : o.word.mean q w = lHarm q o.a.ρ (Rt o) o.location w := word_mean_eq (gb g) q hwi
  have hF : (cF g q b).f w = brFun (o.a.strength q) b o.ℓ o.z w := g.f_eq _ b w hw hwi
  rw [cH, hmu, hF, harm_full g.z_pos g.ordered g.marks q C hwi, brFun_eq, (f_polar g hw hwi.le hne).2, aw, dw]
  ring

end IGBlueprint.Lib.N72_2Fin.Fo
