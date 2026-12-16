import IGBlueprint.Lib.ChartInstA

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal Real ENNReal

/-! # Bounds for the window scale and clock along one path

`|Z| ≤ cot(ε/2)`, `A0 e^{-(Zb²+1)r/2} ≤ A ≤ A0`, so the clock `u` grows at least like
`(A0 e^{-(Zb²+1)t/2})²/4` and at most like `A0²(Zb²+1)²/4`. -/

namespace IGBlueprint.Lib.ChartInst

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.GapPath IGBlueprint.Lib.WinDet
  IGBlueprint.Lib.ChartPath

variable {ε y0 A0 : ℝ} {w : ℝ → ℝ}

/-- The bound of the clamped Cayley coordinate. -/
def Zb (ε : ℝ) : ℝ := Real.cot (ε / 2)

theorem abs_Zp_le (hε : 0 < ε) (hεπ : ε < π) (r : ℝ) : |Zp ε y0 w r| ≤ Zb ε := by
  have h := abs_gDrift_le (a := 1) (m := 0) zero_le_one hε hεπ (Yp ε y0 w r)
  simpa [Zp, Zb] using h

theorem Zp_sq_le (hε : 0 < ε) (hεπ : ε < π) (r : ℝ) : Zp ε y0 w r ^ 2 + 1 ≤ Zb ε ^ 2 + 1 := by
  have h := abs_Zp_le (y0 := y0) (w := w) hε hεπ r
  have : Zp ε y0 w r ^ 2 ≤ Zb ε ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
  linarith

theorem integral_Zsq_le (hw : Continuous w) (hε : 0 < ε) (hεπ : ε < π) {r : ℝ} (hr : 0 ≤ r) :
    ∫ v in (0 : ℝ)..r, (Zp ε y0 w v ^ 2 + 1) ≤ (Zb ε ^ 2 + 1) * r := by
  have hi : IntervalIntegrable (fun v => Zp ε y0 w v ^ 2 + 1) volume 0 r :=
    (((continuousOn_Zp hw hε hεπ hr).pow 2).add continuousOn_const).intervalIntegrable_of_Icc hr
  have h := intervalIntegral.integral_mono_on hr hi intervalIntegrable_const
    (fun v _ => Zp_sq_le (y0 := y0) (w := w) hε hεπ v)
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h
  rw [mul_comm]; exact h

theorem integral_Zsq_nonneg {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ ∫ v in (0 : ℝ)..r, (Zp ε y0 w v ^ 2 + 1) :=
  intervalIntegral.integral_nonneg hr fun v _ => by positivity

theorem Ap_le (hA0 : 0 ≤ A0) {r : ℝ} (hr : 0 ≤ r) : Ap A0 ε y0 w r ≤ A0 := by
  unfold Ap
  have h := integral_Zsq_nonneg (ε := ε) (y0 := y0) (w := w) hr
  have : Real.exp (-(1 / 2) * ∫ v in (0 : ℝ)..r, (Zp ε y0 w v ^ 2 + 1)) ≤ 1 :=
    Real.exp_le_one_iff.2 (by nlinarith)
  calc A0 * Real.exp _ ≤ A0 * 1 := mul_le_mul_of_nonneg_left this hA0
    _ = A0 := mul_one _

theorem Ap_ge (hw : Continuous w) (hε : 0 < ε) (hεπ : ε < π) (hA0 : 0 ≤ A0) {r : ℝ}
    (hr : 0 ≤ r) : A0 * Real.exp (-(1 / 2) * ((Zb ε ^ 2 + 1) * r)) ≤ Ap A0 ε y0 w r := by
  unfold Ap
  have h := integral_Zsq_le (y0 := y0) hw hε hεπ hr
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hA0
  nlinarith

theorem ud_ge (hw : Continuous w) (hε : 0 < ε) (hεπ : ε < π) (hA0 : 0 ≤ A0) {r t : ℝ}
    (hr : 0 ≤ r) (hrt : r ≤ t) :
    (A0 * Real.exp (-(1 / 2) * ((Zb ε ^ 2 + 1) * t))) ^ 2 / 4 ≤ ud ε y0 A0 w r := by
  have hA := Ap_ge (y0 := y0) hw hε hεπ hA0 hr
  have hmono : A0 * Real.exp (-(1 / 2) * ((Zb ε ^ 2 + 1) * t)) ≤
      A0 * Real.exp (-(1 / 2) * ((Zb ε ^ 2 + 1) * r)) := by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hA0
    have : 0 ≤ Zb ε ^ 2 + 1 := by positivity
    nlinarith
  have h0 : 0 ≤ A0 * Real.exp (-(1 / 2) * ((Zb ε ^ 2 + 1) * t)) := by positivity
  have h1 : (A0 * Real.exp (-(1 / 2) * ((Zb ε ^ 2 + 1) * t))) ^ 2 ≤ Ap A0 ε y0 w r ^ 2 :=
    pow_le_pow_left₀ h0 (hmono.trans hA) 2
  have h2 : 1 ≤ (Zp ε y0 w r ^ 2 + 1) ^ 2 := by
    have : 1 ≤ Zp ε y0 w r ^ 2 + 1 := by nlinarith [sq_nonneg (Zp ε y0 w r)]
    nlinarith
  simp only [ud]
  have h3 : 0 ≤ Ap A0 ε y0 w r ^ 2 := sq_nonneg _
  nlinarith

theorem ud_le (hε : 0 < ε) (hεπ : ε < π) (hA0 : 0 ≤ A0) {r : ℝ} (hr : 0 ≤ r) :
    ud ε y0 A0 w r ≤ A0 ^ 2 * (Zb ε ^ 2 + 1) ^ 2 / 4 := by
  have hA := Ap_le (ε := ε) (y0 := y0) (w := w) hA0 hr
  have hA' : 0 ≤ Ap A0 ε y0 w r := by unfold Ap; positivity
  have hZ := Zp_sq_le (y0 := y0) (w := w) hε hεπ r
  simp only [ud]
  have h1 : Ap A0 ε y0 w r ^ 2 ≤ A0 ^ 2 := pow_le_pow_left₀ hA' hA 2
  have h2 : (Zp ε y0 w r ^ 2 + 1) ^ 2 ≤ (Zb ε ^ 2 + 1) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hZ 2
  have : Ap A0 ε y0 w r ^ 2 * (Zp ε y0 w r ^ 2 + 1) ^ 2 ≤ A0 ^ 2 * (Zb ε ^ 2 + 1) ^ 2 :=
    mul_le_mul h1 h2 (by positivity) (by positivity)
  linarith

theorem intervalIntegrable_ud (hw : Continuous w) (hε : 0 < ε) (hεπ : ε < π) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) : IntervalIntegrable (ud ε y0 A0 w) volume a b := by
  have h : ∀ t : ℝ, 0 ≤ t → IntervalIntegrable (ud ε y0 A0 w) volume 0 t := fun t ht =>
    (continuousOn_ud (A0 := A0) (y0 := y0) hw hε hεπ ht).intervalIntegrable_of_Icc ht
  exact (h a ha).symm.trans (h b hb)

theorem up_sub_ge (hw : Continuous w) (hε : 0 < ε) (hεπ : ε < π) (hA0 : 0 ≤ A0) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) :
    (t - s) * ((A0 * Real.exp (-(1 / 2) * ((Zb ε ^ 2 + 1) * t))) ^ 2 / 4) ≤
      up A0 ε y0 w t - up A0 ε y0 w s := by
  have ht : 0 ≤ t := hs.trans hst
  have e : up A0 ε y0 w t - up A0 ε y0 w s = ∫ v in s..t, ud ε y0 A0 w v :=
    intervalIntegral.integral_interval_sub_left (intervalIntegrable_ud hw hε hεπ le_rfl ht)
      (intervalIntegrable_ud hw hε hεπ le_rfl hs)
  rw [e]
  have h := intervalIntegral.integral_mono_on hst intervalIntegrable_const
    (intervalIntegrable_ud (A0 := A0) (y0 := y0) hw hε hεπ hs ht)
    (fun v hv => ud_ge (y0 := y0) hw hε hεπ hA0 (hs.trans hv.1) hv.2)
  rw [intervalIntegral.integral_const, smul_eq_mul] at h
  exact h

theorem up_le (hw : Continuous w) (hε : 0 < ε) (hεπ : ε < π) (hA0 : 0 ≤ A0) {t : ℝ}
    (ht : 0 ≤ t) : up A0 ε y0 w t ≤ t * (A0 ^ 2 * (Zb ε ^ 2 + 1) ^ 2 / 4) := by
  have h := intervalIntegral.integral_mono_on ht
    (intervalIntegrable_ud (A0 := A0) (y0 := y0) hw hε hεπ le_rfl ht) intervalIntegrable_const
    (fun v hv => ud_le (y0 := y0) (w := w) hε hεπ hA0 hv.1)
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h
  exact h

theorem up_nonneg' (hw : Continuous w) (hε : 0 < ε) (hεπ : ε < π) (hA0 : 0 ≤ A0) {t : ℝ}
    (ht : 0 ≤ t) : 0 ≤ up A0 ε y0 w t := by
  have := up_sub_ge (y0 := y0) hw hε hεπ hA0 le_rfl ht
  have h0 : up A0 ε y0 w 0 = 0 := by simp [up]
  rw [h0, sub_zero, sub_zero] at this
  have h1 : 0 ≤ t * ((A0 * Real.exp (-(1 / 2) * ((Zb ε ^ 2 + 1) * t))) ^ 2 / 4) := by positivity
  linarith

end IGBlueprint.Lib.ChartInst
