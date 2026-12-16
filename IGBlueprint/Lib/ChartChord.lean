import IGBlueprint.Lib.ChartItoA
import IGBlueprint.Lib.ChartAC

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal Real

/-! # The chordal picture of the window, along one path

In window time, with the clamped pole coordinate `Y` inside its clamp and the gap `g` of the
radial force point, the force point seen in the chart is `Vh = A cot((Y - g)/2) + C` and the
driver is `Wh = A Z + C`. Here: the angle `bb = (Y - g)/2` stays off the zeros of `sin`
(`sin_bb_ne`). -/

namespace IGBlueprint.Lib.ChartPath

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.GapPath IGBlueprint.Lib.WinDet
  IGBlueprint.Lib.ChartAC

theorem cot_sub_cot {x y : ℝ} (hx : Real.sin x ≠ 0) (hy : Real.sin y ≠ 0) :
    Real.cot x - Real.cot y = Real.sin (y - x) / (Real.sin x * Real.sin y) := by
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.sin_sub]
  field_simp

theorem sin_sub_mul_sin_add (a b : ℝ) :
    Real.sin (a - b) * Real.sin (a + b) = Real.sin a ^ 2 - Real.sin b ^ 2 := by
  rw [Real.sin_sub, Real.sin_add]
  linear_combination (-(Real.sin b ^ 2)) * Real.sin_sq_add_cos_sq a +
    (Real.sin a ^ 2) * Real.sin_sq_add_cos_sq b

theorem hasDerivAt_cot' {x : ℝ} (h : Real.sin x ≠ 0) :
    HasDerivAt Real.cot (-1 / Real.sin x ^ 2) x := by
  have e : Real.cot = fun y => Real.cos y / Real.sin y := funext Real.cot_eq_cos_div_sin
  rw [e]
  refine ((Real.hasDerivAt_cos x).div (Real.hasDerivAt_sin x) h).congr_deriv ?_
  congr 1
  linear_combination -(Real.sin_sq_add_cos_sq x)

theorem continuousAt_cot {x : ℝ} (h : Real.sin x ≠ 0) : ContinuousAt Real.cot x :=
  (hasDerivAt_cot' h).continuousAt

/-- FTC at an interior point of continuity. -/
theorem hasDerivAt_integral_of_mem {f : ℝ → ℝ} {T r : ℝ} (hT : 0 ≤ T)
    (hf : IntervalIntegrable f volume 0 T) (hr : r ∈ Ioo 0 T) (hc : ContinuousAt f r) :
    HasDerivAt (fun x => ∫ v in (0 : ℝ)..x, f v) (f r) r := by
  have hfi : IntegrableOn f (Icc 0 T) := (intervalIntegrable_iff_integrableOn_Icc_of_le hT).1 hf
  refine intervalIntegral.integral_hasDerivAt_right
    (hf.mono_set (by rw [uIcc_of_le hT, uIcc_of_le hr.1.le]; exact Icc_subset_Icc le_rfl hr.2.le))
    ⟨Icc 0 T, Icc_mem_nhds hr.1 hr.2, hfi.aestronglyMeasurable⟩ hc

/-- The hypotheses on the gap along one path, on `[0, T]`. -/
structure GapOn (w g : ℝ → ℝ) (T : ℝ) : Prop where
  cont : Continuous g
  range : ∀ r, g r ∈ Icc 0 (2 * π)
  eq : ∀ r ∈ Icc 0 T, g r = g 0 - (w r - w 0) + ∫ v in (0 : ℝ)..r, kg g v
  ae : ∀ᵐ r, r ∈ Icc 0 T → g r ∈ Ioo 0 (2 * π)
  kint : IntervalIntegrable (kg g) volume 0 T
  cint : IntervalIntegrable (fun r => (Real.sin (g r / 2))⁻¹) volume 0 T

/-- Half the angle from the force point to the pole. -/
def bb (ε y0 : ℝ) (w g : ℝ → ℝ) (r : ℝ) : ℝ := (Yp ε y0 w r - g r) / 2

/-- The driver in the chart. -/
def Wh (A0 ε y0 : ℝ) (w : ℝ → ℝ) (r : ℝ) : ℝ := Ap A0 ε y0 w r * Zp ε y0 w r + Cp A0 ε y0 w r

/-- The force point in the chart. -/
def Vh (A0 ε y0 : ℝ) (w g : ℝ → ℝ) (r : ℝ) : ℝ :=
  Ap A0 ε y0 w r * Real.cot (bb ε y0 w g r) + Cp A0 ε y0 w r

/-- The rate of `sin bb`. -/
def phiB (ε y0 : ℝ) (w g : ℝ → ℝ) (r : ℝ) : ℝ :=
  -Real.cos (bb ε y0 w g r) / (2 * Real.sin (Yp ε y0 w r / 2) * Real.sin (g r / 2))

variable {ε y0 A0 T : ℝ} {w g : ℝ → ℝ}

theorem sin_g_ne {r : ℝ} (h : g r ∈ Ioo 0 (2 * π)) : Real.sin (g r / 2) ≠ 0 :=
  (Real.sin_pos_of_pos_of_lt_pi (by linarith [h.1]) (by linarith [h.2])).ne'

theorem sin_g_nonneg (hG : GapOn w g T) (r : ℝ) : 0 ≤ Real.sin (g r / 2) :=
  Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [(hG.range r).1]) (by linarith [(hG.range r).2])

theorem intervalIntegrable_Zkg (hw : Continuous w) (hε : 0 < ε) (hεπ : ε < π) (hT : 0 ≤ T)
    (hG : GapOn w g T) :
    IntervalIntegrable (fun v => (Zp ε y0 w v - kg g v) / 2) volume 0 T :=
  ((intervalIntegrable_Zp hw hε hεπ hT).sub hG.kint).div_const 2

theorem bb_eq (hw : Continuous w) (hε : 0 < ε) (hεπ : ε < π) (hT : 0 ≤ T) (hG : GapOn w g T)
    {r : ℝ} (hr : r ∈ Icc 0 T) :
    bb ε y0 w g r = bb ε y0 w g 0 + ∫ v in (0 : ℝ)..r, (Zp ε y0 w v - kg g v) / 2 := by
  have hZi := intervalIntegrable_Zp (y0 := y0) hw hε hεπ hr.1
  have hki : IntervalIntegrable (kg g) volume 0 r :=
    hG.kint.mono_set (by rw [uIcc_of_le hT, uIcc_of_le hr.1]; exact Icc_subset_Icc le_rfl hr.2)
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub hZi hki]
  simp only [bb]
  rw [Yp_eq hw hε hεπ hr.1, hG.eq r hr, Yp_eq hw hε hεπ le_rfl]
  simp only [intervalIntegral.integral_same, sub_self]
  ring

/-- At an interior time off collisions, `bb` has derivative `(Z - kg)/2`. -/
theorem hasDerivAt_bb (hw : Continuous w) (hε : 0 < ε) (hεπ : ε < π) (hT : 0 ≤ T)
    (hG : GapOn w g T) {r : ℝ} (hr : r ∈ Ioo 0 T) (hgr : g r ∈ Ioo 0 (2 * π)) :
    HasDerivAt (bb ε y0 w g) ((Zp ε y0 w r - kg g r) / 2) r := by
  have hc : ContinuousAt (fun v => (Zp ε y0 w v - kg g v) / 2) r := by
    have hZ : ContinuousAt (Zp ε y0 w) r :=
      ((continuousOn_Zp (y0 := y0) hw hε hεπ hT).continuousAt (Icc_mem_nhds hr.1 hr.2))
    have hk : ContinuousAt (kg g) r :=
      ContinuousAt.comp (g := Real.cot) (f := fun v => g v / 2) (continuousAt_cot (sin_g_ne hgr))
        ((hG.cont.div_const 2).continuousAt)
    exact (hZ.sub hk).div_const 2
  have hI := hasDerivAt_integral_of_mem hT (intervalIntegrable_Zkg (y0 := y0) hw hε hεπ hT hG)
    hr hc
  refine (hI.const_add (bb ε y0 w g 0)).congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds hr.1 hr.2] with x hx
  exact bb_eq hw hε hεπ hT hG hx

theorem ac_bb (hw : Continuous w) (hε : 0 < ε) (hεπ : ε < π) (hT : 0 ≤ T) (hG : GapOn w g T) :
    AbsolutelyContinuousOnInterval (bb ε y0 w g) 0 T :=
  (ac_integral hT (intervalIntegrable_Zkg (y0 := y0) hw hε hεπ hT hG) (bb ε y0 w g 0)).congr
    fun x hx => (bb_eq hw hε hεπ hT hG (by rwa [uIcc_of_le hT] at hx)).symm

/-- The clearance of the pole from the driver on `[0, T]`. -/
def Inside (ε y0 : ℝ) (w : ℝ → ℝ) (T : ℝ) : Prop :=
  ∀ r ∈ Icc 0 T, Yp ε y0 w r ∈ Icc ε (2 * π - ε)

theorem intervalIntegrable_phiB (hw : Continuous w) (hε : 0 < ε) (hεπ : ε < π) (hT : 0 ≤ T)
    (hG : GapOn w g T) (hin : Inside ε y0 w T) :
    IntervalIntegrable (phiB ε y0 w g) volume 0 T := by
  have hY := continuousOn_Yp (y0 := y0) hw hε hεπ hT
  have hbb := (ac_bb (y0 := y0) hw hε hεπ hT hG).continuousOn
  rw [uIcc_of_le hT] at hbb
  have hc : ContinuousOn (fun r => -Real.cos (bb ε y0 w g r) / (2 * Real.sin (Yp ε y0 w r / 2)))
      (Icc 0 T) :=
    (Real.continuous_cos.comp_continuousOn hbb).neg.div
      (continuousOn_const.mul (Real.continuous_sin.comp_continuousOn (hY.div_const 2)))
      fun r hr => mul_ne_zero two_ne_zero (sin_ne_of_mem hε (hin r hr))
  have h := hG.cint.continuousOn_mul (by rw [uIcc_of_le hT]; exact hc)
  refine h.congr fun r _ => ?_
  simp only [phiB]
  ring

/-- **The angle from the force point to the pole stays off the zeros of `sin`.** -/
theorem sin_bb_ne (hw : Continuous w) (hε : 0 < ε) (hεπ : ε < π) (hT : 0 ≤ T)
    (hG : GapOn w g T) (hin : Inside ε y0 w T) (h0 : Real.sin (bb ε y0 w g 0) ≠ 0)
    {r : ℝ} (hr : r ∈ Icc 0 T) : Real.sin (bb ε y0 w g r) ≠ 0 := by
  have hF : AbsolutelyContinuousOnInterval (fun x => Real.sin (bb ε y0 w g x)) 0 T :=
    Real.lipschitzWith_sin.comp_absolutelyContinuousOnInterval (ac_bb hw hε hεπ hT hG)
  have hφ := intervalIntegrable_phiB (y0 := y0) hw hε hεπ hT hG hin
  have hd : ∀ᵐ x, x ∈ Ioo 0 T →
      HasDerivAt (fun x => Real.sin (bb ε y0 w g x))
        (Real.sin (bb ε y0 w g x) * phiB ε y0 w g x) x ∧
      HasDerivAt (fun x => ∫ v in (0 : ℝ)..x, phiB ε y0 w g v) (phiB ε y0 w g x) x := by
    filter_upwards [hG.ae] with x hx hmem
    have hgx := hx (Ioo_subset_Icc_self hmem)
    have hsg := sin_g_ne hgx
    have hYx := hin x (Ioo_subset_Icc_self hmem)
    have hsY := sin_ne_of_mem hε hYx
    have hb := hasDerivAt_bb (y0 := y0) hw hε hεπ hT hG hmem hgx
    refine ⟨(hb.sin).congr_deriv ?_, ?_⟩
    · -- `(Z - kg)/2 · cos bb = sin bb · φ`
      rw [Zp_of_mem hYx]
      simp only [kg, phiB]
      rw [cot_sub_cot hsY hsg]
      have e : g x / 2 - Yp ε y0 w x / 2 = -bb ε y0 w g x := by simp only [bb]; ring
      rw [e, Real.sin_neg]
      field_simp
    · refine hasDerivAt_integral_of_mem hT hφ hmem ?_
      have hYc : ContinuousAt (Yp ε y0 w) x :=
        (continuousOn_Yp hw hε hεπ hT).continuousAt (Icc_mem_nhds hmem.1 hmem.2)
      have hbc : ContinuousAt (bb ε y0 w g) x := hb.continuousAt
      have hgc : ContinuousAt g x := hG.cont.continuousAt
      exact (Real.continuous_cos.continuousAt.comp hbc).neg.div
        ((continuousAt_const.mul (Real.continuous_sin.continuousAt.comp (hYc.div_const 2))).mul
          (Real.continuous_sin.continuousAt.comp (hgc.div_const 2)))
        (mul_ne_zero (mul_ne_zero two_ne_zero hsY) hsg)
  have := eq_mul_exp_of_ae_deriv hT hF hφ hd r hr
  rw [this]
  exact mul_ne_zero h0 (Real.exp_pos _).ne'

end IGBlueprint.Lib.ChartPath
