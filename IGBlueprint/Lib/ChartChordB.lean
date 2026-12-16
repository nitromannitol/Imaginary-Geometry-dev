import IGBlueprint.Lib.ChartChord

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal Real

/-! # The chordal picture of the window: the force point and the singular drift

Along one path, in window time:
* `Vh - Wh = A sin(g/2) / (sin bb · sin(Y/2))` (`Vh_sub_Wh`);
* the force point moves by `Vh = Vh₀ + ∫ 2 u̇ / (Vh - Wh)` (`Vh_eq`);
* the singular part is `R = ∫ ρ u̇ / (Wh - Vh)` (`Rp_eq`). -/

namespace IGBlueprint.Lib.ChartPath

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.GapPath IGBlueprint.Lib.WinDet
  IGBlueprint.Lib.ChartAC

variable {ρ ε y0 A0 T : ℝ} {w g : ℝ → ℝ}

/-- The rate of the force point in window time. -/
def fV (ε y0 A0 : ℝ) (w g : ℝ → ℝ) (r : ℝ) : ℝ :=
  2 * ud ε y0 A0 w r / (Vh A0 ε y0 w g r - Wh A0 ε y0 w r)

theorem Wh_zero : Wh A0 ε y0 w 0 = 0 := by
  simp only [Wh, Ap_zero, Cp_zero]; ring

theorem Vh_sub_Wh (hε : 0 < ε) {r : ℝ} (hin : Yp ε y0 w r ∈ Icc ε (2 * π - ε))
    (hsb : Real.sin (bb ε y0 w g r) ≠ 0) :
    Vh A0 ε y0 w g r - Wh A0 ε y0 w r = Ap A0 ε y0 w r * Real.sin (g r / 2) /
      (Real.sin (bb ε y0 w g r) * Real.sin (Yp ε y0 w r / 2)) := by
  have hsY := sin_ne_of_mem hε hin
  simp only [Vh, Wh]
  rw [Zp_of_mem hin]
  have h := cot_sub_cot hsb hsY
  have e : Yp ε y0 w r / 2 - bb ε y0 w g r = g r / 2 := by simp only [bb]; ring
  rw [e] at h
  rw [show Ap A0 ε y0 w r * Real.cot (bb ε y0 w g r) + Cp A0 ε y0 w r -
      (Ap A0 ε y0 w r * Real.cot (Yp ε y0 w r / 2) + Cp A0 ε y0 w r) =
      Ap A0 ε y0 w r * (Real.cot (bb ε y0 w g r) - Real.cot (Yp ε y0 w r / 2)) by ring, h]
  ring

theorem fV_eq (hε : 0 < ε) (hA0 : 0 < A0) {r : ℝ} (hin : Yp ε y0 w r ∈ Icc ε (2 * π - ε))
    (hsb : Real.sin (bb ε y0 w g r) ≠ 0) :
    fV ε y0 A0 w g r = 2 * ud ε y0 A0 w r * Real.sin (bb ε y0 w g r) *
      Real.sin (Yp ε y0 w r / 2) / Ap A0 ε y0 w r * (Real.sin (g r / 2))⁻¹ := by
  have hsY := sin_ne_of_mem hε hin
  have hA := (Ap_pos (ε := ε) (y0 := y0) (w := w) hA0 r).ne'
  simp only [fV]
  rw [Vh_sub_Wh hε hin hsb]
  by_cases hsg : Real.sin (g r / 2) = 0
  · simp [hsg]
  · field_simp

theorem intervalIntegrable_fV (hw : Continuous w) (hε : 0 < ε) (hεπ : ε < π) (hT : 0 ≤ T)
    (hA0 : 0 < A0) (hG : GapOn w g T) (hin : Inside ε y0 w T)
    (h0 : Real.sin (bb ε y0 w g 0) ≠ 0) :
    IntervalIntegrable (fV ε y0 A0 w g) volume 0 T := by
  have hY := continuousOn_Yp (y0 := y0) hw hε hεπ hT
  have hbb := (ac_bb (y0 := y0) hw hε hεπ hT hG).continuousOn
  rw [uIcc_of_le hT] at hbb
  have hc : ContinuousOn (fun r => 2 * ud ε y0 A0 w r * Real.sin (bb ε y0 w g r) *
      Real.sin (Yp ε y0 w r / 2) / Ap A0 ε y0 w r) (Icc 0 T) :=
    (((continuousOn_const.mul (continuousOn_ud hw hε hεπ hT)).mul
      (Real.continuous_sin.comp_continuousOn hbb)).mul
      (Real.continuous_sin.comp_continuousOn (hY.div_const 2))).div
      (continuousOn_Ap hw hε hεπ hT) fun r _ => (Ap_pos hA0 r).ne'
  have h := hG.cint.continuousOn_mul (by rw [uIcc_of_le hT]; exact hc)
  refine h.congr fun r hr => ?_
  rw [uIoc_of_le hT] at hr
  have hr' : r ∈ Icc 0 T := Ioc_subset_Icc_self hr
  exact (fV_eq hε hA0 (hin r hr') (sin_bb_ne hw hε hεπ hT hG hin h0 hr')).symm

/-- The key identity of the force point rate. -/
theorem deriv_Vh_eq (hε : 0 < ε) (hA0 : 0 < A0) {r : ℝ} (hin : Yp ε y0 w r ∈ Icc ε (2 * π - ε))
    (hsb : Real.sin (bb ε y0 w g r) ≠ 0) (hsg : Real.sin (g r / 2) ≠ 0) :
    Ad ε y0 A0 w r * Real.cot (bb ε y0 w g r) +
      Ap A0 ε y0 w r * (-1 / Real.sin (bb ε y0 w g r) ^ 2 * ((Zp ε y0 w r - kg g r) / 2)) +
      -(Ap A0 ε y0 w r) * (Zp ε y0 w r ^ 2 + 1) * Zp ε y0 w r / 2 = fV ε y0 A0 w g r := by
  have hsY := sin_ne_of_mem hε hin
  have hA := (Ap_pos (ε := ε) (y0 := y0) (w := w) hA0 r).ne'
  have hZk : Zp ε y0 w r - kg g r =
      -Real.sin (bb ε y0 w g r) / (Real.sin (Yp ε y0 w r / 2) * Real.sin (g r / 2)) := by
    rw [Zp_of_mem hin]
    simp only [kg]
    rw [cot_sub_cot hsY hsg]
    have e : g r / 2 - Yp ε y0 w r / 2 = -bb ε y0 w g r := by simp only [bb]; ring
    rw [e, Real.sin_neg]
  have hZ2 : Zp ε y0 w r ^ 2 + 1 = 1 / Real.sin (Yp ε y0 w r / 2) ^ 2 := by
    rw [Zp_of_mem hin]; exact cot_sq_add_one hsY
  have hZ : Zp ε y0 w r = Real.cos (Yp ε y0 w r / 2) / Real.sin (Yp ε y0 w r / 2) := by
    rw [Zp_of_mem hin, Real.cot_eq_cos_div_sin]
  have key : Real.sin (Yp ε y0 w r / 2) ^ 2 - Real.sin (g r / 2) *
      (Real.cos (bb ε y0 w g r) * Real.sin (Yp ε y0 w r / 2) +
        Real.cos (Yp ε y0 w r / 2) * Real.sin (bb ε y0 w g r)) =
      Real.sin (bb ε y0 w g r) ^ 2 := by
    have h := sin_sub_mul_sin_add (Yp ε y0 w r / 2) (bb ε y0 w g r)
    have e : Yp ε y0 w r / 2 - bb ε y0 w g r = g r / 2 := by simp only [bb]; ring
    rw [e, Real.sin_add] at h
    linarith
  simp only [fV, Ad, ud]
  rw [Vh_sub_Wh hε hin hsb, hZk, hZ2, Real.cot_eq_cos_div_sin (bb ε y0 w g r)]
  rw [hZ]
  set sa := Real.sin (Yp ε y0 w r / 2)
  set ca := Real.cos (Yp ε y0 w r / 2)
  set sb := Real.sin (bb ε y0 w g r)
  set cb := Real.cos (bb ε y0 w g r)
  set sc := Real.sin (g r / 2)
  set A := Ap A0 ε y0 w r
  have lhs : -A * (1 / sa ^ 2) / 2 * (cb / sb) + A * (-1 / sb ^ 2 * (-sb / (sa * sc) / 2)) +
      -A * (1 / sa ^ 2) * (ca / sa) / 2 =
      A / (2 * sa ^ 3 * sb * sc) * (sa ^ 2 - sc * (cb * sa + ca * sb)) := by
    field_simp
    ring
  rw [lhs, key]
  field_simp
  ring

/-- **The force point in window time.** -/
theorem Vh_eq (hw : Continuous w) (hε : 0 < ε) (hεπ : ε < π) (hT : 0 ≤ T) (hA0 : 0 < A0)
    (hG : GapOn w g T) (hin : Inside ε y0 w T) (h0 : Real.sin (bb ε y0 w g 0) ≠ 0)
    {r : ℝ} (hr : r ∈ Icc 0 T) :
    Vh A0 ε y0 w g r = Vh A0 ε y0 w g 0 + ∫ v in (0 : ℝ)..r, fV ε y0 A0 w g v := by
  have hsb : ∀ x ∈ Icc 0 T, Real.sin (bb ε y0 w g x) ≠ 0 := fun x hx =>
    sin_bb_ne hw hε hεπ hT hG hin h0 hx
  -- absolute continuity of `Vh`
  have hAac : AbsolutelyContinuousOnInterval (Ap A0 ε y0 w) 0 T :=
    (ac_integral hT ((continuousOn_Ad (A0 := A0) (y0 := y0) hw hε hεπ hT).intervalIntegrable_of_Icc
      hT) A0).congr fun x hx => (A_eq hw hε hεπ (by rw [uIcc_of_le hT] at hx; exact hx.1)).symm
  have hCac : AbsolutelyContinuousOnInterval (Cp A0 ε y0 w) 0 T := by
    refine (ac_integral hT ((continuousOn_Cd (A0 := A0) (y0 := y0) hw hε hεπ
      hT).intervalIntegrable_of_Icc hT) (Cp A0 ε y0 w 0)).congr fun x hx => ?_
    rw [uIcc_of_le hT] at hx
    exact (eq_add_integral_of_hasDerivWithinAt hx.1
      (fun r hr => hasDerivWithinAt_Cp hw hε hεπ hx.1 hr)
      (continuousOn_Cd hw hε hεπ hx.1)).symm
  have hcot : AbsolutelyContinuousOnInterval (fun x => Real.cot (bb ε y0 w g x)) 0 T :=
    ac_cot_comp (ac_bb hw hε hεπ hT hG) fun x hx => hsb x (by rwa [uIcc_of_le hT] at hx)
  have hVac : AbsolutelyContinuousOnInterval (Vh A0 ε y0 w g) 0 T :=
    (hAac.fun_mul hcot).fun_add hCac
  have hfi := intervalIntegrable_fV (A0 := A0) hw hε hεπ hT hA0 hG hin h0
  refine eq_of_ae_deriv hT hVac hfi ?_ r hr
  filter_upwards [hG.ae] with x hx hmem
  have hxI : x ∈ Icc 0 T := Ioo_subset_Icc_self hmem
  have hgx := hx hxI
  have hsg := sin_g_ne hgx
  have hnhds : Icc 0 T ∈ 𝓝 x := Icc_mem_nhds hmem.1 hmem.2
  have hA := (hasDerivWithinAt_Ap (A0 := A0) (y0 := y0) hw hε hεπ hT hxI).hasDerivAt hnhds
  have hC := (hasDerivWithinAt_Cp (A0 := A0) (y0 := y0) hw hε hεπ hT hxI).hasDerivAt hnhds
  have hb := hasDerivAt_bb (y0 := y0) hw hε hεπ hT hG hmem hgx
  have hc := (hasDerivAt_cot' (hsb x hxI)).comp x hb
  have hV : HasDerivAt (Vh A0 ε y0 w g) (fV ε y0 A0 w g x) x := by
    have h := (hA.mul hc).add hC
    rw [← deriv_Vh_eq hε hA0 (hin x hxI) (hsb x hxI) hsg]
    exact h.congr_deriv (by simp only [Ad, Function.comp_apply])
  refine ⟨hV, hasDerivAt_integral_of_mem hT hfi hmem ?_⟩
  -- continuity of the rate at `x`
  have hW : ContinuousAt (Wh A0 ε y0 w) x := by
    have hZ : ContinuousAt (Zp ε y0 w) x :=
      (continuousOn_Zp (y0 := y0) hw hε hεπ hT).continuousAt hnhds
    exact (hA.continuousAt.mul hZ).add hC.continuousAt
  have hu : ContinuousAt (ud ε y0 A0 w) x := (continuousOn_ud hw hε hεπ hT).continuousAt hnhds
  have hne : Vh A0 ε y0 w g x - Wh A0 ε y0 w x ≠ 0 := by
    rw [Vh_sub_Wh hε (hin x hxI) (hsb x hxI)]
    exact div_ne_zero (mul_ne_zero (Ap_pos hA0 x).ne' hsg)
      (mul_ne_zero (hsb x hxI) (sin_ne_of_mem hε (hin x hxI)))
  exact (continuousAt_const.mul hu).div (hV.continuousAt.sub hW) hne

/-- The singular density off collisions. -/
theorem Rd_eq (hε : 0 < ε) (hA0 : 0 < A0) {r : ℝ} (hin : Yp ε y0 w r ∈ Icc ε (2 * π - ε))
    (hsb : Real.sin (bb ε y0 w g r) ≠ 0) (hsg : Real.sin (g r / 2) ≠ 0) :
    Rd ρ ε y0 A0 w g r = ρ * ud ε y0 A0 w r / (Wh A0 ε y0 w r - Vh A0 ε y0 w g r) := by
  have hsY := sin_ne_of_mem hε hin
  have hA := (Ap_pos (ε := ε) (y0 := y0) (w := w) hA0 r).ne'
  have hZk : Zp ε y0 w r - kg g r =
      -Real.sin (bb ε y0 w g r) / (Real.sin (Yp ε y0 w r / 2) * Real.sin (g r / 2)) := by
    rw [Zp_of_mem hin]
    simp only [kg]
    rw [cot_sub_cot hsY hsg]
    have e : g r / 2 - Yp ε y0 w r / 2 = -bb ε y0 w g r := by simp only [bb]; ring
    rw [e, Real.sin_neg]
  have hZ2 : Zp ε y0 w r ^ 2 + 1 = 1 / Real.sin (Yp ε y0 w r / 2) ^ 2 := by
    rw [Zp_of_mem hin]; exact cot_sq_add_one hsY
  have hWV : Wh A0 ε y0 w r - Vh A0 ε y0 w g r = -(Vh A0 ε y0 w g r - Wh A0 ε y0 w r) := by ring
  simp only [Rd, ud]
  rw [hWV, Vh_sub_Wh hε hin hsb, show ρ * Zp ε y0 w r - ρ * kg g r =
    ρ * (Zp ε y0 w r - kg g r) by ring, hZk, hZ2]
  field_simp

/-- **The singular part as a drift from the force point.** -/
theorem Rp_eq (hw : Continuous w) (hε : 0 < ε) (hεπ : ε < π) (hT : 0 ≤ T) (hA0 : 0 < A0)
    (hG : GapOn w g T) (hin : Inside ε y0 w T) (h0 : Real.sin (bb ε y0 w g 0) ≠ 0)
    {r : ℝ} (hr : r ∈ Icc 0 T) :
    Rp ρ ε y0 A0 w g r = ∫ v in (0 : ℝ)..r,
      ρ * ud ε y0 A0 w v / (Wh A0 ε y0 w v - Vh A0 ε y0 w g v) := by
  simp only [Rp]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hG.ae] with x hx hmem
  rw [uIoc_of_le hr.1] at hmem
  have hxI : x ∈ Icc 0 T := ⟨hmem.1.le, hmem.2.trans hr.2⟩
  exact Rd_eq hε hA0 (hin x hxI) (sin_bb_ne hw hε hεπ hT hG hin h0 hxI) (sin_g_ne (hx hxI))

end IGBlueprint.Lib.ChartPath
