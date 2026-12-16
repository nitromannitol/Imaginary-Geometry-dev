import IGBlueprint.Lib.ChartClock
import InteractingSLE.Spec.Sec2.AddMarksPath

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory InteractingSLE
open scoped NNReal Real ENNReal

/-! # One path of the window in clock time is a local `SLE_q(ρ)` path

With the inverse clock `τ`, the driver `Wh ∘ τ` and the force point `Vh ∘ τ` solve the integrated
Loewner equations of one force point, with driving function `b`, as long as
`√q b = Wh ∘ τ - R ∘ τ`. The force point is on the right when `sin bb > 0` at time `0`, on the
left when `sin bb < 0`. -/

namespace IGBlueprint.Lib.ChartPath

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.GapPath IGBlueprint.Lib.WinDet
  IGBlueprint.Lib.ChartAC

variable {q ρ ε y0 A0 T : ℝ} {w g τ : ℝ → ℝ}

theorem lt_of_coe_lt_ofReal {t : ℝ≥0} {U : ℝ} (ht : (t : ℝ≥0∞) < ENNReal.ofReal U) :
    (t : ℝ) < U := by
  have := (ENNReal.lt_ofReal_iff_toReal_lt ENNReal.coe_ne_top).1 ht
  simpa using this

theorem sin_pos_of_mem (hε : 0 < ε) {r : ℝ} (hin : Yp ε y0 w r ∈ Icc ε (2 * π - ε)) :
    0 < Real.sin (Yp ε y0 w r / 2) :=
  Real.sin_pos_of_pos_of_lt_pi (by linarith [hin.1]) (by linarith [hin.2])

theorem sin_bb_pos (hw : Continuous w) (hε : 0 < ε) (hεπ : ε < π) (hT : 0 ≤ T)
    (hG : GapOn w g T) (hin : Inside ε y0 w T) (h0 : 0 < Real.sin (bb ε y0 w g 0))
    {r : ℝ} (hr : r ∈ Icc 0 T) : 0 < Real.sin (bb ε y0 w g r) := by
  by_contra hneg
  push_neg at hneg
  have hc : ContinuousOn (fun x => Real.sin (bb ε y0 w g x)) (Icc 0 r) := by
    have h := (ac_bb (y0 := y0) hw hε hεπ hr.1 (T := r)
      ⟨hG.cont, hG.range, fun x hx => hG.eq x ⟨hx.1, hx.2.trans hr.2⟩,
        by filter_upwards [hG.ae] with x hx hx' using hx ⟨hx'.1, hx'.2.trans hr.2⟩,
        hG.kint.mono_set (by rw [uIcc_of_le hr.1, uIcc_of_le hT]; exact Icc_subset_Icc le_rfl hr.2),
        hG.cint.mono_set (by rw [uIcc_of_le hr.1, uIcc_of_le hT]; exact Icc_subset_Icc le_rfl hr.2)⟩
      ).continuousOn
    rw [uIcc_of_le hr.1] at h
    exact Real.continuous_sin.comp_continuousOn h
  obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc' hr.1 hc ⟨hneg, h0.le⟩
  exact sin_bb_ne hw hε hεπ hT hG hin h0.ne' ⟨hx.1, hx.2.trans hr.2⟩ hx0

theorem sin_bb_neg (hw : Continuous w) (hε : 0 < ε) (hεπ : ε < π) (hT : 0 ≤ T)
    (hG : GapOn w g T) (hin : Inside ε y0 w T) (h0 : Real.sin (bb ε y0 w g 0) < 0)
    {r : ℝ} (hr : r ∈ Icc 0 T) : Real.sin (bb ε y0 w g r) < 0 := by
  by_contra hpos
  push_neg at hpos
  have hc : ContinuousOn (fun x => Real.sin (bb ε y0 w g x)) (Icc 0 r) := by
    have h := (ac_bb (y0 := y0) hw hε hεπ hr.1 (T := r)
      ⟨hG.cont, hG.range, fun x hx => hG.eq x ⟨hx.1, hx.2.trans hr.2⟩,
        by filter_upwards [hG.ae] with x hx hx' using hx ⟨hx'.1, hx'.2.trans hr.2⟩,
        hG.kint.mono_set (by rw [uIcc_of_le hr.1, uIcc_of_le hT]; exact Icc_subset_Icc le_rfl hr.2),
        hG.cint.mono_set (by rw [uIcc_of_le hr.1, uIcc_of_le hT]; exact Icc_subset_Icc le_rfl hr.2)⟩
      ).continuousOn
    rw [uIcc_of_le hr.1] at h
    exact Real.continuous_sin.comp_continuousOn h
  obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc hr.1 hc ⟨h0.le, hpos⟩
  exact sin_bb_ne hw hε hεπ hT hG hin h0.ne ⟨hx.1, hx.2.trans hr.2⟩ hx0

/-- The data of one window path, with an inverse clock. -/
structure ClockPath (q ρ ε y0 A0 : ℝ) (w g : ℝ → ℝ) (T : ℝ) (τ : ℝ → ℝ) (b : ℝ≥0 → ℝ) :
    Prop where
  hw : Continuous w
  hε : 0 < ε
  hεπ : ε < π
  hT : 0 ≤ T
  hA0 : 0 < A0
  gap : GapOn w g T
  inside : Inside ε y0 w T
  sin0 : Real.sin (bb ε y0 w g 0) ≠ 0
  inv : IsInvClock A0 ε y0 w T τ
  cont : ContinuousOn τ (Icc 0 (up A0 ε y0 w T))
  drive : ∀ s : ℝ≥0, (s : ℝ) ≤ up A0 ε y0 w T →
    Real.sqrt q * b s = Wh A0 ε y0 w (τ s) - Rp ρ ε y0 A0 w g (τ s)

namespace ClockPath

variable {b : ℝ≥0 → ℝ} (h : ClockPath q ρ ε y0 A0 w g T τ b)
include h

theorem sin_ne {r : ℝ} (hr : r ∈ Icc 0 T) : Real.sin (bb ε y0 w g r) ≠ 0 :=
  sin_bb_ne h.hw h.hε h.hεπ h.hT h.gap h.inside h.sin0 hr

theorem tau_mem {v : ℝ} (hv : v ∈ Icc 0 (up A0 ε y0 w T)) : τ v ∈ Icc 0 T := (h.inv v hv).1

theorem tau_zero : τ 0 = 0 := by
  have e := h.inv.up_eq h.hw h.hε h.hεπ h.hA0 (x := 0) ⟨le_rfl, h.hT⟩
  rwa [up_zero] at e

theorem Vh_sub_Wh_eq {r : ℝ} (hr : r ∈ Icc 0 T) :
    Vh A0 ε y0 w g r - Wh A0 ε y0 w r = Ap A0 ε y0 w r * Real.sin (g r / 2) /
      (Real.sin (bb ε y0 w g r) * Real.sin (Yp ε y0 w r / 2)) :=
  Vh_sub_Wh h.hε (h.inside r hr) (h.sin_ne hr)

theorem continuousOn_Wh : ContinuousOn (Wh A0 ε y0 w) (Icc 0 T) :=
  ((continuousOn_Ap h.hw h.hε h.hεπ h.hT).mul (continuousOn_Zp h.hw h.hε h.hεπ h.hT)).add
    fun r hr => (hasDerivWithinAt_Cp h.hw h.hε h.hεπ h.hT hr).continuousWithinAt

theorem continuousOn_Vh : ContinuousOn (Vh A0 ε y0 w g) (Icc 0 T) := by
  have hbb := (ac_bb (y0 := y0) h.hw h.hε h.hεπ h.hT h.gap).continuousOn
  rw [uIcc_of_le h.hT] at hbb
  have hcot : ContinuousOn (fun r => Real.cot (bb ε y0 w g r)) (Icc 0 T) := fun r hr =>
    ((continuousAt_cot (h.sin_ne hr)).comp_continuousWithinAt (hbb r hr))
  exact ((continuousOn_Ap h.hw h.hε h.hεπ h.hT).mul hcot).add
    fun r hr => (hasDerivWithinAt_Cp h.hw h.hε h.hεπ h.hT hr).continuousWithinAt

theorem continuousOn_clock {F : ℝ → ℝ} (hF : ContinuousOn F (Icc 0 T)) :
    ContinuousOn (fun t : ℝ≥0 => F (τ t)) {t : ℝ≥0 | (t : ℝ≥0∞) < ENNReal.ofReal (up A0 ε y0 w T)} := by
  have hsub : MapsTo (fun t : ℝ≥0 => (t : ℝ)) {t : ℝ≥0 | (t : ℝ≥0∞) < ENNReal.ofReal (up A0 ε y0 w T)}
      (Icc 0 (up A0 ε y0 w T)) := by
    intro t ht
    simp only [mem_setOf_eq] at ht
    exact ⟨t.coe_nonneg, (lt_of_coe_lt_ofReal ht).le⟩
  refine (hF.comp h.cont fun v hv => h.tau_mem hv).comp NNReal.continuous_coe.continuousOn hsub

/-- The singular drift of the driver in clock time. -/
theorem W_eq {s : ℝ≥0} (hs : (s : ℝ) ≤ up A0 ε y0 w T) :
    Wh A0 ε y0 w (τ s) = Real.sqrt q * b s +
      ∫ v in (0 : ℝ)..s, ρ / (Wh A0 ε y0 w (τ v) - Vh A0 ε y0 w g (τ v)) := by
  have hv : (s : ℝ) ∈ Icc 0 (up A0 ε y0 w T) := ⟨s.coe_nonneg, hs⟩
  rw [h.drive s hs, integral_clock h.hw h.hε h.hεπ h.hA0 h.inv
    (fun r => ρ / (Wh A0 ε y0 w r - Vh A0 ε y0 w g r)) hv,
    Rp_eq h.hw h.hε h.hεπ h.hT h.hA0 h.gap h.inside h.sin0 (h.tau_mem hv)]
  have e : ∫ r in (0 : ℝ)..τ s, ud ε y0 A0 w r * (ρ / (Wh A0 ε y0 w r - Vh A0 ε y0 w g r)) =
      ∫ r in (0 : ℝ)..τ s, ρ * ud ε y0 A0 w r / (Wh A0 ε y0 w r - Vh A0 ε y0 w g r) :=
    intervalIntegral.integral_congr fun r _ => by ring
  rw [e]; ring

/-- The force point in clock time. -/
theorem V_eq {s : ℝ≥0} (hs : (s : ℝ) ≤ up A0 ε y0 w T) :
    Vh A0 ε y0 w g (τ s) = Vh A0 ε y0 w g 0 +
      ∫ v in (0 : ℝ)..s, 2 / (Vh A0 ε y0 w g (τ v) - Wh A0 ε y0 w (τ v)) := by
  have hv : (s : ℝ) ∈ Icc 0 (up A0 ε y0 w T) := ⟨s.coe_nonneg, hs⟩
  rw [integral_clock h.hw h.hε h.hεπ h.hA0 h.inv
    (fun r => 2 / (Vh A0 ε y0 w g r - Wh A0 ε y0 w r)) hv,
    Vh_eq h.hw h.hε h.hεπ h.hT h.hA0 h.gap h.inside h.sin0 (h.tau_mem hv)]
  congr 1
  refine intervalIntegral.integral_congr fun r _ => ?_
  simp only [fV]; ring

theorem integrable_gap {s : ℝ≥0} (hs : (s : ℝ) ≤ up A0 ε y0 w T) :
    IntervalIntegrable (fun v => (Wh A0 ε y0 w (τ v) - Vh A0 ε y0 w g (τ v))⁻¹) volume 0 s := by
  have hv : (s : ℝ) ∈ Icc 0 (up A0 ε y0 w T) := ⟨s.coe_nonneg, hs⟩
  refine intervalIntegrable_clock (h := fun r => (Wh A0 ε y0 w r - Vh A0 ε y0 w g r)⁻¹)
    h.hw h.hε h.hεπ h.hA0 h.inv hv ?_
  have hf : IntervalIntegrable (fV ε y0 A0 w g) volume 0 (τ s) :=
    (intervalIntegrable_fV (A0 := A0) h.hw h.hε h.hεπ h.hT h.hA0 h.gap h.inside
    h.sin0).mono_set (by
      rw [uIcc_of_le h.hT, uIcc_of_le (h.tau_mem hv).1]
      exact Icc_subset_Icc le_rfl (h.tau_mem hv).2)
  refine (intervalIntegrable_congr fun r _ => ?_).1 (hf.const_mul (-1 / 2))
  simp only [fV]
  rw [show Wh A0 ε y0 w r - Vh A0 ε y0 w g r = -(Vh A0 ε y0 w g r - Wh A0 ε y0 w r) by ring]
  by_cases h0 : Vh A0 ε y0 w g r - Wh A0 ε y0 w r = 0
  · simp [h0]
  · field_simp

/-- The collision times of the clock path are null. -/
theorem volume_collision :
    volume {s : ℝ | 0 ≤ s ∧ s ≤ up A0 ε y0 w T ∧
      Wh A0 ε y0 w (τ s) = Vh A0 ε y0 w g (τ s)} = 0 := by
  set N := {r : ℝ | r ∈ Icc 0 T ∧ g r ∉ Ioo 0 (2 * π)}
  have hN : volume N = 0 := by
    have := h.gap.ae
    rw [ae_iff] at this
    refine measure_mono_null (fun r hr => ?_) this
    simp only [mem_setOf_eq, not_imp]
    exact hr
  refine measure_mono_null ?_ (volume_image_up (A0 := A0) (y0 := y0) h.hw h.hε h.hεπ h.hT
    (N := N) (fun r hr => hr.1) hN)
  rintro s ⟨hs0, hsU, he⟩
  have hv : s ∈ Icc 0 (up A0 ε y0 w T) := ⟨hs0, hsU⟩
  refine ⟨τ s, ⟨h.tau_mem hv, fun hg => ?_⟩, (h.inv s hv).2⟩
  have hd := h.Vh_sub_Wh_eq (h.tau_mem hv)
  rw [he, sub_self] at hd
  have hA := (Ap_pos (ε := ε) (y0 := y0) (w := w) h.hA0 (τ s)).ne'
  have hsY := sin_ne_of_mem h.hε (h.inside _ (h.tau_mem hv))
  have := (div_ne_zero (mul_ne_zero hA (sin_g_ne hg))
    (mul_ne_zero (h.sin_ne (h.tau_mem hv)) hsY))
  exact this hd.symm

theorem Wh_le_Vh (hpos : 0 < Real.sin (bb ε y0 w g 0)) {r : ℝ} (hr : r ∈ Icc 0 T) :
    Wh A0 ε y0 w r ≤ Vh A0 ε y0 w g r := by
  have hd := h.Vh_sub_Wh_eq hr
  have hA := Ap_pos (ε := ε) (y0 := y0) (w := w) h.hA0 r
  have hsb := sin_bb_pos h.hw h.hε h.hεπ h.hT h.gap h.inside hpos hr
  have hsY := sin_pos_of_mem h.hε (h.inside r hr)
  have : 0 ≤ Vh A0 ε y0 w g r - Wh A0 ε y0 w r := by
    rw [hd]; have := sin_g_nonneg h.gap r; positivity
  linarith

theorem Vh_le_Wh (hneg : Real.sin (bb ε y0 w g 0) < 0) {r : ℝ} (hr : r ∈ Icc 0 T) :
    Vh A0 ε y0 w g r ≤ Wh A0 ε y0 w r := by
  have hd := h.Vh_sub_Wh_eq hr
  have hA := Ap_pos (ε := ε) (y0 := y0) (w := w) h.hA0 r
  have hsb := sin_bb_neg h.hw h.hε h.hεπ h.hT h.gap h.inside hneg hr
  have hsY := sin_pos_of_mem h.hε (h.inside r hr)
  have : Vh A0 ε y0 w g r - Wh A0 ε y0 w r ≤ 0 := by
    rw [hd]
    exact div_nonpos_of_nonneg_of_nonpos (mul_nonneg hA.le (sin_g_nonneg h.gap r))
      (mul_nonpos_of_nonpos_of_nonneg hsb.le hsY.le)
  linarith

end ClockPath

end IGBlueprint.Lib.ChartPath
