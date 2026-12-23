import IGBlueprint.Lib.N24_1FinExit
import IGBlueprint.Lib.WinDet
import IGBlueprint.Lib.ChartChord

/-!
# Node 24.1: the canonical window of the opening

With the deterministic clamp level `eps o`, the canonical pole of the opening keeps its clearance as
long as the tips stay in the closed half disk of radius `R` (`inside_of_tips`), and such times are
bounded by `exitBd o`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Set Topology Metric
open QuantumZipper (fwdMap fwdHull)
open scoped NNReal ENNReal ComplexConjugate Interval

namespace IGBlueprint.Lib.N24_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.SW IGBlueprint.Lib.WinDet IGBlueprint.Lib.GapPath
  IGBlueprint.Lib.ChartPath

/-- The deterministic clamp level of the opening. -/
def eps (o : Opening) : ℝ := (Real.pi - 2 * Real.arctan (cotBd o)) / 2

theorem eps_pos (o : Opening) : 0 < eps o := by
  have := Real.arctan_lt_pi_div_two (cotBd o)
  unfold eps; linarith

theorem cotBd_nonneg {o : Opening} (hR : 0 < o.R) : 0 ≤ cotBd o := by unfold cotBd; positivity

theorem eps_lt {o : Opening} (hR : 0 < o.R) : 2 * eps o ≤ Real.pi := by
  have := Real.arctan_nonneg.2 (cotBd_nonneg hR)
  unfold eps; linarith

theorem eps_lt_pi {o : Opening} (hR : 0 < o.R) : eps o < Real.pi := by
  have := eps_lt hR; have := eps_pos o; linarith

theorem cot_eq_tan (y : ℝ) : Real.cot (y / 2) = Real.tan (Real.pi / 2 - y / 2) := by
  rw [Real.tan_pi_div_two_sub, Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos, inv_div]

/-- A bound for the cotangent of the half angle keeps the angle inside. -/
theorem mem_of_cot {o : Opening} {y : ℝ} (hy : y ∈ Ioo 0 (2 * Real.pi))
    (h : |Real.cot (y / 2)| ≤ cotBd o) : y ∈ Icc (2 * eps o) (2 * Real.pi - 2 * eps o) := by
  rw [cot_eq_tan] at h
  have h1 : Real.arctan (Real.tan (Real.pi / 2 - y / 2)) = Real.pi / 2 - y / 2 :=
    Real.arctan_tan (by linarith [hy.2]) (by linarith [hy.1])
  have h2 := Real.arctan_mono (abs_le.1 h).1
  have h3 := Real.arctan_mono (abs_le.1 h).2
  rw [Real.arctan_neg] at h2
  rw [h1] at h2 h3
  unfold eps
  constructor <;> linarith

theorem pivot_mem {o : Opening} (hz : 8 * o.R < o.z.im) (hR : 0 < o.R) :
    o.pivot ∈ Icc (2 * eps o) (2 * Real.pi - 2 * eps o) := by
  have hz0 : 0 < o.z.im := by linarith
  refine mem_of_cot (pivot_spec o hz0).1 ?_
  have h := re_eq o hz0
  have h7 : 0 < 7 * o.R := by linarith
  have e : |o.z.re| = o.z.im * |Real.cot (o.pivot / 2)| := by
    rw [h, abs_neg, abs_mul, abs_of_pos hz0]
  rw [cotBd, le_div_iff₀ h7]
  have h1 : 0 ≤ |Real.cot (o.pivot / 2)| := abs_nonneg _
  rw [e]
  nlinarith

/-- The driver as a path on the real line. -/
def wp (W : Angle) : ℝ → ℝ := fun r => W r.toNNReal

theorem continuous_wp {W : Angle} (hW : Continuous W) : Continuous (wp W) :=
  hW.comp continuous_real_toNNReal

theorem wp_zero (W : Angle) : wp W 0 = W 0 := by simp [wp]

/-- The canonical pole angle, scale, translation and clock of the opening. -/
def Θo (o : Opening) (W : Angle) : ℝ → ℝ := θp (th0 o) (eps o) o.pivot (wp W)
def Ao (o : Opening) (W : Angle) : ℝ → ℝ := Ap o.z.im (eps o) o.pivot (wp W)
def Co (o : Opening) (W : Angle) : ℝ → ℝ := Cp o.z.im (eps o) o.pivot (wp W)
def Uo (o : Opening) (W : Angle) : ℝ → ℝ := up o.z.im (eps o) o.pivot (wp W)

section Canon

variable {o : Opening} (hz : 8 * o.R < o.z.im) (hR : 0 < o.R) {W : Angle} (hW : Continuous W)
  (hW0 : W 0 = o.a.w)
include hz hR hW hW0

theorem window_of_inside {T : ℝ} (hT : 0 ≤ T) (hin : Inside (eps o) o.pivot (wp W) T) :
    IsWindow W T (Θo o W) (Ao o W) (Co o W) (Uo o W) :=
  isWindow_of_inside (k := 0) hW (continuous_wp hW) (fun _ _ => rfl)
    (by rw [wp_zero, hW0, th0]; simp) (eps_pos o) (eps_lt_pi hR) (by linarith) hT hin

theorem Θo_zero : Θo o W 0 = th0 o := θp_zero (continuous_wp hW) (eps_pos o) (eps_lt_pi hR)

theorem Θo_sub (r : ℝ) : Θo o W r - W r.toNNReal = Yp (eps o) o.pivot (wp W) r := by
  have := θp_sub (w := wp W) (ε := eps o) (y0 := o.pivot) (th0 o) r
  have e : wp W r = W r.toNNReal := rfl
  have e2 : th0 o = o.a.w + o.pivot := rfl
  rw [wp_zero, hW0, e] at this
  unfold Θo
  linarith

theorem Zp_zero : Zp (eps o) o.pivot (wp W) 0 = Real.cot (o.pivot / 2) := by
  have h := pivot_mem hz hR
  have he := eps_pos o
  rw [Zp, Yp_zero (continuous_wp hW) he (eps_lt_pi hR),
    gDrift_of_mem ⟨by linarith [h.1], by linarith [h.2]⟩]
  ring

theorem Ao_zero : Ao o W 0 = o.z.im := Ap_zero

theorem Co_zero : Co o W 0 = o.z.re := by
  rw [Co, Cp_zero, Zp_zero hz hR hW hW0, re_eq o (by linarith)]

theorem cis_Θo_zero : cis (Θo o W 0) = o.poleImage := by
  rw [Θo_zero hz hR hW hW0]; exact (pivot_spec o (by linarith)).2

theorem driver_zero {T : ℝ} (hT : 0 ≤ T) (hin : Inside (eps o) o.pivot (wp W) T) :
    chordDriver (Ao o W) (Co o W) (Θo o W) W (Uo o W) T 0 = 0 := by
  rw [(window_of_inside hz hR hW hW0 hT hin).chordDriver_zero, wch, Ao_zero hz hR hW hW0,
    Co_zero hz hR hW hW0, zc, Θo_sub hz hR hW hW0, Yp_zero (continuous_wp hW) (eps_pos o)
    (eps_lt_pi hR), re_eq o (by linarith)]
  ring

/-- One window: at its end the pole has twice the clearance. -/
theorem clear_at {T : ℝ≥0} (hgen : diskGenerated W T)
    (htip : ∀ s ≤ T, radialTip W s ≠ o.poleImage ∧ ‖o.inv (radialTip W s)‖ ≤ o.R)
    (hin : Inside (eps o) o.pivot (wp W) T) :
    Yp (eps o) o.pivot (wp W) T ∈ Icc (2 * eps o) (2 * Real.pi - 2 * eps o) ∧
      (T : ℝ) ≤ exitBd o ∧ 7 * o.R ≤ Ao o W T ∧
      fwdHull (chordDriver (Ao o W) (Co o W) (Θo o W) W (Uo o W) T) (Uo o W T) ⊆
        closedBall 0 o.R := by
  have hw := window_of_inside hz hR hW hW0 T.coe_nonneg hin
  have hK := hull_sub hz hR hw (Ao_zero hz hR hW hW0) (Co_zero hz hR hW hW0)
    (cis_Θo_zero hz hR hW hW0) hgen htip
  obtain ⟨h1, h2⟩ := pole_bound hz hR hw (Ao_zero hz hR hW hW0) (Co_zero hz hR hW hW0)
    (cis_Θo_zero hz hR hW hW0) (driver_zero hz hR hW hW0 T.coe_nonneg hin) hK
  refine ⟨?_, time_bound hR hw (Ao_zero hz hR hW hW0) (by linarith) h2, h2, hK⟩
  rw [zc, Θo_sub hz hR hW hW0] at h1
  have hT := hin T ⟨T.coe_nonneg, le_rfl⟩
  have he := eps_pos o
  exact mem_of_cot ⟨by linarith [hT.1], by linarith [hT.2]⟩ h1

/-- **The clearance of the pole up to the exit of the half disk.** -/
theorem inside_of_tips {T : ℝ≥0} (hgen : ∀ s ≤ T, diskGenerated W s)
    (htip : ∀ s ≤ T, radialTip W s ≠ o.poleImage ∧ ‖o.inv (radialTip W s)‖ ≤ o.R) :
    Inside (eps o) o.pivot (wp W) T := by
  have he := eps_pos o
  set Y := Yp (eps o) o.pivot (wp W) with hY
  have hYc : ContinuousOn Y (Icc 0 (T : ℝ)) :=
    continuousOn_Yp (continuous_wp hW) he (eps_lt_pi hR) T.coe_nonneg
  set h : ℝ → ℝ := fun t => min (Y t) (2 * Real.pi - Y t) with hh
  have hhc : ContinuousOn h (Icc 0 (T : ℝ)) := hYc.inf (continuousOn_const.sub hYc)
  have key : ∀ t ∈ Icc 0 (T : ℝ), eps o < h t := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨r, hr, hr2⟩ := hcon
    set B := {t ∈ Icc 0 (T : ℝ) | h t ≤ eps o} with hB
    have hBc : IsClosed B := by
      have := hhc.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a := eps o))
      exact this
    have hBn : B.Nonempty := ⟨r, hr, hr2⟩
    have hBb : BddBelow B := ⟨0, fun t ht => ht.1.1⟩
    have ht := hBc.csInf_mem hBn hBb
    set t₁ := sInf B with ht₁
    have hin : Inside (eps o) o.pivot (wp W) t₁ := by
      have hlt : ∀ s ∈ Ico 0 t₁, Y s ∈ Icc (eps o) (2 * Real.pi - eps o) := fun s hs => by
        have hsB : s ∉ B := notMem_of_lt_csInf hs.2 hBb
        have : ¬ h s ≤ eps o := fun hc => hsB ⟨⟨hs.1, hs.2.le.trans ht.1.2⟩, hc⟩
        have := (lt_min_iff.1 (not_le.1 this))
        exact ⟨this.1.le, by linarith [this.2]⟩
      intro s hs
      rcases lt_or_eq_of_le hs.2 with hlt' | heq
      · exact hlt s ⟨hs.1, hlt'⟩
      · have hs1 := hs.1
        rw [heq] at hs1 ⊢
        rcases eq_or_lt_of_le hs1 with h0 | h0
        · rw [← h0, Yp_zero (continuous_wp hW) he (eps_lt_pi hR)]
          have := pivot_mem hz hR
          exact ⟨by linarith [this.1], by linarith [this.2]⟩
        · have hcl : t₁ ∈ closure (Ico 0 t₁) := by
            rw [closure_Ico h0.ne]; exact ⟨hs1, le_rfl⟩
          exact isClosed_Icc.closure_subset
            (((hYc.mono (Icc_subset_Icc_right ht.1.2)) t₁ ⟨hs1, le_rfl⟩ |>.mono
              Ico_subset_Icc_self).mem_closure hcl hlt)
    have hc : ((t₁.toNNReal : ℝ≥0) : ℝ) = t₁ := Real.coe_toNNReal _ ht.1.1
    have hle : t₁.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.2 ht.1.2
    have h2 := (clear_at hz hR hW hW0 (hgen _ hle) (fun s hs => htip s (hs.trans hle))
      (by rw [hc]; exact hin)).1
    rw [hc] at h2
    have h3 : 2 * eps o ≤ h t₁ := le_min h2.1 (by linarith [h2.2])
    linarith [ht.2]
  intro t ht
  have := lt_min_iff.1 (key t ht)
  exact ⟨this.1.le, by linarith [this.2]⟩

end Canon

end IGBlueprint.Lib.N24_1Fin
