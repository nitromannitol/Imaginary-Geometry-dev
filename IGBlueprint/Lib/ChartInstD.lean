import IGBlueprint.Lib.ChartInstC

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal Real ENNReal

/-! # The chart state of the window, path by path

On the time-0 event the path satisfies the driver equation (`GoodPath`), the Girsanov identity
`β̃ = β + ∫ thG(Y)` up to the cap, `y0 ∈ [2ε, 2π - 2ε]` and `a0 ∈ [1/m, m]` (`WinGood`).
Then the chart state solves its integral equation up to the exit stop, its generator vanishes,
the pole keeps clearance `2ε`, and the clock has linear bounds. -/

namespace IGBlueprint.Lib.ChartInst

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.GapPath IGBlueprint.Lib.WinDet
  IGBlueprint.Lib.ChartPath IGBlueprint.Lib.ChartProc IGBlueprint.Lib.ChartIto
  IGBlueprint.Lib.ChartGen

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The pathwise hypotheses on the time-0 event. -/
structure WinGood (q μ ρ : ℝ) (p : Prm) (cap : ℝ≥0) (a0 : Ω → ℝ) (w g β βt : ℝ≥0 → Ω → ℝ)
    (m : ℝ) (ω : Ω) : Prop where
  path : GoodPath q μ ρ (rp w ω) (rp g ω) (rp β ω)
  gir : ∀ t : ℝ≥0, t ≤ cap →
    βt t ω = β t ω + ∫ s in (0 : ℝ)..(t : ℝ), thG q μ ρ p.ε (Yt p w s.toNNReal ω)
  y0mem : y0 p w ω ∈ Icc (2 * p.ε) (2 * π - 2 * p.ε)
  a0mem : a0 ω ∈ Icc (1 / m) m

variable {q μ ρ : ℝ} {p : Prm} {cap : ℝ≥0} {a0 : Ω → ℝ} {w g β βt : ℝ≥0 → Ω → ℝ} {m : ℝ}
  {ω : Ω}

theorem Yt_eq_Yp (t : ℝ≥0) : Yt p w t ω = Yp p.ε (y0 p w ω) (rp w ω) t := rfl

theorem Yt_zero (hwc : ∀ ω, Continuous (w · ω)) (hε : 0 < p.ε) (hεπ : p.ε < π) :
    Yt p w 0 ω = y0 p w ω := by
  rw [Yt_eq_Yp, NNReal.coe_zero, Yp_eq (continuous_rp hwc ω) hε hεπ le_rfl]
  simp

/-- The Girsanov path in real time. -/
theorem βt_eq (h : WinGood q μ ρ p cap a0 w g β βt m ω) {t : ℝ≥0} (ht : t ≤ cap) :
    βt t ω = ChartPath.βt q μ ρ p.ε (y0 p w ω) (rp w ω) (rp β ω) t := by
  rw [h.gir t ht, ChartPath.βt, rp_coe']
  congr 1
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le t.coe_nonneg] at hs
  simp only [Yt, Real.coe_toNNReal s hs.1]

/-- The state of the chart at a time `t ≤ cap`. -/
theorem state_eq_win (hq : 0 < q) (hwc : ∀ ω, Continuous (w · ω)) (hε : 0 < p.ε)
    (hεπ : p.ε < π) (h : WinGood q μ ρ p cap a0 w g β βt m ω) {t : ℝ≥0} (ht : t ≤ cap) :
    ((Θi q p w βt t ω, At p a0 w t ω, Ki ρ p a0 w g t ω, ut p a0 w t ω) : St) =
      (Θi q p w βt 0 ω, At p a0 w 0 ω, Ki ρ p a0 w g 0 ω, ut p a0 w 0 ω) +
        ∫ s in (0 : ℝ)..t, lam q ρ p a0 w g s ω := by
  have hw := continuous_rp hwc ω
  have h1 := state_eq (A0 := a0 ω) (y0 := y0 p w ω) hq hw hε hεπ t.coe_nonneg h.path
  have h0 := state_eq (A0 := a0 ω) (y0 := y0 p w ω) hq hw hε hεπ le_rfl h.path
  have hst : ∀ r : ℝ≥0, r ≤ cap →
      ((Θi q p w βt r ω, At p a0 w r ω, Ki ρ p a0 w g r ω, ut p a0 w r ω) : St) =
      ((Yp p.ε (y0 p w ω) (rp w ω) r + Real.sqrt q *
          ChartPath.βt q μ ρ p.ε (y0 p w ω) (rp w ω) (rp β ω) r,
        Ap (a0 ω) p.ε (y0 p w ω) (rp w ω) r, Kp ρ p.ε (y0 p w ω) (a0 ω) (rp w ω) (rp g ω) r,
        up (a0 ω) p.ε (y0 p w ω) (rp w ω) r) : St) := fun r hr => by
    simp only [Θi, Ki, Kp, Yt_eq_Yp, βt_eq h hr, At, Ct, Rt, ut]
  rw [hst t ht, hst 0 bot_le, h1, NNReal.coe_zero, h0]
  simp only [intervalIntegral.integral_same, add_zero]
  congr 1
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le t.coe_nonneg] at hs
  exact (lam_eq hs.1 ω).symm

/-- **The generator vanishes before the exit stop.** -/
theorem itoGen_win (hq : 0 < q) (hε : 0 < p.ε) (ν : ℝ) {s : ℝ} (hs : 0 ≤ s)
    (hin : Yt p w s.toNNReal ω ∈ Icc p.ε (2 * π - p.ε)) :
    Ito.itoGen (chartΦ q ν)
      ((Θi q p w βt s.toNNReal ω, At p a0 w s.toNNReal ω, Ki ρ p a0 w g s.toNNReal ω,
        ut p a0 w s.toNNReal ω), βt s.toNNReal ω) (lam q ρ p a0 w g s ω) = 0 := by
  rw [lam_eq hs ω]
  have hin' : Yp p.ε (y0 p w ω) (rp w ω) s ∈ Icc p.ε (2 * π - p.ε) := by
    rwa [Yt_eq_Yp, Real.coe_toNNReal s hs] at hin
  have := itoGen_chart_eq_zero (q := q) (ρ := ρ) (A0 := a0 ω) (g := rp g ω) hq hε ν
    (b := βt s.toNNReal ω) hin'
  simpa only [Θi, Ki, Kp, Yt_eq_Yp, At, Ct, Rt, ut, Real.coe_toNNReal s hs] using this

theorem mOf_zero_win (hwc : ∀ ω, Continuous (w · ω)) (hε : 0 < p.ε) (hεπ : p.ε < π)
    (h : WinGood q μ ρ p cap a0 w g β βt m ω) (hb0 : βt 0 ω = 0) :
    mOf q ((Θi q p w βt 0 ω, At p a0 w 0 ω, Ki ρ p a0 w g 0 ω, ut p a0 w 0 ω), βt 0 ω) = 0 := by
  have hY0 := Yt_zero (ω := ω) hwc hε hεπ (p := p)
  have hin : Yp p.ε (y0 p w ω) (rp w ω) 0 ∈ Icc p.ε (2 * π - p.ε) := by
    rw [← NNReal.coe_zero, ← Yt_eq_Yp, hY0]
    exact ⟨by linarith [h.y0mem.1], by linarith [h.y0mem.2]⟩
  have hZ := Zp_of_mem hin
  have hY0' : Yp p.ε (y0 p w ω) (rp w ω) 0 = y0 p w ω := by
    rw [← NNReal.coe_zero, ← Yt_eq_Yp, hY0]
  simp only [mOf, Θi, Ki, Yt_eq_Yp, hb0, mul_zero, sub_zero, add_zero, At, Ct, Rt, NNReal.coe_zero,
    Ap_zero, Cp_zero, Rp, intervalIntegral.integral_same]
  rw [hZ, hY0']
  ring

/-- The constant of the clock increments. -/
def cL (ε cap m : ℝ) : ℝ := min 1 ((1 / m * Real.exp (-(1 / 2) * ((Zb ε ^ 2 + 1) * cap))) ^ 2 / 4)

theorem cL_pos {ε cap m : ℝ} (hm : 0 < m) : 0 < cL ε cap m := by
  unfold cL; positivity

theorem cL_le_one {ε cap m : ℝ} : cL ε cap m ≤ 1 := min_le_left _ _

/-- **The clock increments are at least linear before the cap.** -/
theorem ut_sub_ge (hwc : ∀ ω, Continuous (w · ω)) (hε : 0 < p.ε) (hεπ : p.ε < π)
    (hm : 0 < m) (ha : a0 ω ∈ Icc (1 / m) m) {s t : ℝ≥0} (hst : s ≤ t) (htc : t ≤ cap) :
    cL p.ε cap m * ((t : ℝ) - s) ≤ ut p a0 w t ω - ut p a0 w s ω := by
  have hst' : (s : ℝ) ≤ t := hst
  have ha0 : 0 ≤ a0 ω := le_trans (by positivity) ha.1
  have h := up_sub_ge (y0 := y0 p w ω) (continuous_rp hwc ω) hε hεπ ha0 s.coe_nonneg hst'
  simp only [ut]
  refine le_trans ?_ h
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  refine (min_le_right _ _).trans ?_
  have hz : 0 ≤ Zb p.ε ^ 2 + 1 := by positivity
  have htc' : (t : ℝ) ≤ cap := htc
  have he : Real.exp (-(1 / 2) * ((Zb p.ε ^ 2 + 1) * cap)) ≤
      Real.exp (-(1 / 2) * ((Zb p.ε ^ 2 + 1) * t)) := Real.exp_le_exp.2 (by nlinarith)
  have h1 : 1 / m * Real.exp (-(1 / 2) * ((Zb p.ε ^ 2 + 1) * cap)) ≤
      a0 ω * Real.exp (-(1 / 2) * ((Zb p.ε ^ 2 + 1) * t)) :=
    mul_le_mul ha.1 he (by positivity) ha0
  have h2 := pow_le_pow_left₀ (by positivity) h1 2
  linarith

/-- The bound of the clock before the cap. -/
def Ub (ε cap m : ℝ) : ℝ := cap * (m ^ 2 * (Zb ε ^ 2 + 1) ^ 2 / 4)

theorem abs_ut_le (hwc : ∀ ω, Continuous (w · ω)) (hε : 0 < p.ε) (hεπ : p.ε < π)
    (hm : 0 < m) (ha : a0 ω ∈ Icc (1 / m) m) {t : ℝ≥0} (htc : t ≤ cap) :
    |ut p a0 w t ω| ≤ Ub p.ε cap m := by
  have ha0 : 0 ≤ a0 ω := le_trans (by positivity) ha.1
  have h1 := up_le (y0 := y0 p w ω) (continuous_rp hwc ω) hε hεπ ha0 t.coe_nonneg
  have h0 := up_nonneg' (y0 := y0 p w ω) (continuous_rp hwc ω) hε hεπ ha0 t.coe_nonneg
  simp only [ut]
  rw [abs_of_nonneg h0]
  refine h1.trans ?_
  have htc' : (t : ℝ) ≤ cap := htc
  have hA : a0 ω ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ ha0 ha.2 2
  unfold Ub
  have hz : 0 ≤ (Zb p.ε ^ 2 + 1) ^ 2 := by positivity
  have : a0 ω ^ 2 * (Zb p.ε ^ 2 + 1) ^ 2 / 4 ≤ m ^ 2 * (Zb p.ε ^ 2 + 1) ^ 2 / 4 := by
    have := mul_le_mul_of_nonneg_right hA hz
    linarith
  exact mul_le_mul htc' this (by positivity) (by positivity)

end IGBlueprint.Lib.ChartInst
