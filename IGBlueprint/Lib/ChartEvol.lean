import IGBlueprint.Lib.ChartInstE
import IGBlueprint.Lib.ChartPathSLEB
import InteractingSLE.Spec.Sec6.Prop65Time
import InteractingSLE.Spec.Sec2.AddMarksGirsanov

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal Real ENNReal

/-! # The window as an `SLE_q(ρ)` evolution in its clock

Under `WinHyp`, read in the window clock (the inverse `tauW` of `clkW`), the chart driver
`Wh` and force point `Vh` form Leo's `IsSLEEvolutionUpTo` for the one-point word
(right if `sin b₀ > 0`, left if `sin b₀ < 0`), up to `u(S)`, with the chart Brownian motion. -/

namespace IGBlueprint.Lib.ChartInst

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.GapPath IGBlueprint.Lib.WinDet
  IGBlueprint.Lib.ChartPath IGBlueprint.Lib.ChartProc IGBlueprint.Lib.ChartIto
  IGBlueprint.Lib.ChartGen

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The inverse window clock. -/
def tauW (q ρ : ℝ) (p : Prm) (cap : ℝ≥0) (a0 : Ω → ℝ) (w g βt : ℝ≥0 → Ω → ℝ) (G : Set Ω)
    (v : ℝ≥0) (ω : Ω) : ℝ≥0 :=
  ZhanGT4.invClockT (clkW q ρ p cap a0 w g βt G) v ω

/-- The chart driver in clock time. -/
def WE (q ρ : ℝ) (p : Prm) (cap : ℝ≥0) (a0 : Ω → ℝ) (w g βt : ℝ≥0 → Ω → ℝ) (G : Set Ω)
    (v : ℝ≥0) (ω : Ω) : ℝ :=
  Wh (a0 ω) p.ε (y0 p w ω) (rp w ω) (tauW q ρ p cap a0 w g βt G v ω)

/-- The chart force point in clock time. -/
def VE (q ρ : ℝ) (p : Prm) (cap : ℝ≥0) (a0 : Ω → ℝ) (w g βt : ℝ≥0 → Ω → ℝ) (G : Set Ω)
    (v : ℝ≥0) (ω : Ω) : ℝ :=
  Vh (a0 ω) p.ε (y0 p w ω) (rp w ω) (rp g ω) (tauW q ρ p cap a0 w g βt G v ω)

/-- The chart Brownian motion in clock time. -/
def BE (q ρ : ℝ) (p : Prm) (cap : ℝ≥0) (a0 : Ω → ℝ) (w g βt : ℝ≥0 → Ω → ℝ) (G : Set Ω)
    (v : ℝ≥0) (ω : Ω) : ℝ :=
  XW q ρ p cap a0 w g βt G (tauW q ρ p cap a0 w g βt G v ω) ω

open Classical in
/-- The lifetime of the evolution: the clock at the exit stop. -/
def τE (p : Prm) (cap : ℝ≥0) (a0 : Ω → ℝ) (w : ℝ≥0 → Ω → ℝ) (G : Set Ω) (ω : Ω) : ℝ≥0∞ :=
  if ω ∈ G then ENNReal.ofReal (ut p a0 w (S2 p w G cap ω) ω) else 0

namespace WinHyp

variable {𝓗 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {q μ ρ : ℝ} {p : Prm} {cap : ℝ≥0}
  {a0 : Ω → ℝ} {w g β βt : ℝ≥0 → Ω → ℝ} {m : ℝ} {G : Set Ω}

variable (h : WinHyp 𝓗 P q μ ρ p cap a0 w g β βt m G)
include h

theorem clkW_of_mem {ω : Ω} (hω : ω ∈ G) (r : ℝ≥0) :
    clkW q ρ p cap a0 w g βt G ω r =
      ut p a0 w (min r (S2 p w G cap ω)) ω + ((r : ℝ) - (min r (S2 p w G cap ω) : ℝ≥0)) := by
  simp [clkW, clk, Clim, stateG, hω]

theorem clkW_zero (ω : Ω) : clkW q ρ p cap a0 w g βt G ω 0 = 0 := by
  by_cases hω : ω ∈ G
  · rw [h.clkW_of_mem hω]; simp [ut, up]
  · simp [clkW, clk, Clim, hω]

theorem clkW_sub_ge (ω : Ω) {s t : ℝ≥0} (hst : s ≤ t) :
    cL p.ε cap m * ((t : ℝ) - s) ≤
      clkW q ρ p cap a0 w g βt G ω t - clkW q ρ p cap a0 w g βt G ω s :=
  clk_sub_ge (Θ := Θi q p w βt) (A := At p a0 w) (K := Ki ρ p a0 w g)
    (cL_pos (ε := p.ε) (cap := cap) h.hm).le cL_le_one h.hUlb ω hst

theorem clkW_lb (ω : Ω) (r : ℝ≥0) : cL p.ε cap m * r ≤ clkW q ρ p cap a0 w g βt G ω r := by
  have := h.clkW_sub_ge ω (s := 0) (t := r) (zero_le)
  rw [h.clkW_zero, NNReal.coe_zero, sub_zero, sub_zero] at this
  exact this

theorem clkW_strictMono (ω : Ω) : StrictMono (clkW q ρ p cap a0 w g βt G ω) := fun s t hst => by
  have := h.clkW_sub_ge ω hst.le
  have hc := cL_pos (ε := p.ε) (cap := (cap : ℝ)) h.hm
  have hst' : (s : ℝ) < t := hst
  nlinarith

theorem invClock_eq (v : ℝ≥0) (ω : Ω) :
    ZhanGT4.invClock (clkW q ρ p cap a0 w g βt G) v ω = tauW q ρ p cap a0 w g βt G v ω :=
  (ZhanGT4.invClock_eq_coe h.continuous_clkW h.clkW_zero (cL_pos h.hm) h.clkW_lb v ω).1

theorem clkW_tauW (v : ℝ≥0) (ω : Ω) :
    clkW q ρ p cap a0 w g βt G ω (tauW q ρ p cap a0 w g βt G v ω) = v :=
  (ZhanGT4.invClock_eq_coe h.continuous_clkW h.clkW_zero (cL_pos h.hm) h.clkW_lb v ω).2.1

theorem continuous_tauW (ω : Ω) : Continuous fun v => tauW q ρ p cap a0 w g βt G v ω :=
  ZhanGT4.continuous_invClockT h.continuous_clkW h.clkW_strictMono h.clkW_zero (cL_pos h.hm)
    h.clkW_lb ω

theorem clkW_S2 {ω : Ω} (hω : ω ∈ G) :
    clkW q ρ p cap a0 w g βt G ω (S2 p w G cap ω) = ut p a0 w (S2 p w G cap ω) ω := by
  rw [h.clkW_of_mem hω, min_self, sub_self, add_zero]

theorem tauW_lt_iff {ω : Ω} (hω : ω ∈ G) (v : ℝ≥0) :
    tauW q ρ p cap a0 w g βt G v ω < S2 p w G cap ω ↔ (v : ℝ) < ut p a0 w (S2 p w G cap ω) ω := by
  rw [← h.clkW_S2 hω, ← (h.clkW_strictMono ω).lt_iff_lt, h.clkW_tauW]

theorem tauW_le_S2 {ω : Ω} (hω : ω ∈ G) {v : ℝ≥0}
    (hv : (v : ℝ) ≤ ut p a0 w (S2 p w G cap ω) ω) :
    tauW q ρ p cap a0 w g βt G v ω ≤ S2 p w G cap ω := by
  rw [← (h.clkW_strictMono ω).le_iff_le, h.clkW_tauW, h.clkW_S2 hω]
  exact hv

theorem ut_tauW {ω : Ω} (hω : ω ∈ G) {v : ℝ≥0}
    (hv : (v : ℝ) ≤ ut p a0 w (S2 p w G cap ω) ω) :
    ut p a0 w (tauW q ρ p cap a0 w g βt G v ω) ω = v := by
  have hle := h.tauW_le_S2 hω hv
  have := h.clkW_tauW v ω
  rw [h.clkW_of_mem hω, min_eq_left hle, sub_self, add_zero] at this
  exact this

theorem a0_pos {ω : Ω} (hω : ω ∈ G) : 0 < a0 ω :=
  lt_of_lt_of_le (one_div_pos.2 h.hm) (h.good ω hω).a0mem.1

/-- **The window path in its clock.** -/
theorem clockPath {ω : Ω} (hω : ω ∈ G)
    (hgap : GapOn (rp w ω) (rp g ω) (S2 p w G cap ω))
    (hsin : Real.sin (bb p.ε (y0 p w ω) (rp w ω) (rp g ω) 0) ≠ 0) :
    ClockPath q ρ p.ε (y0 p w ω) (a0 ω) (rp w ω) (rp g ω) (S2 p w G cap ω)
      (fun v => (tauW q ρ p cap a0 w g βt G v.toNNReal ω : ℝ))
      (fun s => BE q ρ p cap a0 w g βt G s ω) where
  hw := continuous_rp h.hwc ω
  hε := h.hε
  hεπ := h.hεπ
  hT := (S2 p w G cap ω).coe_nonneg
  hA0 := h.a0_pos hω
  gap := hgap
  inside := fun r hr => by
    have := h.Y_mem' hω (t := r.toNNReal) (Real.toNNReal_le_iff_le_coe.2 hr.2)
    rwa [Yt_eq_Yp, Real.coe_toNNReal _ hr.1] at this
  sin0 := hsin
  inv := fun v hv => by
    have hv' : ((v.toNNReal : ℝ≥0) : ℝ) ≤ ut p a0 w (S2 p w G cap ω) ω := by
      rw [Real.coe_toNNReal _ hv.1]; exact hv.2
    refine ⟨⟨NNReal.coe_nonneg _, h.tauW_le_S2 hω hv'⟩, ?_⟩
    have := h.ut_tauW hω hv'
    rw [Real.coe_toNNReal _ hv.1] at this
    exact this
  cont := (NNReal.continuous_coe.comp
    ((h.continuous_tauW ω).comp continuous_real_toNNReal)).continuousOn
  drive := fun s hs => by
    have hle : tauW q ρ p cap a0 w g βt G s ω ≤ S2 p w G cap ω := h.tauW_le_S2 hω hs
    have hin := h.Y_mem' hω hle
    rw [Yt_eq_Yp] at hin
    have hsq : Real.sqrt q ≠ 0 := (Real.sqrt_pos.2 h.hq).ne'
    simp only [BE, XW, Xlim, stateG, hω, if_true, min_eq_left hle, sub_self, add_zero,
      Real.toNNReal_coe]
    have hY : Θi q p w βt (tauW q ρ p cap a0 w g βt G s ω) ω -
        Real.sqrt q * βt (tauW q ρ p cap a0 w g βt G s ω) ω =
        Yp p.ε (y0 p w ω) (rp w ω) (tauW q ρ p cap a0 w g βt G s ω) := by
      simp only [Θi, Yt_eq_Yp]; ring
    simp only [mOf, hY, Wh, Ki, At, Ct, Rt]
    rw [Zp_of_mem hin]
    field_simp
    ring

/-- Values of continuous adapted processes at the inverse clock are measurable in the
time-changed filtration. -/
theorem measurable_at_tau {Y : ℝ≥0 → Ω → ℝ} (hYc : ∀ ω, Continuous (Y · ω))
    (hYm : ∀ t, Measurable[𝓗 t] (Y t)) (v : ℝ≥0) :
    Measurable[Zhan.Retarget.timeChangeFilt 𝓗 h.isStoppingTime_invClk h.invClk_mono v]
      fun ω => Y (tauW q ρ p cap a0 w g βt G v ω) ω := by
  have e : ZhanGT4.invClock (clkW q ρ p cap a0 w g βt G) v =
      fun ω => ((tauW q ρ p cap a0 w g βt G v ω : ℝ≥0) : WithTop ℝ≥0) :=
    funext fun ω => h.invClock_eq v ω
  have hT : IsStoppingTime 𝓗 fun ω => ((tauW q ρ p cap a0 w g βt G v ω : ℝ≥0) : WithTop ℝ≥0) :=
    e ▸ h.isStoppingTime_invClk v
  have hm := (Sec6.Prop65.stronglyMeasurable_comp_stoppingTime hYc hYm hT).measurable
  refine hm.mono ?_ le_rfl
  intro s hs
  rw [Zhan.Retarget.timeChangeFilt_apply, IsStoppingTime.measurableSet]
  rw [IsStoppingTime.measurableSet] at hs
  simp only [e]
  exact hs

theorem measurableSet_G_tc (v : ℝ≥0) :
    MeasurableSet[Zhan.Retarget.timeChangeFilt 𝓗 h.isStoppingTime_invClk h.invClk_mono v] G := by
  rw [Zhan.Retarget.timeChangeFilt_apply, IsStoppingTime.measurableSet]
  refine ⟨(le_iSup (fun t => (𝓗 t : MeasurableSpace Ω)) 0) G h.hG, fun i => ?_⟩
  exact (𝓗.mono (bot_le : (0 : ℝ≥0) ≤ i) _ h.hG).inter (h.isStoppingTime_invClk v i)

theorem measurableSet_lt_τE (v : ℝ≥0) :
    MeasurableSet[Zhan.Retarget.timeChangeFilt 𝓗 h.isStoppingTime_invClk h.invClk_mono v]
      {ω | (v : ℝ≥0∞) < τE p cap a0 w G ω} := by
  have hS := IsStoppingTime.measurableSet_stopping_time_le h.isStoppingTime_S2
    (h.isStoppingTime_invClk v)
  have e : {ω | (v : ℝ≥0∞) < τE p cap a0 w G ω} =
      G ∩ {ω | ((S2 p w G cap ω : ℝ≥0) : WithTop ℝ≥0) ≤
        ZhanGT4.invClock (clkW q ρ p cap a0 w g βt G) v ω}ᶜ := by
    ext ω
    simp only [mem_setOf_eq, mem_inter_iff, mem_compl_iff, h.invClock_eq, WithTop.coe_le_coe,
      not_le]
    by_cases hω : ω ∈ G
    · simp only [τE, hω, if_true, true_and]
      rw [h.tauW_lt_iff hω, ENNReal.lt_ofReal_iff_toReal_lt ENNReal.coe_ne_top]
      simp
    · simp [τE, hω]
  rw [e]
  exact (h.measurableSet_G_tc v).inter hS.compl

theorem adaptedBefore_of {X : ℝ≥0 → Ω → ℝ}
    (hX : ∀ v, Measurable[Zhan.Retarget.timeChangeFilt 𝓗 h.isStoppingTime_invClk h.invClk_mono v]
      (X v)) :
    AdaptedBefore (Zhan.Retarget.timeChangeFilt 𝓗 h.isStoppingTime_invClk h.invClk_mono)
      (τE p cap a0 w G) X := fun v A hA =>
  (h.measurableSet_lt_τE v).inter (hX v hA)

theorem measurable_WE (v : ℝ≥0) :
    Measurable[Zhan.Retarget.timeChangeFilt 𝓗 h.isStoppingTime_invClk h.invClk_mono v]
      (WE q ρ p cap a0 w g βt G v) := by
  have hA := h.measurable_at_tau (continuous_At h.hwc h.hε h.hεπ) h.measurable_A v
  have hZ := h.measurable_at_tau (continuous_Zt h.hwc h.hε h.hεπ)
    (measurable_Zt h.hwm h.hwc h.hε h.hεπ) v
  have hC := h.measurable_at_tau (continuous_Ct h.hwc h.hε h.hεπ)
    (measurable_Ct h.hwm h.hwc h.ha h.hε h.hεπ) v
  exact (hA.mul hZ).add hC

theorem measurable_VE (v : ℝ≥0) :
    Measurable[Zhan.Retarget.timeChangeFilt 𝓗 h.isStoppingTime_invClk h.invClk_mono v]
      (VE q ρ p cap a0 w g βt G v) := by
  have hA := h.measurable_at_tau (continuous_At h.hwc h.hε h.hεπ) h.measurable_A v
  have hY := h.measurable_at_tau (continuous_Yt h.hwc h.hε h.hεπ)
    (measurable_Yt h.hwm h.hwc h.hε h.hεπ) v
  have hg := h.measurable_at_tau h.hgc (fun t => (h.hgm t).measurable) v
  have hC := h.measurable_at_tau (continuous_Ct h.hwc h.hε h.hεπ)
    (measurable_Ct h.hwm h.hwc h.ha h.hε h.hεπ) v
  have e : VE q ρ p cap a0 w g βt G v = fun ω =>
      At p a0 w (tauW q ρ p cap a0 w g βt G v ω) ω *
        Real.cot ((Yt p w (tauW q ρ p cap a0 w g βt G v ω) ω -
          g (tauW q ρ p cap a0 w g βt G v ω) ω) / 2) +
      Ct p a0 w (tauW q ρ p cap a0 w g βt G v ω) ω := by
    funext ω
    simp only [VE, Vh, bb, At, Ct, Yt, rp, Real.toNNReal_coe]
  rw [e]
  exact (hA.mul (measurable_cot.comp ((hY.sub hg).div_const 2))).add hC

theorem ae_mem_lt {ω : Ω} (hω : ω ∈ G) :
    τE p cap a0 w G ω = ENNReal.ofReal (up (a0 ω) p.ε (y0 p w ω) (rp w ω) (S2 p w G cap ω)) := by
  simp only [τE, hω, if_true]; rfl

/-- **The window evolution, right word.** -/
theorem isSLEEvolutionUpTo_right (hρ : -2 < ρ) (hPG : ∀ᵐ ω ∂P, ω ∈ G)
    (hgap : ∀ ω ∈ G, GapOn (rp w ω) (rp g ω) (S2 p w G cap ω))
    (hpos : ∀ ω ∈ G, 0 < Real.sin (bb p.ε (y0 p w ω) (rp w ω) (rp g ω) 0)) {xr : ℝ}
    (hx : ∀ ω ∈ G, Vh (a0 ω) p.ε (y0 p w ω) (rp w ω) (rp g ω) 0 = xr) :
    Sec2.IsSLEEvolutionUpTo q (![] : Fin 0 → ℝ) ![xr] ![] ![ρ] P
      (Zhan.Retarget.timeChangeFilt 𝓗 h.isStoppingTime_invClk h.invClk_mono)
      (WE q ρ p cap a0 w g βt G) ![] (fun _ => VE q ρ p cap a0 w g βt G)
      (BE q ρ p cap a0 w g βt G) (τE p cap a0 w G) where
  brownian := h.isFilteredBrownianReal_XW
  adapted_W := h.adaptedBefore_of h.measurable_WE
  adapted_VL := fun i => i.elim0
  adapted_VR := fun _ => h.adaptedBefore_of h.measurable_VE
  ae_path := by
    filter_upwards [hPG] with ω hω
    have hcp := h.clockPath hω (hgap ω hω) (hpos ω hω).ne'
    have hpath := hcp.isSLEPathUpTo_right hρ (hpos ω hω)
    rw [hx ω hω, ← h.ae_mem_lt hω] at hpath
    simp only [Real.toNNReal_coe] at hpath
    have e1 : (fun i t => (![] : Fin 0 → ℝ≥0 → Ω → ℝ) i t ω) = ![] := funext fun i => i.elim0
    rw [e1]
    exact hpath

/-- **The window evolution, left word.** -/
theorem isSLEEvolutionUpTo_left (hρ : -2 < ρ) (hPG : ∀ᵐ ω ∂P, ω ∈ G)
    (hgap : ∀ ω ∈ G, GapOn (rp w ω) (rp g ω) (S2 p w G cap ω))
    (hneg : ∀ ω ∈ G, Real.sin (bb p.ε (y0 p w ω) (rp w ω) (rp g ω) 0) < 0) {xl : ℝ}
    (hx : ∀ ω ∈ G, Vh (a0 ω) p.ε (y0 p w ω) (rp w ω) (rp g ω) 0 = xl) :
    Sec2.IsSLEEvolutionUpTo q ![xl] (![] : Fin 0 → ℝ) ![ρ] ![] P
      (Zhan.Retarget.timeChangeFilt 𝓗 h.isStoppingTime_invClk h.invClk_mono)
      (WE q ρ p cap a0 w g βt G) (fun _ => VE q ρ p cap a0 w g βt G) ![]
      (BE q ρ p cap a0 w g βt G) (τE p cap a0 w G) where
  brownian := h.isFilteredBrownianReal_XW
  adapted_W := h.adaptedBefore_of h.measurable_WE
  adapted_VL := fun _ => h.adaptedBefore_of h.measurable_VE
  adapted_VR := fun i => i.elim0
  ae_path := by
    filter_upwards [hPG] with ω hω
    have hcp := h.clockPath hω (hgap ω hω) (hneg ω hω).ne
    have hpath := hcp.isSLEPathUpTo_left hρ (hneg ω hω)
    rw [hx ω hω, ← h.ae_mem_lt hω] at hpath
    simp only [Real.toNNReal_coe] at hpath
    have e1 : (fun i t => (![] : Fin 0 → ℝ≥0 → Ω → ℝ) i t ω) = ![] := funext fun i => i.elim0
    rw [e1]
    exact hpath

end WinHyp

end IGBlueprint.Lib.ChartInst
