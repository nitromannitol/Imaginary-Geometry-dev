import IGBlueprint.Lib.ChartInstD

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal Real ENNReal

/-! # The chart Brownian motion of the window on `Ω`

Under `WinHyp` (adapted continuous driver and gap, a Brownian motion `β̃`, a time-0 event `G` on
which `WinGood` holds), the chart martingale of the window, stopped at the exit stop of level `2ε`
and run in its own clock, is a Brownian motion in the time-changed filtration. -/

namespace IGBlueprint.Lib.ChartInst

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.GapPath IGBlueprint.Lib.WinDet
  IGBlueprint.Lib.ChartPath IGBlueprint.Lib.ChartProc IGBlueprint.Lib.ChartIto
  IGBlueprint.Lib.ChartGen

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The assumptions of the window on `Ω`. -/
structure WinHyp (𝓗 : Filtration ℝ≥0 mΩ) (P : Measure Ω) (q μ ρ : ℝ) (p : Prm) (cap : ℝ≥0)
    (a0 : Ω → ℝ) (w g β βt : ℝ≥0 → Ω → ℝ) (m : ℝ) (G : Set Ω) : Prop where
  hq : 0 < q
  hε : 0 < p.ε
  hε4 : 4 * p.ε ≤ π
  hm : 0 < m
  hwm : StronglyAdapted 𝓗 w
  hwc : ∀ ω, Continuous (w · ω)
  hgm : StronglyAdapted 𝓗 g
  hgc : ∀ ω, Continuous (g · ω)
  ha : Measurable[𝓗 0] a0
  hB : IsFilteredBrownianReal 𝓗 βt P
  hBc : ∀ ω, Continuous (βt · ω)
  hB0 : ∀ ω, βt 0 ω = 0
  hG : MeasurableSet[𝓗 0] G
  good : ∀ ω ∈ G, WinGood q μ ρ p cap a0 w g β βt m ω

/-- The exit stop of level `2ε`. -/
def S2 (p : Prm) (w : ℝ≥0 → Ω → ℝ) (G : Set Ω) (cap : ℝ≥0) : Ω → ℝ≥0 :=
  Sx p w G (2 * p.ε) cap

/-- The window clock. -/
def clkW (q ρ : ℝ) (p : Prm) (cap : ℝ≥0) (a0 : Ω → ℝ) (w g βt : ℝ≥0 → Ω → ℝ) (G : Set Ω) :
    Ω → ℝ≥0 → ℝ :=
  clk (Θi q p w βt) (At p a0 w) (Ki ρ p a0 w g) (ut p a0 w) G (S2 p w G cap)

/-- The window chart process before the time change. -/
def XW (q ρ : ℝ) (p : Prm) (cap : ℝ≥0) (a0 : Ω → ℝ) (w g βt : ℝ≥0 → Ω → ℝ) (G : Set Ω) :
    ℝ≥0 → Ω → ℝ :=
  Xlim q (Θi q p w βt) (At p a0 w) (Ki ρ p a0 w g) (ut p a0 w) βt G (S2 p w G cap)

namespace WinHyp

variable {𝓗 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {q μ ρ : ℝ} {p : Prm} {cap : ℝ≥0}
  {a0 : Ω → ℝ} {w g β βt : ℝ≥0 → Ω → ℝ} {m : ℝ} {G : Set Ω}

variable (h : WinHyp 𝓗 P q μ ρ p cap a0 w g β βt m G)
include h

theorem hεπ : p.ε < π := by linarith [h.hε, h.hε4, Real.pi_pos]

theorem measurable_Θi (t : ℝ≥0) : Measurable[𝓗 t] (Θi q p w βt t) :=
  (measurable_Yt h.hwm h.hwc h.hε h.hεπ t).add (measurable_const.mul (h.hB.2.1 t))

theorem continuous_Θi (ω : Ω) : Continuous (Θi q p w βt · ω) :=
  (continuous_Yt h.hwc h.hε h.hεπ ω).add (continuous_const.mul (h.hBc ω))

theorem measurable_A (t : ℝ≥0) : Measurable[𝓗 t] (At p a0 w t) :=
  measurable_At h.hwm h.hwc h.ha h.hε h.hεπ t

theorem measurable_K (t : ℝ≥0) : Measurable[𝓗 t] (Ki ρ p a0 w g t) :=
  (measurable_Ct h.hwm h.hwc h.ha h.hε h.hεπ t).sub
    (measurable_Rt h.hwm h.hwc h.hgm h.hgc h.ha h.hε h.hεπ ρ t)

theorem measurable_U (t : ℝ≥0) : Measurable[𝓗 t] (ut p a0 w t) :=
  measurable_ut h.hwm h.hwc h.ha h.hε h.hεπ t

theorem measurable_I (t : ℝ≥0) : Measurable[𝓗 t] (Ii q ρ p a0 w g t) :=
  measurable_Ii h.hwm h.hwc h.hgm h.hgc h.ha h.hε h.hεπ t

theorem continuous_K {ω : Ω} (hω : ω ∈ G) : Continuous (Ki ρ p a0 w g · ω) := by
  have hR : Continuous fun t : ℝ≥0 => Rt p ρ a0 w g t ω := by
    refine continuous_of_Icc (f := fun r => ∫ v in (0 : ℝ)..r,
      Rd ρ p.ε (y0 p w ω) (a0 ω) (rp w ω) (rp g ω) v) fun T hT => ?_
    have hi := intervalIntegrable_Rd (ρ := ρ) (A0 := a0 ω) (y0 := y0 p w ω)
      (continuous_rp h.hwc ω) h.hε h.hεπ hT ((h.good ω hω).path.gi T hT)
    have := intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
    rwa [uIcc_of_le hT] at this
  exact (continuous_Ct h.hwc h.hε h.hεπ ω).sub hR

theorem continuous_I {ω : Ω} (hω : ω ∈ G) : Continuous (Ii q ρ p a0 w g · ω) := by
  refine continuous_of_Icc (f := fun r => ∫ s in (0 : ℝ)..r, ‖lam q ρ p a0 w g s ω‖)
    fun T hT => ?_
  have hi := (intervalIntegrable_lam (q := q) (ρ := ρ) (a0 := a0) h.hwc h.hε h.hεπ hT
    ((h.good ω hω).path.gi T hT)).norm
  have := intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
  rwa [uIcc_of_le hT] at this

theorem isStoppingTime_S2 : IsStoppingTime 𝓗 fun ω => (S2 p w G cap ω : WithTop ℝ≥0) :=
  isStoppingTime_Sx h.hwm h.hwc h.hε h.hεπ h.hG _ _

theorem S2_le_cap (ω : Ω) : S2 p w G cap ω ≤ cap := Sx_le ω

theorem Y_mem {ω : Ω} (hω : ω ∈ G) {t : ℝ≥0} (ht : t ≤ S2 p w G cap ω) :
    Yt p w t ω ∈ Icc (2 * p.ε) (2 * π - 2 * p.ε) := by
  refine Yt_mem_of_le_Sx h.hwc h.hε h.hεπ hω ?_ ht
  rw [Yt_zero h.hwc h.hε h.hεπ]
  exact (h.good ω hω).y0mem

theorem Y_mem' {ω : Ω} (hω : ω ∈ G) {t : ℝ≥0} (ht : t ≤ S2 p w G cap ω) :
    Yt p w t ω ∈ Icc p.ε (2 * π - p.ε) := by
  have hY := h.Y_mem hω ht
  have := h.hε
  exact ⟨by linarith [hY.1], by linarith [hY.2]⟩

theorem hUlb : ∀ ω ∈ G, ∀ s t : ℝ≥0, s ≤ t → t ≤ S2 p w G cap ω →
    cL p.ε cap m * ((t : ℝ) - s) ≤ ut p a0 w t ω - ut p a0 w s ω := fun ω hω _ _ hst ht =>
  ut_sub_ge h.hwc h.hε h.hεπ h.hm (h.good ω hω).a0mem hst (ht.trans (h.S2_le_cap ω))

theorem clk_mono (ω : Ω) : Monotone (clkW q ρ p cap a0 w g βt G ω) := fun s t hst => by
  have := clk_sub_ge (Θ := Θi q p w βt) (A := At p a0 w) (K := Ki ρ p a0 w g)
    (cL_pos (ε := p.ε) (cap := cap) h.hm).le cL_le_one h.hUlb ω hst
  have hc := cL_pos (ε := p.ε) (cap := (cap : ℝ)) h.hm
  have hst' : (s : ℝ) ≤ t := hst
  have : 0 ≤ cL p.ε cap m * ((t : ℝ) - s) := mul_nonneg hc.le (by linarith)
  simp only [clkW]
  linarith

theorem measurable_clk (r : ℝ≥0) :
    Measurable[𝓗 r] fun ω => clkW q ρ p cap a0 w g βt G ω r :=
  measurable_Clim h.hG h.measurable_Θi h.measurable_A h.measurable_K h.measurable_U
    (fun ω _ => h.continuous_Θi ω) (fun ω _ => continuous_At h.hwc h.hε h.hεπ ω)
    (fun ω hω => h.continuous_K hω) (fun ω _ => continuous_ut h.hwc h.hε h.hεπ ω)
    h.isStoppingTime_S2 r

theorem continuous_clkW (ω : Ω) : Continuous (clkW q ρ p cap a0 w g βt G ω) :=
  continuous_clk (fun ω _ => continuous_ut h.hwc h.hε h.hεπ ω) ω

theorem isStoppingTime_invClk (u : ℝ≥0) :
    IsStoppingTime 𝓗 (ZhanGT4.invClock (clkW q ρ p cap a0 w g βt G) u) :=
  ZhanGT4.isStoppingTime_invClock h.continuous_clkW h.clk_mono h.measurable_clk u

theorem invClk_mono (u v : ℝ≥0) (huv : u ≤ v) (ω : Ω) :
    ZhanGT4.invClock (clkW q ρ p cap a0 w g βt G) u ω ≤
      ZhanGT4.invClock (clkW q ρ p cap a0 w g βt G) v ω :=
  ZhanGT4.invClock_mono h.continuous_clkW h.clk_mono u v huv ω

/-- **The chart Brownian motion of the window.** -/
theorem isFilteredBrownianReal_XW :
    IsFilteredBrownianReal (Zhan.Retarget.timeChangeFilt 𝓗 h.isStoppingTime_invClk h.invClk_mono)
      (fun u ω => XW q ρ p cap a0 w g βt G
        (ZhanGT4.invClockT (clkW q ρ p cap a0 w g βt G) u ω) ω) P := by
  have hε₁ : 0 < 2 * p.ε := by linarith [h.hε]
  have hε₁π : 2 * p.ε ≤ π := by linarith [h.hε, h.hε4]
  exact isFilteredBrownianReal_chart (Bt := βt) (I := Ii q ρ p a0 w g) hε₁ hε₁π h.hB h.hBc h.hB0
    h.hG h.measurable_Θi h.measurable_A h.measurable_K h.measurable_U h.measurable_I
    (fun ω _ => h.continuous_Θi ω) (fun ω _ => continuous_At h.hwc h.hε h.hεπ ω)
    (fun ω hω => h.continuous_K hω) (fun ω _ => continuous_ut h.hwc h.hε h.hεπ ω)
    (fun ω hω => h.continuous_I hω) h.isStoppingTime_S2
    (lam := lam q ρ p a0 w g)
    (fun ω hω t ht => intervalIntegrable_lam h.hwc h.hε h.hεπ ht ((h.good ω hω).path.gi t ht))
    (fun ω hω t ht => state_eq_win h.hq h.hwc h.hε h.hεπ (h.good ω hω)
      (ht.trans (h.S2_le_cap ω)))
    (fun ω _ t _ => rfl)
    (fun ν ω hω s hs hsS => itoGen_win h.hq h.hε ν hs
      (h.Y_mem' hω ((Real.toNNReal_le_iff_le_coe).2 hsS)))
    (fun ω hω t ht => by
      have e : Θi q p w βt t ω - Real.sqrt q * βt t ω = Yt p w t ω := by simp only [Θi]; ring
      rw [e]; exact h.Y_mem hω ht)
    (fun ω hω => mOf_zero_win h.hwc h.hε h.hεπ (h.good ω hω) (h.hB0 ω))
    (fun ω _ => by simp [ut, up])
    (Ub := Ub p.ε cap m)
    (fun ω hω t ht => abs_ut_le h.hwc h.hε h.hεπ h.hm (h.good ω hω).a0mem
      (ht.trans (h.S2_le_cap ω)))
    (cL_pos h.hm) cL_le_one h.hUlb h.isStoppingTime_invClk h.invClk_mono

end WinHyp

end IGBlueprint.Lib.ChartInst
