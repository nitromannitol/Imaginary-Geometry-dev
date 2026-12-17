import IGBlueprint.Lib.ChartEvol

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal Real ENNReal

/-! # The chart Brownian motion of the window, for a progressive gap

`WinHyp` asks the gap process `g` to be adapted with continuous paths. It enters the chart only
through `cot(g/2)`, and the Brownian theorem only through progressive measurability. `WinHypG`
asks only that `g` be progressive. This covers the proxy gap of a general circle word
(`RadialChordalLaw.gArt`), which carries the sum of the force terms and need not be continuous.

* `WinHyp.toG`: every `WinHyp` is a `WinHypG`;
* `WinHypG.isFilteredBrownianReal_XW`: the chart martingale, stopped at the exit stop of level
  `2ε` and run in its own clock, is a Brownian motion of the time-changed filtration;
* `WinHypG.inv`, `WinHypG.drive`: along each path of the time-0 event, `tauW` inverts the window
  clock and `√q BE = Wh ∘ tauW - Rp ∘ tauW`. -/

namespace IGBlueprint.Lib.RadialChordalLaw

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.GapPath IGBlueprint.Lib.WinDet
  IGBlueprint.Lib.ChartPath IGBlueprint.Lib.ChartProc IGBlueprint.Lib.ChartIto
  IGBlueprint.Lib.ChartGen IGBlueprint.Lib.ChartInst

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The assumptions of the window on `Ω`, with a progressive gap. -/
structure WinHypG (𝓗 : Filtration ℝ≥0 mΩ) (P : Measure Ω) (q μ ρ : ℝ) (p : Prm) (cap : ℝ≥0)
    (a0 : Ω → ℝ) (w g β βt : ℝ≥0 → Ω → ℝ) (m : ℝ) (G : Set Ω) : Prop where
  hq : 0 < q
  hε : 0 < p.ε
  hε4 : 4 * p.ε ≤ π
  hm : 0 < m
  hwm : StronglyAdapted 𝓗 w
  hwc : ∀ ω, Continuous (w · ω)
  hgp : IsStronglyProgressive 𝓗 g
  ha : Measurable[𝓗 0] a0
  hB : IsFilteredBrownianReal 𝓗 βt P
  hBc : ∀ ω, Continuous (βt · ω)
  hB0 : ∀ ω, βt 0 ω = 0
  hG : MeasurableSet[𝓗 0] G
  good : ∀ ω ∈ G, WinGood q μ ρ p cap a0 w g β βt m ω

variable {𝓗 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {q μ ρ : ℝ} {p : Prm} {cap : ℝ≥0}
  {a0 : Ω → ℝ} {w g β βt : ℝ≥0 → Ω → ℝ} {m : ℝ} {G : Set Ω}

theorem WinHyp.toG (h : WinHyp 𝓗 P q μ ρ p cap a0 w g β βt m G) :
    WinHypG 𝓗 P q μ ρ p cap a0 w g β βt m G where
  hq := h.hq
  hε := h.hε
  hε4 := h.hε4
  hm := h.hm
  hwm := h.hwm
  hwc := h.hwc
  hgp := prog_of_cont (fun t => (h.hgm t).measurable) h.hgc
  ha := h.ha
  hB := h.hB
  hBc := h.hBc
  hB0 := h.hB0
  hG := h.hG
  good := h.good

/-! ### Measurability from a progressive gap -/

theorem prog_cot (hgp : IsStronglyProgressive 𝓗 g) :
    IsStronglyProgressive 𝓗 fun s ω => Real.cot (g s ω / 2) :=
  prog_comp hgp (F := fun y => Real.cot (y / 2)) (measurable_cot.comp (measurable_id.div_const 2))

theorem prog_RdtG (hwm : StronglyAdapted 𝓗 w) (hwc : ∀ ω, Continuous (w · ω))
    (hgp : IsStronglyProgressive 𝓗 g) (ha : Measurable[𝓗 0] a0) (hε : 0 < p.ε)
    (hεπ : p.ε < π) (ρ : ℝ) :
    IsStronglyProgressive 𝓗 (Rdt p ρ a0 w g) := by
  have hA := prog_of_cont (measurable_At hwm hwc ha hε hεπ) (continuous_At hwc hε hεπ)
  have hZ := prog_of_cont (measurable_Zt hwm hwc hε hεπ) (continuous_Zt hwc hε hεπ)
  have hk := prog_cot hgp
  have hZ2 := prog_comp hZ (F := fun z => z ^ 2 + 1) (by fun_prop)
  have hρZ := prog_comp hZ (F := fun z => ρ * z) (by fun_prop)
  have hρk := prog_comp hk (F := fun z => ρ * z) (by fun_prop)
  have h := ((hA.mul hZ2).mul (hρZ.sub hρk))
  exact prog_comp h (F := fun z => z / 4) (by fun_prop)

theorem measurable_RtG (hwm : StronglyAdapted 𝓗 w) (hwc : ∀ ω, Continuous (w · ω))
    (hgp : IsStronglyProgressive 𝓗 g) (ha : Measurable[𝓗 0] a0) (hε : 0 < p.ε)
    (hεπ : p.ε < π) (ρ : ℝ) (t : ℝ≥0) :
    Measurable[𝓗 t] (Rt p ρ a0 w g t) := by
  have h := InteractingSLE.ZhanGT4.A1Asm.measurable_integral_of_progressive
    (prog_RdtG hwm hwc hgp ha hε hεπ ρ) t
  have e : Rt p ρ a0 w g t = fun ω => ∫ v in (0 : ℝ)..t, Rdt p ρ a0 w g v.toNNReal ω :=
    funext fun ω => Rt_def ρ t ω
  rw [e]; exact h

theorem prog_normLamG (hwm : StronglyAdapted 𝓗 w) (hwc : ∀ ω, Continuous (w · ω))
    (hgp : IsStronglyProgressive 𝓗 g) (ha : Measurable[𝓗 0] a0) (hε : 0 < p.ε)
    (hεπ : p.ε < π) :
    IsStronglyProgressive 𝓗 fun t ω => ‖lamN q ρ p a0 w g t ω‖ := by
  have hA := prog_of_cont (measurable_At hwm hwc ha hε hεπ) (continuous_At hwc hε hεπ)
  have hZ := prog_of_cont (measurable_Zt hwm hwc hε hεπ) (continuous_Zt hwc hε hεπ)
  set F : ℝ × ℝ × ℝ → ℝ := fun x =>
    ‖(((q - 4 - ρ) / 2 * x.2.1 + ρ / 2 * Real.cot (x.2.2 / 2),
      -x.1 * (x.2.1 ^ 2 + 1) / 2,
      -x.1 * (x.2.1 ^ 2 + 1) * x.2.1 / 2 -
        x.1 * (x.2.1 ^ 2 + 1) * (ρ * x.2.1 - ρ * Real.cot (x.2.2 / 2)) / 4,
      x.1 ^ 2 * (x.2.1 ^ 2 + 1) ^ 2 / 4) : St)‖ with hF
  have hFm : Measurable F := by
    have hc : Measurable fun x : ℝ × ℝ × ℝ => Real.cot (x.2.2 / 2) :=
      measurable_cot.comp ((measurable_snd.comp measurable_snd).div_const 2)
    refine Measurable.norm ?_
    refine Measurable.prodMk ?_ (Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_))
    · exact (measurable_const.mul (measurable_fst.comp measurable_snd)).add
        (measurable_const.mul hc)
    · exact ((measurable_fst.neg).mul
        (((measurable_fst.comp measurable_snd).pow_const 2).add measurable_const)).div_const 2
    · exact ((((measurable_fst.neg).mul
        (((measurable_fst.comp measurable_snd).pow_const 2).add measurable_const)).mul
        (measurable_fst.comp measurable_snd)).div_const 2).sub
        (((measurable_fst.mul (((measurable_fst.comp measurable_snd).pow_const 2).add
          measurable_const)).mul ((measurable_const.mul (measurable_fst.comp measurable_snd)).sub
          (measurable_const.mul hc))).div_const 4)
    · exact ((measurable_fst.pow_const 2).mul
        ((((measurable_fst.comp measurable_snd).pow_const 2).add measurable_const).pow_const 2)).div_const 4
  have h := prog_comp3 hA hZ hgp hFm
  convert h using 1
  funext t ω
  rw [lamN_eq]
  simp only [hF, Rdt]

theorem measurable_IiG (hwm : StronglyAdapted 𝓗 w) (hwc : ∀ ω, Continuous (w · ω))
    (hgp : IsStronglyProgressive 𝓗 g) (ha : Measurable[𝓗 0] a0) (hε : 0 < p.ε)
    (hεπ : p.ε < π) (t : ℝ≥0) :
    Measurable[𝓗 t] (Ii q ρ p a0 w g t) :=
  InteractingSLE.ZhanGT4.A1Asm.measurable_integral_of_progressive
    (prog_normLamG hwm hwc hgp ha hε hεπ) t

namespace WinHypG

variable (h : WinHypG 𝓗 P q μ ρ p cap a0 w g β βt m G)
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
    (measurable_RtG h.hwm h.hwc h.hgp h.ha h.hε h.hεπ ρ t)

theorem measurable_U (t : ℝ≥0) : Measurable[𝓗 t] (ut p a0 w t) :=
  measurable_ut h.hwm h.hwc h.ha h.hε h.hεπ t

theorem measurable_I (t : ℝ≥0) : Measurable[𝓗 t] (Ii q ρ p a0 w g t) :=
  measurable_IiG h.hwm h.hwc h.hgp h.ha h.hε h.hεπ t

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
  refine continuous_of_Icc (f := fun r => ∫ s in (0 : ℝ)..r, ‖ChartInst.lam q ρ p a0 w g s ω‖)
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

theorem clkW_sub_ge (ω : Ω) {s t : ℝ≥0} (hst : s ≤ t) :
    cL p.ε cap m * ((t : ℝ) - s) ≤
      clkW q ρ p cap a0 w g βt G ω t - clkW q ρ p cap a0 w g βt G ω s :=
  clk_sub_ge (Θ := Θi q p w βt) (A := At p a0 w) (K := Ki ρ p a0 w g)
    (cL_pos (ε := p.ε) (cap := cap) h.hm).le cL_le_one h.hUlb ω hst

theorem clk_mono (ω : Ω) : Monotone (clkW q ρ p cap a0 w g βt G ω) := fun s t hst => by
  have := h.clkW_sub_ge ω hst
  have hc := cL_pos (ε := p.ε) (cap := (cap : ℝ)) h.hm
  have hst' : (s : ℝ) ≤ t := hst
  have : 0 ≤ cL p.ε cap m * ((t : ℝ) - s) := mul_nonneg hc.le (by linarith)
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

/-- **The chart Brownian motion of the window**, for a progressive gap. -/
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
    (lam := ChartInst.lam q ρ p a0 w g)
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

/-! ### The window clock along one path -/

theorem clkW_of_mem {ω : Ω} (hω : ω ∈ G) (r : ℝ≥0) :
    clkW q ρ p cap a0 w g βt G ω r =
      ut p a0 w (min r (S2 p w G cap ω)) ω + ((r : ℝ) - (min r (S2 p w G cap ω) : ℝ≥0)) := by
  simp [clkW, clk, Clim, stateG, hω]

theorem clkW_zero (ω : Ω) : clkW q ρ p cap a0 w g βt G ω 0 = 0 := by
  by_cases hω : ω ∈ G
  · rw [h.clkW_of_mem hω]; simp [ut, up]
  · simp [clkW, clk, Clim, hω]

theorem clkW_lb (ω : Ω) (r : ℝ≥0) : cL p.ε cap m * r ≤ clkW q ρ p cap a0 w g βt G ω r := by
  have := h.clkW_sub_ge ω (s := 0) (t := r) (zero_le)
  rw [h.clkW_zero, NNReal.coe_zero, sub_zero, sub_zero] at this
  exact this

theorem clkW_strictMono (ω : Ω) : StrictMono (clkW q ρ p cap a0 w g βt G ω) := fun s t hst => by
  have := h.clkW_sub_ge ω hst.le
  have hc := cL_pos (ε := p.ε) (cap := (cap : ℝ)) h.hm
  have hst' : (s : ℝ) < t := hst
  nlinarith

theorem clkW_tauW (v : ℝ≥0) (ω : Ω) :
    clkW q ρ p cap a0 w g βt G ω (tauW q ρ p cap a0 w g βt G v ω) = v :=
  (ZhanGT4.invClock_eq_coe h.continuous_clkW h.clkW_zero (cL_pos h.hm) h.clkW_lb v ω).2.1

theorem continuous_tauW (ω : Ω) : Continuous fun v => tauW q ρ p cap a0 w g βt G v ω :=
  ZhanGT4.continuous_invClockT h.continuous_clkW h.clkW_strictMono h.clkW_zero (cL_pos h.hm)
    h.clkW_lb ω

theorem clkW_S2 {ω : Ω} (hω : ω ∈ G) :
    clkW q ρ p cap a0 w g βt G ω (S2 p w G cap ω) = ut p a0 w (S2 p w G cap ω) ω := by
  rw [h.clkW_of_mem hω, min_self, sub_self, add_zero]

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

/-- The pole keeps clearance `ε` on the window of a path of the time-0 event. -/
theorem inside {ω : Ω} (hω : ω ∈ G) :
    Inside p.ε (y0 p w ω) (rp w ω) (S2 p w G cap ω) := fun r hr => by
  have := h.Y_mem' hω (t := r.toNNReal) (Real.toNNReal_le_iff_le_coe.2 hr.2)
  rwa [Yt_eq_Yp, Real.coe_toNNReal _ hr.1] at this

/-- `tauW` inverts the clock `up` on the window. -/
theorem inv {ω : Ω} (hω : ω ∈ G) :
    IsInvClock (a0 ω) p.ε (y0 p w ω) (rp w ω) (S2 p w G cap ω)
      (fun v => (tauW q ρ p cap a0 w g βt G v.toNNReal ω : ℝ)) := fun v hv => by
  have hv' : ((v.toNNReal : ℝ≥0) : ℝ) ≤ ut p a0 w (S2 p w G cap ω) ω := by
    rw [Real.coe_toNNReal _ hv.1]; exact hv.2
  refine ⟨⟨NNReal.coe_nonneg _, h.tauW_le_S2 hω hv'⟩, ?_⟩
  have := h.ut_tauW hω hv'
  rw [Real.coe_toNNReal _ hv.1] at this
  exact this

/-- **The driver in the window clock**: `√q BE = Wh ∘ τ - R ∘ τ`. -/
theorem drive {ω : Ω} (hω : ω ∈ G) (s : ℝ≥0)
    (hs : (s : ℝ) ≤ up (a0 ω) p.ε (y0 p w ω) (rp w ω) (S2 p w G cap ω)) :
    Real.sqrt q * BE q ρ p cap a0 w g βt G s ω =
      Wh (a0 ω) p.ε (y0 p w ω) (rp w ω) (tauW q ρ p cap a0 w g βt G s ω) -
        Rp ρ p.ε (y0 p w ω) (a0 ω) (rp w ω) (rp g ω) (tauW q ρ p cap a0 w g βt G s ω) := by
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

end WinHypG

end IGBlueprint.Lib.RadialChordalLaw
