import IGBlueprint.Lib.ChartTrace
import InteractingSLE.Spec.Sec7.ContinuityProb10Stop

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal Real ENNReal

/-! # The canonical window traces of the window evolution

The clock at the exit stop of level `3ε` (capped at `cap/2`) is a positive stopping time of the
time-changed filtration, before the lifetime, at which the one-point word is good. Leo's stopped
continuity theorem (`Sec7.SeedStop.ae_trace_of_complete_of_stop`) with the frozen Theorem 1.3 then
gives a generating trace, hence the canonical window trace for every window `T₀ < cap` along which
the pole keeps clearance `4ε`. -/

namespace IGBlueprint.Lib.ChartInst

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.GapPath IGBlueprint.Lib.WinDet
  IGBlueprint.Lib.ChartPath IGBlueprint.Lib.ChartProc IGBlueprint.Lib.ChartIto

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The exit stop of level `3ε`, capped at `cap/2`. -/
def S3 (p : Prm) (w : ℝ≥0 → Ω → ℝ) (G : Set Ω) (cap : ℝ≥0) : Ω → ℝ≥0 :=
  Sx p w G (3 * p.ε) (cap / 2)

open Classical in
/-- The stop of the evolution: the clock at `S3`. -/
def T3 (p : Prm) (cap : ℝ≥0) (a0 : Ω → ℝ) (w : ℝ≥0 → Ω → ℝ) (G : Set Ω) (ω : Ω) : ℝ≥0 :=
  if ω ∈ G then (ut p a0 w (S3 p w G cap ω) ω).toNNReal else 1

namespace WinHyp

variable {𝓗 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {q μ ρ : ℝ} {p : Prm} {cap : ℝ≥0}
  {a0 : Ω → ℝ} {w g β βt : ℝ≥0 → Ω → ℝ} {m : ℝ} {G : Set Ω}

variable (h : WinHyp 𝓗 P q μ ρ p cap a0 w g β βt m G)
include h

theorem Y_mem_S3 (hy4 : ∀ ω ∈ G, y0 p w ω ∈ Icc (4 * p.ε) (2 * π - 4 * p.ε)) {ω : Ω}
    (hω : ω ∈ G) {t : ℝ≥0} (ht : t ≤ S3 p w G cap ω) :
    Yt p w t ω ∈ Icc (3 * p.ε) (2 * π - 3 * p.ε) := by
  refine Yt_mem_of_le_Sx h.hwc h.hε h.hεπ hω ?_ ht
  rw [Yt_zero h.hwc h.hε h.hεπ]
  have := hy4 ω hω
  have := h.hε
  exact ⟨by linarith [(hy4 ω hω).1], by linarith [(hy4 ω hω).2]⟩

theorem S3_pos (hcap : 0 < cap) (hy4 : ∀ ω ∈ G, y0 p w ω ∈ Icc (4 * p.ε) (2 * π - 4 * p.ε))
    {ω : Ω} (hω : ω ∈ G) : 0 < S3 p w G cap ω := by
  refine lt_Sx h.hwc h.hε h.hεπ hω (half_pos hcap) fun t ht => ?_
  have ht0 : t = 0 := le_antisymm ht bot_le
  rw [ht0, Yt_zero h.hwc h.hε h.hεπ]
  have := h.hε
  exact ⟨by linarith [(hy4 ω hω).1], by linarith [(hy4 ω hω).2]⟩

theorem S3_lt_S2 (hcap : 0 < cap) (hy4 : ∀ ω ∈ G, y0 p w ω ∈ Icc (4 * p.ε) (2 * π - 4 * p.ε))
    {ω : Ω} (hω : ω ∈ G) : S3 p w G cap ω < S2 p w G cap ω := by
  refine lt_Sx h.hwc h.hε h.hεπ hω ((Sx_le ω).trans_lt (half_lt_self hcap)) fun t ht => ?_
  have hY := h.Y_mem_S3 hy4 hω ht
  have := h.hε
  exact ⟨by linarith [hY.1], by linarith [hY.2]⟩

theorem ut_S3_pos (hcap : 0 < cap) (hy4 : ∀ ω ∈ G, y0 p w ω ∈ Icc (4 * p.ε) (2 * π - 4 * p.ε))
    {ω : Ω} (hω : ω ∈ G) : 0 < ut p a0 w (S3 p w G cap ω) ω := by
  have hm := up_strictMonoOn (A0 := a0 ω) (y0 := y0 p w ω) (continuous_rp h.hwc ω) h.hε h.hεπ
    (h.a0_pos hω)
  have := hm (mem_Ici.2 le_rfl) (mem_Ici.2 (S3 p w G cap ω).coe_nonneg)
    (NNReal.coe_pos.2 (h.S3_pos hcap hy4 hω))
  rw [up_zero] at this
  exact this

theorem ut_S3_lt (hcap : 0 < cap) (hy4 : ∀ ω ∈ G, y0 p w ω ∈ Icc (4 * p.ε) (2 * π - 4 * p.ε))
    {ω : Ω} (hω : ω ∈ G) : ut p a0 w (S3 p w G cap ω) ω < ut p a0 w (S2 p w G cap ω) ω := by
  have hm := up_strictMonoOn (A0 := a0 ω) (y0 := y0 p w ω) (continuous_rp h.hwc ω) h.hε h.hεπ
    (h.a0_pos hω)
  exact hm (mem_Ici.2 (S3 p w G cap ω).coe_nonneg) (mem_Ici.2 (S2 p w G cap ω).coe_nonneg)
    (NNReal.coe_lt_coe.2 (h.S3_lt_S2 hcap hy4 hω))

theorem T3_pos (hcap : 0 < cap) (hy4 : ∀ ω ∈ G, y0 p w ω ∈ Icc (4 * p.ε) (2 * π - 4 * p.ε))
    (ω : Ω) : 0 < T3 p cap a0 w G ω := by
  by_cases hω : ω ∈ G
  · simp only [T3, hω, if_true]
    exact Real.toNNReal_pos.2 (h.ut_S3_pos hcap hy4 hω)
  · simp only [T3, hω, if_false]; exact one_pos

theorem T3_coe {ω : Ω} (hcap : 0 < cap)
    (hy4 : ∀ ω ∈ G, y0 p w ω ∈ Icc (4 * p.ε) (2 * π - 4 * p.ε)) (hω : ω ∈ G) :
    (T3 p cap a0 w G ω : ℝ) = ut p a0 w (S3 p w G cap ω) ω := by
  simp only [T3, hω, if_true]
  exact Real.coe_toNNReal _ (h.ut_S3_pos hcap hy4 hω).le

theorem T3_lt_τE (hcap : 0 < cap) (hy4 : ∀ ω ∈ G, y0 p w ω ∈ Icc (4 * p.ε) (2 * π - 4 * p.ε))
    {ω : Ω} (hω : ω ∈ G) : (T3 p cap a0 w G ω : ℝ≥0∞) < τE p cap a0 w G ω := by
  simp only [τE, hω, if_true]
  rw [ENNReal.lt_ofReal_iff_toReal_lt ENNReal.coe_ne_top, ENNReal.coe_toReal,
    h.T3_coe hcap hy4 hω]
  exact h.ut_S3_lt hcap hy4 hω

theorem clkW_S3 (hcap : 0 < cap) (hy4 : ∀ ω ∈ G, y0 p w ω ∈ Icc (4 * p.ε) (2 * π - 4 * p.ε))
    {ω : Ω} (hω : ω ∈ G) :
    clkW q ρ p cap a0 w g βt G ω (S3 p w G cap ω) = ut p a0 w (S3 p w G cap ω) ω := by
  rw [h.clkW_of_mem hω, min_eq_left (h.S3_lt_S2 hcap hy4 hω).le, sub_self, add_zero]

theorem tauW_T3 (hcap : 0 < cap) (hy4 : ∀ ω ∈ G, y0 p w ω ∈ Icc (4 * p.ε) (2 * π - 4 * p.ε))
    {ω : Ω} (hω : ω ∈ G) :
    tauW q ρ p cap a0 w g βt G (T3 p cap a0 w G ω) ω = S3 p w G cap ω := by
  refine (h.clkW_strictMono ω).injective ?_
  rw [h.clkW_tauW, h.clkW_S3 hcap hy4 hω, h.T3_coe hcap hy4 hω]

theorem isStoppingTime_T3 (hcap : 0 < cap)
    (hy4 : ∀ ω ∈ G, y0 p w ω ∈ Icc (4 * p.ε) (2 * π - 4 * p.ε)) :
    IsStoppingTime (Zhan.Retarget.timeChangeFilt 𝓗 h.isStoppingTime_invClk h.invClk_mono)
      fun ω => (T3 p cap a0 w G ω : WithTop ℝ≥0) := by
  intro v
  have hS3 : IsStoppingTime 𝓗 fun ω => (S3 p w G cap ω : WithTop ℝ≥0) :=
    isStoppingTime_Sx h.hwm h.hwc h.hε h.hεπ h.hG _ _
  have hle := IsStoppingTime.measurableSet_stopping_time_le hS3 (h.isStoppingTime_invClk v)
  have e : {ω | (T3 p cap a0 w G ω : WithTop ℝ≥0) ≤ (v : WithTop ℝ≥0)} =
      (G ∩ {ω | ((S3 p w G cap ω : ℝ≥0) : WithTop ℝ≥0) ≤
        ZhanGT4.invClock (clkW q ρ p cap a0 w g βt G) v ω}) ∪ (Gᶜ ∩ {_ω | (1 : ℝ≥0) ≤ v}) := by
    ext ω
    simp only [mem_setOf_eq, mem_union, mem_inter_iff, mem_compl_iff, WithTop.coe_le_coe,
      h.invClock_eq]
    by_cases hω : ω ∈ G
    · simp only [hω, true_and, not_true, false_and, or_false]
      rw [← (h.clkW_strictMono ω).le_iff_le (a := S3 p w G cap ω), h.clkW_tauW,
        h.clkW_S3 hcap hy4 hω,
        ← NNReal.coe_le_coe, h.T3_coe hcap hy4 hω]
    · simp only [T3, hω, if_false, false_and, not_false_eq_true, true_and, false_or]
  rw [e]
  exact ((h.measurableSet_G_tc v).inter hle).union
    ((h.measurableSet_G_tc v).compl.inter (MeasurableSet.const _))

theorem isStoppingTime_T3_aug (hcap : 0 < cap)
    (hy4 : ∀ ω ∈ G, y0 p w ω ∈ Icc (4 * p.ε) (2 * π - 4 * p.ε)) :
    IsStoppingTime (usualAugmentation
      (Zhan.Retarget.timeChangeFilt 𝓗 h.isStoppingTime_invClk h.invClk_mono) P)
      fun ω => (T3 p cap a0 w G ω : WithTop ℝ≥0) := fun v =>
  Ito.le_usualAugmentation _ P v _ (h.isStoppingTime_T3 hcap hy4 v)

/-- The window evolution at `T3` sits at `S3`. -/
theorem VE_sub_WE_T3 (hcap : 0 < cap)
    (hy4 : ∀ ω ∈ G, y0 p w ω ∈ Icc (4 * p.ε) (2 * π - 4 * p.ε)) {ω : Ω} (hω : ω ∈ G) :
    VE q ρ p cap a0 w g βt G (T3 p cap a0 w G ω) ω - WE q ρ p cap a0 w g βt G (T3 p cap a0 w G ω) ω =
      Vh (a0 ω) p.ε (y0 p w ω) (rp w ω) (rp g ω) (S3 p w G cap ω) -
        Wh (a0 ω) p.ε (y0 p w ω) (rp w ω) (S3 p w G cap ω) := by
  simp only [VE, WE, h.tauW_T3 hcap hy4 hω]

theorem S3_mem (hcap : 0 < cap) (hy4 : ∀ ω ∈ G, y0 p w ω ∈ Icc (4 * p.ε) (2 * π - 4 * p.ε))
    {ω : Ω} (hω : ω ∈ G) : ((S3 p w G cap ω : ℝ≥0) : ℝ) ∈ Icc 0 (S2 p w G cap ω : ℝ) :=
  ⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.2 (h.S3_lt_S2 hcap hy4 hω).le⟩

/-- The pole clearance of a window gives a window before the exit stop. -/
theorem lt_S2_of_inside {ω : Ω} (hω : ω ∈ G) {T0 : ℝ} (hT0 : 0 ≤ T0) (hTc : T0 < cap)
    (hin : ∀ r ∈ Icc 0 T0, Yp p.ε (y0 p w ω) (rp w ω) r ∈ Icc (4 * p.ε) (2 * π - 4 * p.ε)) :
    T0 < S2 p w G cap ω := by
  have hTc' : T0.toNNReal < cap := by
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hT0]; exact hTc
  have := lt_Sx (G := G) (ℓ := 2 * p.ε) h.hwc h.hε h.hεπ hω hTc' fun t ht => by
    have ht' : (t : ℝ) ≤ T0 := by
      have := NNReal.coe_le_coe.2 ht
      rwa [Real.coe_toNNReal _ hT0] at this
    have hY := hin t ⟨t.coe_nonneg, ht'⟩
    rw [Yt_eq_Yp]
    have := h.hε
    exact ⟨by linarith [hY.1], by linarith [hY.2]⟩
  have := NNReal.coe_lt_coe.2 this
  rwa [Real.coe_toNNReal _ hT0] at this

/-- The canonical window trace from a generating trace of the evolution, for one path. -/
theorem canon_of_trace {ω : Ω} (hω : ω ∈ G) {η : ℝ≥0 → ℂ}
    (hη : IsGeneratingTrace (fun t => WE q ρ p cap a0 w g βt G t ω) (τE p cap a0 w G ω) η)
    {T0 : ℝ} (hT0 : 0 ≤ T0) (hTc : T0 < cap)
    (hin : ∀ r ∈ Icc 0 T0, Yp p.ε (y0 p w ω) (rp w ω) r ∈ Icc (4 * p.ε) (2 * π - 4 * p.ε)) :
    ∃ η' : ℝ → ℂ,
      IsLoewnerTraceLT (chD (a0 ω) p.ε (y0 p w ω) (rp w ω) T0)
        (up (a0 ω) p.ε (y0 p w ω) (rp w ω) T0) η' ∧
      ContinuousOn η' (Icc 0 (up (a0 ω) p.ε (y0 p w ω) (rp w ω) T0)) := by
  rw [h.ae_mem_lt hω] at hη
  refine loewner_chD (continuous_rp h.hwc ω) h.hε h.hεπ (h.a0_pos hω) hT0
    (h.lt_S2_of_inside hω hT0 hTc hin) (τ := fun v => (tauW q ρ p cap a0 w g βt G v ω : ℝ))
    (fun v hv => ⟨NNReal.coe_nonneg _, h.ut_tauW hω hv⟩) (fun v _ => rfl) hη

/-- **Canonical window traces of the window evolution, right word.** -/
theorem ae_canon_right [IsProbabilityMeasure P] (hρ : -2 < ρ) (hPG : ∀ᵐ ω ∂P, ω ∈ G)
    (hcap : 0 < cap) (hy4 : ∀ ω ∈ G, y0 p w ω ∈ Icc (4 * p.ε) (2 * π - 4 * p.ε))
    (hgap : ∀ ω ∈ G, GapOn (rp w ω) (rp g ω) (S2 p w G cap ω))
    (hpos : ∀ ω ∈ G, 0 < Real.sin (bb p.ε (y0 p w ω) (rp w ω) (rp g ω) 0)) {xr : ℝ}
    (hxr : 0 ≤ xr) (hx : ∀ ω ∈ G, Vh (a0 ω) p.ε (y0 p w ω) (rp w ω) (rp g ω) 0 = xr) :
    ∀ᵐ ω ∂P, ω ∈ G → ∀ T0 : ℝ, 0 ≤ T0 → T0 < cap →
      (∀ r ∈ Icc 0 T0, Yp p.ε (y0 p w ω) (rp w ω) r ∈ Icc (4 * p.ε) (2 * π - 4 * p.ε)) →
      ∃ η' : ℝ → ℂ,
        IsLoewnerTraceLT (chD (a0 ω) p.ε (y0 p w ω) (rp w ω) T0)
          (up (a0 ω) p.ε (y0 p w ω) (rp w ω) T0) η' ∧
        ContinuousOn η' (Icc 0 (up (a0 ω) p.ε (y0 p w ω) (rp w ω) T0)) := by
  have hE := h.isSLEEvolutionUpTo_right hρ hPG hgap hpos hx
  have hF : IsOrderedForceWord (![] : Fin 0 → ℝ) ![xr] :=
    ⟨fun i => i.elim0, fun i => i.elim0, fun a b _ => by rw [Subsingleton.elim a b],
      fun i => by fin_cases i; simpa using hxr⟩
  have hgood : ∀ᵐ ω ∂P, Sec2.Assembly2.GoodWord (![] : Fin 0 → ℝ) ![ρ]
      (Sec2.Assembly2.contWord (WE q ρ p cap a0 w g βt G) ![] (fun _ => VE q ρ p cap a0 w g βt G)
        (T3 p cap a0 w G) ω) := by
    filter_upwards [hPG] with ω hω
    have hcp := h.clockPath (βt := βt) hω (hgap ω hω) (hpos ω hω).ne'
    have hd := hcp.Wh_le_Vh (hpos ω hω) (h.S3_mem hcap hy4 hω)
    have hd' := h.VE_sub_WE_T3 hcap hy4 hω
    refine ⟨fun i => i.elim0, ⟨fun i => i.elim0, fun i => i.elim0,
      fun a b _ => by rw [Subsingleton.elim a b], fun i => ?_⟩, not_threshold_one hρ _ _ _⟩
    simp only [Sec2.Assembly2.contWord]
    rw [hd']
    linarith
  have hT := h.isStoppingTime_T3_aug hcap hy4
  have hTτ : ∀ᵐ ω ∂P, (T3 p cap a0 w G ω : ℝ≥0∞) < τE p cap a0 w G ω := by
    filter_upwards [hPG] with ω hω using h.T3_lt_τE hcap hy4 hω
  have htr := Sec7.SeedStop.ae_trace_of_complete_of_stop h.hq hE
    (isCompleteForceWord_of_ordered h.hq _ _ hF) hT (h.T3_pos hcap hy4) hTτ
    hgood
  filter_upwards [htr] with ω hω hG T0 hT0 hTc hin
  obtain ⟨η, hη, -⟩ := hω
  exact h.canon_of_trace hG hη hT0 hTc hin

/-- **Canonical window traces of the window evolution, left word.** -/
theorem ae_canon_left [IsProbabilityMeasure P] (hρ : -2 < ρ) (hPG : ∀ᵐ ω ∂P, ω ∈ G)
    (hcap : 0 < cap) (hy4 : ∀ ω ∈ G, y0 p w ω ∈ Icc (4 * p.ε) (2 * π - 4 * p.ε))
    (hgap : ∀ ω ∈ G, GapOn (rp w ω) (rp g ω) (S2 p w G cap ω))
    (hneg : ∀ ω ∈ G, Real.sin (bb p.ε (y0 p w ω) (rp w ω) (rp g ω) 0) < 0) {xl : ℝ}
    (hxl : xl ≤ 0) (hx : ∀ ω ∈ G, Vh (a0 ω) p.ε (y0 p w ω) (rp w ω) (rp g ω) 0 = xl) :
    ∀ᵐ ω ∂P, ω ∈ G → ∀ T0 : ℝ, 0 ≤ T0 → T0 < cap →
      (∀ r ∈ Icc 0 T0, Yp p.ε (y0 p w ω) (rp w ω) r ∈ Icc (4 * p.ε) (2 * π - 4 * p.ε)) →
      ∃ η' : ℝ → ℂ,
        IsLoewnerTraceLT (chD (a0 ω) p.ε (y0 p w ω) (rp w ω) T0)
          (up (a0 ω) p.ε (y0 p w ω) (rp w ω) T0) η' ∧
        ContinuousOn η' (Icc 0 (up (a0 ω) p.ε (y0 p w ω) (rp w ω) T0)) := by
  have hE := h.isSLEEvolutionUpTo_left hρ hPG hgap hneg hx
  have hF : IsOrderedForceWord ![xl] (![] : Fin 0 → ℝ) :=
    ⟨fun a b _ => by rw [Subsingleton.elim a b], fun i => by fin_cases i; simpa using hxl,
      fun i => i.elim0, fun i => i.elim0⟩
  have hgood : ∀ᵐ ω ∂P, Sec2.Assembly2.GoodWord ![ρ] (![] : Fin 0 → ℝ)
      (Sec2.Assembly2.contWord (WE q ρ p cap a0 w g βt G) (fun _ => VE q ρ p cap a0 w g βt G) ![]
        (T3 p cap a0 w G) ω) := by
    filter_upwards [hPG] with ω hω
    have hcp := h.clockPath (βt := βt) hω (hgap ω hω) (hneg ω hω).ne
    have hd := hcp.Vh_le_Wh (hneg ω hω) (h.S3_mem hcap hy4 hω)
    have hd' := h.VE_sub_WE_T3 hcap hy4 hω
    refine ⟨fun _ j => j.elim0, ⟨fun a b _ => by rw [Subsingleton.elim a b], fun i => ?_,
      fun i => i.elim0, fun i => i.elim0⟩, not_threshold_one' hρ _ _ _⟩
    simp only [Sec2.Assembly2.contWord]
    rw [hd']
    linarith
  have hT := h.isStoppingTime_T3_aug hcap hy4
  have hTτ : ∀ᵐ ω ∂P, (T3 p cap a0 w G ω : ℝ≥0∞) < τE p cap a0 w G ω := by
    filter_upwards [hPG] with ω hω using h.T3_lt_τE hcap hy4 hω
  have htr := Sec7.SeedStop.ae_trace_of_complete_of_stop h.hq hE
    (isCompleteForceWord_of_ordered h.hq _ _ hF) hT (h.T3_pos hcap hy4) hTτ
    hgood
  filter_upwards [htr] with ω hω hG T0 hT0 hTc hin
  obtain ⟨η, hη, -⟩ := hω
  exact h.canon_of_trace hG hη hT0 hTc hin

end WinHyp

end IGBlueprint.Lib.ChartInst
