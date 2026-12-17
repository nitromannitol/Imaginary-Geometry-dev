import IGBlueprint.Lib.N20_2WinB
import IGBlueprint.Lib.ChartFinB

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology InteractingSLE
open scoped NNReal Real ENNReal

/-! # Node 20.2: landing in the window, in real chart time

`ChartTrace.loewner_chD` with its witness made explicit (`loewner_chD_eq`): the canonical window
trace is the clock-time trace read at `u(·)`. A zero of the radial gap at real time `r` before
the pole exit is a contact of the window force point with the window driver at clock time
`u(r)`, and the first zero is the first contact (`contact_of_gap_zero`). Together with
`WinHyp.ae_land_right` (`WinHyp.ae_landW_right`): almost surely every window `T₀ < cap` with
pole clearance `4ε` has a canonical window trace, and at the first zero `r ≤ T₀` of the gap that
trace is at the force point, `η'(u(r)) = x_R`. -/

namespace IGBlueprint.Lib.N20_2

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.GapPath IGBlueprint.Lib.WinDet
  IGBlueprint.Lib.ChartPath IGBlueprint.Lib.ChartProc IGBlueprint.Lib.ChartIto
  IGBlueprint.Lib.ChartInst

/-- **The canonical window trace from the generating trace**, with its witness. -/
theorem loewner_chD_eq {A0 ε y0 : ℝ} {w : ℝ → ℝ} (hw : Continuous w) (hε : 0 < ε) (hεπ : ε < π)
    (hA0 : 0 < A0) {T0 S : ℝ} (hT0 : 0 ≤ T0) (hTS : T0 < S) {W : ℝ≥0 → ℝ} {τ : ℝ≥0 → ℝ}
    (hτ : ∀ v : ℝ≥0, (v : ℝ) ≤ up A0 ε y0 w S → 0 ≤ τ v ∧ up A0 ε y0 w (τ v) = v)
    (hWτ : ∀ v : ℝ≥0, (v : ℝ) ≤ up A0 ε y0 w S → W v = Wh A0 ε y0 w (τ v))
    {η : ℝ≥0 → ℂ} (hη : IsGeneratingTrace W (ENNReal.ofReal (up A0 ε y0 w S)) η) :
    IsLoewnerTraceLT (chD A0 ε y0 w T0) (up A0 ε y0 w T0) (fun s => η s.toNNReal) ∧
      ContinuousOn (fun s => η s.toNNReal) (Icc 0 (up A0 ε y0 w T0)) := by
  have hmono := up_strictMonoOn (y0 := y0) hw hε hεπ hA0
  have hS0 : 0 ≤ S := hT0.trans hTS.le
  have hu0 : 0 ≤ up A0 ε y0 w T0 := up_nonneg hw hε hεπ hA0 hT0
  have huTS : up A0 ε y0 w T0 < up A0 ε y0 w S := hmono (mem_Ici.2 hT0) (mem_Ici.2 hS0) hTS
  set t₂ : ℝ := (up A0 ε y0 w T0 + up A0 ε y0 w S) / 2 with ht₂
  have h1 : up A0 ε y0 w T0 < t₂ := by rw [ht₂]; linarith
  have h2 : t₂ < up A0 ε y0 w S := by rw [ht₂]; linarith
  have hlt : ENNReal.ofReal t₂ < ENNReal.ofReal (up A0 ε y0 w S) :=
    (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 h2
  have hL := hη.isLoewnerTraceLT hlt
  refine ⟨⟨hL.1, hL.2.1.mono fun s hs => ⟨hs.1, hs.2.trans h1⟩,
    fun t ht htT => ?_⟩, hL.2.1.mono fun s hs => ⟨hs.1, hs.2.trans_lt h1⟩⟩
  rw [← hL.2.2 t ht (htT.trans h1)]
  -- the two drivers agree on `[0, u(T₀)]`
  refine Theorem14.SB.Cf.fwdHull_congr ht htT fun r hr => ?_
  have hr2 : r ∈ Icc (0 : ℝ) t₂ := ⟨hr.1, hr.2.trans h1.le⟩
  rw [frozenDrive_eq hr2]
  have hcU : ContinuousOn (up A0 ε y0 w) (Icc 0 T0) := fun x hx =>
    (hasDerivWithinAt_up hw hε hεπ hT0 hx).continuousWithinAt
  obtain ⟨hi1, hi2⟩ := IGBlueprint.Lib.SW.invClock_spec hT0 hcU
    (up_zero (A0 := A0) (ε := ε) (y0 := y0) (w := w)) hr
  have hrS : ((r.toNNReal : ℝ≥0) : ℝ) ≤ up A0 ε y0 w S := by
    rw [Real.coe_toNNReal _ hr.1]; exact hr.2.trans huTS.le
  obtain ⟨hτ0, hτu⟩ := hτ r.toNNReal hrS
  rw [Real.coe_toNNReal _ hr.1] at hτu
  have heq : τ r.toNNReal = IGBlueprint.Lib.SW.invClock (up A0 ε y0 w) T0 r :=
    hmono.injOn (mem_Ici.2 hτ0) (mem_Ici.2 hi1.1) (hτu.trans hi2.symm)
  rw [hWτ _ hrS, chD, max_eq_right (le_min hT0 hi1.1), min_eq_right hi1.2, heq]
  rfl


namespace WinHyp

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {𝓗 : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {q μ ρ : ℝ} {p : Prm} {cap : ℝ≥0} {a0 : Ω → ℝ} {w g β βt : ℝ≥0 → Ω → ℝ} {m : ℝ} {G : Set Ω}

/-- **A first zero of the gap is a first contact in the window clock.** -/
theorem contact_of_gap_zero (h : ChartInst.WinHyp 𝓗 P q μ ρ p cap a0 w g β βt m G) {ω : Ω}
    (hω : ω ∈ G) (hgap : GapOn (rp w ω) (rp g ω) (S2 p w G cap ω))
    (hsin : Real.sin (bb p.ε (y0 p w ω) (rp w ω) (rp g ω) 0) ≠ 0) {r : ℝ} (hr0 : 0 ≤ r)
    (hrS : r < S2 p w G cap ω) (hz : Real.sin (rp g ω r / 2) = 0)
    (hne : ∀ r' ∈ Ico 0 r, Real.sin (rp g ω r' / 2) ≠ 0) :
    (((up (a0 ω) p.ε (y0 p w ω) (rp w ω) r).toNNReal : ℝ≥0) : ℝ≥0∞) < τE p cap a0 w G ω ∧
      VE q ρ p cap a0 w g βt G (up (a0 ω) p.ε (y0 p w ω) (rp w ω) r).toNNReal ω =
        WE q ρ p cap a0 w g βt G (up (a0 ω) p.ε (y0 p w ω) (rp w ω) r).toNNReal ω ∧
      ∀ v < (up (a0 ω) p.ε (y0 p w ω) (rp w ω) r).toNNReal,
        VE q ρ p cap a0 w g βt G v ω ≠ WE q ρ p cap a0 w g βt G v ω := by
  have hcp := h.clockPath (βt := βt) hω hgap hsin
  have hw := continuous_rp h.hwc ω
  have hεπ : p.ε < π := by linarith [h.hε4, h.hε]
  have hA0 := h.a0_pos hω
  have hmono := up_strictMonoOn (y0 := y0 p w ω) hw h.hε hεπ hA0
  have hS0 : (0 : ℝ) ≤ S2 p w G cap ω := NNReal.coe_nonneg _
  have hu0 : 0 ≤ up (a0 ω) p.ε (y0 p w ω) (rp w ω) r := up_nonneg hw h.hε hεπ hA0 hr0
  have huS : up (a0 ω) p.ε (y0 p w ω) (rp w ω) r <
      up (a0 ω) p.ε (y0 p w ω) (rp w ω) (S2 p w G cap ω) := hmono hr0 hS0 hrS
  set v := (up (a0 ω) p.ε (y0 p w ω) (rp w ω) r).toNNReal with hv
  have hvr : (v : ℝ) = up (a0 ω) p.ε (y0 p w ω) (rp w ω) r := Real.coe_toNNReal _ hu0
  have hvS : (v : ℝ) ≤ ut p a0 w (S2 p w G cap ω) ω := by rw [hvr]; exact huS.le
  -- the inverse clock at a clock time below the exit
  have htau : ∀ v' : ℝ≥0, (v' : ℝ) ≤ ut p a0 w (S2 p w G cap ω) ω →
      up (a0 ω) p.ε (y0 p w ω) (rp w ω) (tauW q ρ p cap a0 w g βt G v' ω) = v' :=
    fun v' hv' => h.ut_tauW hω hv'
  have htv : (tauW q ρ p cap a0 w g βt G v ω : ℝ) = r :=
    hmono.injOn (NNReal.coe_nonneg _) hr0 ((htau v hvS).trans hvr)
  -- the gap formula
  have hdiff : ∀ r' : ℝ, 0 ≤ r' → r' ≤ S2 p w G cap ω →
      (Vh (a0 ω) p.ε (y0 p w ω) (rp w ω) (rp g ω) r' - Wh (a0 ω) p.ε (y0 p w ω) (rp w ω) r' = 0
        ↔ Real.sin (rp g ω r' / 2) = 0) := by
    intro r' h0 h1
    rw [hcp.Vh_sub_Wh_eq ⟨h0, h1⟩]
    have hY := hcp.inside r' ⟨h0, h1⟩
    have hYs : Real.sin (Yp p.ε (y0 p w ω) (rp w ω) r' / 2) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (by linarith [hY.1, h.hε]) (by linarith [hY.2, h.hε])).ne'
    have hD := mul_ne_zero (hcp.sin_ne ⟨h0, h1⟩) hYs
    rw [div_eq_zero_iff, or_iff_left hD, mul_eq_zero, or_iff_right (Ap_pos hA0 r').ne']
  refine ⟨?_, ?_, fun v' hv' => ?_⟩
  · rw [h.ae_mem_lt hω, ← ENNReal.ofReal_coe_nnreal, hvr]
    exact (ENNReal.ofReal_lt_ofReal_iff (hu0.trans_lt huS)).2 huS
  · have e := (hdiff r hr0 hrS.le).2 hz
    simp only [VE, WE]
    rw [htv]
    linarith
  · have hv'S : (v' : ℝ) ≤ ut p a0 w (S2 p w G cap ω) ω :=
      (NNReal.coe_le_coe.2 hv'.le).trans hvS
    set r' : ℝ := (tauW q ρ p cap a0 w g βt G v' ω : ℝ) with hr'
    have hr'0 : 0 ≤ r' := NNReal.coe_nonneg _
    have hr'r : r' < r := by
      by_contra hc
      have h1 : up (a0 ω) p.ε (y0 p w ω) (rp w ω) r ≤ up (a0 ω) p.ε (y0 p w ω) (rp w ω) r' :=
        hmono.le_iff_le hr0 hr'0 |>.2 (not_lt.1 hc)
      rw [htau v' hv'S, ← hvr] at h1
      exact absurd hv' (not_lt.2 (NNReal.coe_le_coe.1 h1))
    intro heq
    have e : Vh (a0 ω) p.ε (y0 p w ω) (rp w ω) (rp g ω) r' -
        Wh (a0 ω) p.ε (y0 p w ω) (rp w ω) r' = 0 := by
      have : VE q ρ p cap a0 w g βt G v' ω - WE q ρ p cap a0 w g βt G v' ω = 0 := by
        rw [heq, sub_self]
      simpa only [VE, WE] using this
    exact hne r' ⟨hr'0, hr'r⟩ ((hdiff r' hr'0 (hr'r.le.trans hrS.le)).1 e)

/-- **The canonical window traces with landing**, for one path: every window `T₀ < cap` with pole
clearance `4ε` has a canonical window trace, which is at `xr` at the first zero of the gap. -/
def LandW (p : Prm) (cap : ℝ≥0) (a0 : Ω → ℝ) (w g : ℝ≥0 → Ω → ℝ) (xr : ℝ) (ω : Ω) : Prop :=
  ∀ T0 : ℝ, 0 ≤ T0 → T0 < cap →
    (∀ r ∈ Icc 0 T0, Yp p.ε (y0 p w ω) (rp w ω) r ∈ Icc (4 * p.ε) (2 * π - 4 * p.ε)) →
    ∃ η' : ℝ → ℂ,
      IsLoewnerTraceLT (chD (a0 ω) p.ε (y0 p w ω) (rp w ω) T0)
        (up (a0 ω) p.ε (y0 p w ω) (rp w ω) T0) η' ∧
      ContinuousOn η' (Icc 0 (up (a0 ω) p.ε (y0 p w ω) (rp w ω) T0)) ∧
      ∀ r ∈ Icc 0 T0, Real.sin (rp g ω r / 2) = 0 →
        (∀ r' ∈ Ico 0 r, Real.sin (rp g ω r' / 2) ≠ 0) →
        η' (up (a0 ω) p.ε (y0 p w ω) (rp w ω) r) = xr

/-- **Landing in the window, real chart time, right word.** -/
theorem ae_landW_right (h : ChartInst.WinHyp 𝓗 P q μ ρ p cap a0 w g β βt m G)
    [IsProbabilityMeasure P] (hland : RightLanding q ρ) (hρ : -2 < ρ) (hPG : ∀ᵐ ω ∂P, ω ∈ G)
    (hcap : 0 < cap) (hy4 : ∀ ω ∈ G, y0 p w ω ∈ Icc (4 * p.ε) (2 * π - 4 * p.ε))
    (hgap : ∀ ω ∈ G, GapOn (rp w ω) (rp g ω) (S2 p w G cap ω))
    (hpos : ∀ ω ∈ G, 0 < Real.sin (bb p.ε (y0 p w ω) (rp w ω) (rp g ω) 0)) {xr : ℝ}
    (hxr : 0 < xr) (hx : ∀ ω ∈ G, Vh (a0 ω) p.ε (y0 p w ω) (rp w ω) (rp g ω) 0 = xr) :
    ∀ᵐ ω ∂P, ω ∈ G → LandW p cap a0 w g xr ω := by
  have hE := h.isSLEEvolutionUpTo_right hρ hPG hgap hpos hx
  have hF : IsOrderedForceWord (![] : Fin 0 → ℝ) ![xr] :=
    ⟨fun i => i.elim0, fun i => i.elim0, fun a b _ => by rw [Subsingleton.elim a b],
      fun i => by fin_cases i; simpa using hxr.le⟩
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
  have hTτ : ∀ᵐ ω ∂P, (T3 p cap a0 w G ω : ℝ≥0∞) < τE p cap a0 w G ω := by
    filter_upwards [hPG] with ω hω using h.T3_lt_τE hcap hy4 hω
  have htr := Sec7.SeedStop.ae_trace_of_complete_of_stop h.hq hE
    (isCompleteForceWord_of_ordered h.hq _ _ hF) (h.isStoppingTime_T3_aug hcap hy4)
    (h.T3_pos hcap hy4) hTτ hgood
  filter_upwards [htr, ae_land_right h hland hρ hPG hcap hy4 hgap hpos hxr hx]
    with ω hω hland hG T0 hT0 hTc hin
  obtain ⟨η, hη, -⟩ := hω
  have hεπ : p.ε < π := by linarith [h.hε4, h.hε]
  have hTS := h.lt_S2_of_inside hG hT0 hTc hin
  have hη' := hη
  rw [h.ae_mem_lt hG] at hη'
  obtain ⟨hL, hC⟩ := loewner_chD_eq (continuous_rp h.hwc ω) h.hε hεπ (h.a0_pos hG) hT0 hTS
    (τ := fun v => (tauW q ρ p cap a0 w g βt G v ω : ℝ))
    (fun v hv => ⟨NNReal.coe_nonneg _, h.ut_tauW hG hv⟩) (fun v _ => rfl) hη'
  refine ⟨fun s => η s.toNNReal, hL, hC, fun r hr hz hne => ?_⟩
  obtain ⟨h1, h2, h3⟩ := contact_of_gap_zero h hG (hgap ω hG) (hpos ω hG).ne' hr.1
    (hr.2.trans_lt hTS) hz hne
  exact hland _ h1 h2 h3 η hη

end WinHyp

/-- **Landing in the windows of one right word, under the original measure** (Girsanov removes the
pole drift, conditioning on the time-0 event fixes the word; `ChartFinB.ae_canonW_event`). -/
theorem ae_landW_event {Ω : Type} {mΩ : MeasurableSpace Ω} {𝓗 : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P] {q μ ρ : ℝ} {p : Prm} {cap : ℝ≥0}
    {w g β : ℝ≥0 → Ω → ℝ} {Gd : Set Ω} (hq : 0 < q) (hε : 0 < p.ε) (hε4 : 4 * p.ε ≤ π)
    (hρ : -2 < ρ) (hland : RightLanding q ρ) (hcap : 0 < cap) (hwm : StronglyAdapted 𝓗 w)
    (hwc : ∀ ω, Continuous (w · ω)) (hgm : StronglyAdapted 𝓗 g) (hgc : ∀ ω, Continuous (g · ω))
    (hβ : IsFilteredBrownianReal 𝓗 β P) (hβc : ∀ ω, Continuous (β · ω)) (hβ0 : ∀ ω, β 0 ω = 0)
    (hGd : MeasurableSet[𝓗 0] Gd)
    (hpath : ∀ ω ∈ Gd, GoodPath q μ ρ (rp w ω) (rp g ω) (rp β ω))
    (hgap : ∀ ω ∈ Gd, ∀ T : ℝ, 0 ≤ T → GapOn (rp w ω) (rp g ω) T)
    (m : ℕ) (side : Bool) {xv : ℝ} (hxv : 0 < xv)
    (hside : ∀ ω ∈ EvW p w g Gd m side xv, 0 < Real.sin ((y0 p w ω - g 0 ω) / 2)) :
    ∀ᵐ ω ∂P, ω ∈ EvW p w g Gd m side xv → WinHyp.LandW p cap (a0F p w g) w g xv ω := by
  have hεπ : p.ε < π := by linarith
  set E := EvW p w g Gd m side xv with hEdef
  have hE0 : MeasurableSet[𝓗 0] E := measurableSet_EvW hε hεπ hwm hgm hGd m side xv
  have hEm : MeasurableSet E := 𝓗.le 0 _ hE0
  obtain ⟨Q, hQ, βt, hβt, hβtc, hgir⟩ := ChartGirs.exists_girsanov hβ hβc
    (Y := Yt p w) (measurable_Yt hwm hwc hε hεπ) (continuous_Yt hwc hε hεπ)
    (continuous_thG (q := q) (μ := μ) (ρ := ρ) hε hεπ) (abs_thG_le hq hε hεπ) cap
  have : IsProbabilityMeasure Q := hQ.isProb
  by_cases hQE : Q E = 0
  · have hPE : P E = 0 := hQ.ac' hQE
    have : ∀ᵐ ω ∂P, ω ∉ E := measure_eq_zero_iff_ae_notMem.1 hPE
    filter_upwards [this] with ω hω h using absurd h hω
  refine hQ.ac'.ae_le (ae_of_cond hEm ?_)
  have : IsProbabilityMeasure (Q[|E]) := cond_isProbabilityMeasure hQE
  have hBc := AuditFix.Markov.isFilteredBrownianReal_cond hβt hE0 hQE
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hW : ChartInst.WinHyp 𝓗 (Q[|E]) q μ ρ p cap (a0F p w g) w g β βt ((m : ℝ) + 1) E :=
    { hq := hq, hε := hε, hε4 := hε4, hm := hm, hwm := hwm, hwc := hwc, hgm := hgm, hgc := hgc,
      ha := measurable_a0F hwm hgm, hB := hBc, hBc := hβtc
      hB0 := fun ω => by
        have := hgir ω 0 zero_le
        rw [this, hβ0]; simp
      hG := hE0
      good := fun ω hω =>
        { path := hpath ω hω.1
          gir := fun t ht => hgir ω t ht
          y0mem := by
            have := hω.2.1
            exact ⟨by linarith [this.1, hε], by linarith [this.2, hε]⟩
          a0mem := hω.2.2.1 } }
  have hPG : ∀ᵐ ω ∂Q[|E], ω ∈ E := ae_cond_mem hEm
  have hy4 : ∀ ω ∈ E, y0 p w ω ∈ Icc (4 * p.ε) (2 * π - 4 * p.ε) := fun ω hω => hω.2.1
  have hgap' : ∀ ω ∈ E, GapOn (rp w ω) (rp g ω) (S2 p w E cap ω) := fun ω hω =>
    hgap ω hω.1 _ (NNReal.coe_nonneg _)
  have hx : ∀ ω ∈ E, Vh (a0F p w g ω) p.ε (y0 p w ω) (rp w ω) (rp g ω) 0 = xv := fun ω hω => by
    rw [Vh_zero_eq hwc hε hεπ]; exact hω.2.2.2.2
  have hpos : ∀ ω ∈ E, 0 < Real.sin (bb p.ε (y0 p w ω) (rp w ω) (rp g ω) 0) := fun ω hω => by
    rw [bb_zero hwc hε hεπ]; exact hside ω hω
  exact WinHyp.ae_landW_right hW hland hρ hPG hcap hy4 hgap' hpos hxv hx

end IGBlueprint.Lib.N20_2
