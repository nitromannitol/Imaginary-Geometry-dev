import IGBlueprint.Lib.N29_1InteriorTrace

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal Real ENNReal

namespace IGBlueprint.Lib.ChartInst

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.GapPath IGBlueprint.Lib.WinDet
  IGBlueprint.Lib.ChartPath IGBlueprint.Lib.ChartProc IGBlueprint.Lib.ChartIto

/-- The exact time-change witness in the canonical window trace. -/
theorem loewner_chD_direct {A0 ε y0 : ℝ} {w : ℝ → ℝ} (hw : Continuous w) (hε : 0 < ε) (hεπ : ε < π)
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

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

namespace WinHyp

variable {𝓗 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {q μ ρ : ℝ} {p : Prm} {cap : ℝ≥0}
  {a0 : Ω → ℝ} {w g β βt : ℝ≥0 → Ω → ℝ} {m : ℝ} {G : Set Ω}

variable (h : WinHyp 𝓗 P q μ ρ p cap a0 w g β βt m G)
include h

/-- The canonical trace retains open-half-plane values on its smaller time window. -/
theorem canon_interior_of_trace {ω : Ω} (hω : ω ∈ G) {η : ℝ≥0 → ℂ}
    (hη : IsGeneratingTrace (fun t => WE q ρ p cap a0 w g βt G t ω) (τE p cap a0 w G ω) η)
    (hH : ∀ t : ℝ≥0, 0 < t → (t : ℝ≥0∞) ≤ τE p cap a0 w G ω → η t ∈ QuantumZipper.H)
    {T0 : ℝ} (hT0 : 0 ≤ T0) (hTc : T0 < cap)
    (hin : ∀ r ∈ Icc 0 T0, Yp p.ε (y0 p w ω) (rp w ω) r ∈ Icc (4 * p.ε) (2 * π - 4 * p.ε)) :
    ∃ η' : ℝ → ℂ,
      IsLoewnerTraceLT (chD (a0 ω) p.ε (y0 p w ω) (rp w ω) T0)
        (up (a0 ω) p.ε (y0 p w ω) (rp w ω) T0) η' ∧
      ContinuousOn η' (Icc 0 (up (a0 ω) p.ε (y0 p w ω) (rp w ω) T0)) ∧
      ∀ v ∈ Ioc 0 (up (a0 ω) p.ε (y0 p w ω) (rp w ω) T0), η' v ∈ QuantumZipper.H := by
  rw [h.ae_mem_lt hω] at hη hH
  have hTS := h.lt_S2_of_inside hω hT0 hTc hin
  have htrace := loewner_chD_direct (continuous_rp h.hwc ω) h.hε h.hεπ (h.a0_pos hω) hT0
    hTS (τ := fun v => (tauW q ρ p cap a0 w g βt G v ω : ℝ))
    (fun v hv => ⟨NNReal.coe_nonneg _, h.ut_tauW hω hv⟩) (fun v _ => rfl) hη
  refine ⟨fun v => η v.toNNReal, htrace.1, htrace.2, fun v hv => ?_⟩
  apply hH _ (Real.toNNReal_pos.2 hv.1)
  have hmono := up_strictMonoOn (y0 := y0 p w ω) (continuous_rp h.hwc ω) h.hε h.hεπ (h.a0_pos hω)
  have hU := hmono.monotoneOn (mem_Ici.2 hT0) (mem_Ici.2 (NNReal.coe_nonneg _)) hTS.le
  rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal v hv.1.le]
  exact ENNReal.ofReal_le_ofReal (hv.2.trans hU)

theorem ae_canon_interior_right [IsProbabilityMeasure P] (hρ : -2 < ρ) (hq4 : q ≤ 4)
    (hav : avoid q ≤ ρ) (hPG : ∀ᵐ ω ∂P, ω ∈ G)
    (hcap : 0 < cap) (hy4 : ∀ ω ∈ G, y0 p w ω ∈ Icc (4 * p.ε) (2 * π - 4 * p.ε))
    (hgap : ∀ ω ∈ G, GapOn (rp w ω) (rp g ω) (S2 p w G cap ω))
    (hpos : ∀ ω ∈ G, 0 < Real.sin (bb p.ε (y0 p w ω) (rp w ω) (rp g ω) 0)) {xr : ℝ}
    (hxr : 0 ≤ xr) (hx : ∀ ω ∈ G, Vh (a0 ω) p.ε (y0 p w ω) (rp w ω) (rp g ω) 0 = xr) :
    ∀ᵐ ω ∂P, ω ∈ G → ∀ T0 : ℝ, 0 ≤ T0 → T0 < cap →
      (∀ r ∈ Icc 0 T0, Yp p.ε (y0 p w ω) (rp w ω) r ∈ Icc (4 * p.ε) (2 * π - 4 * p.ε)) →
      ∃ η' : ℝ → ℂ,
        IsLoewnerTraceLT (chD (a0 ω) p.ε (y0 p w ω) (rp w ω) T0)
          (up (a0 ω) p.ε (y0 p w ω) (rp w ω) T0) η' ∧
        ContinuousOn η' (Icc 0 (up (a0 ω) p.ε (y0 p w ω) (rp w ω) T0)) ∧
        ∀ v ∈ Ioc 0 (up (a0 ω) p.ε (y0 p w ω) (rp w ω) T0), η' v ∈ QuantumZipper.H := by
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
  have hH := N29_1.ae_localTrace_mem_H h.hq hq4 hF (N29_1.admissible_one_right hav)
    hE hT (h.T3_pos hcap hy4) hTτ hgood
  filter_upwards [htr, hH] with ω hω hH hG T0 hT0 hTc hin
  obtain ⟨η, hη, -⟩ := hω
  exact h.canon_interior_of_trace hG hη (hH η hη) hT0 hTc hin

/-- **Canonical window traces of the window evolution, left word.** -/
theorem ae_canon_interior_left [IsProbabilityMeasure P] (hρ : -2 < ρ) (hq4 : q ≤ 4)
    (hav : avoid q ≤ ρ) (hPG : ∀ᵐ ω ∂P, ω ∈ G)
    (hcap : 0 < cap) (hy4 : ∀ ω ∈ G, y0 p w ω ∈ Icc (4 * p.ε) (2 * π - 4 * p.ε))
    (hgap : ∀ ω ∈ G, GapOn (rp w ω) (rp g ω) (S2 p w G cap ω))
    (hneg : ∀ ω ∈ G, Real.sin (bb p.ε (y0 p w ω) (rp w ω) (rp g ω) 0) < 0) {xl : ℝ}
    (hxl : xl ≤ 0) (hx : ∀ ω ∈ G, Vh (a0 ω) p.ε (y0 p w ω) (rp w ω) (rp g ω) 0 = xl) :
    ∀ᵐ ω ∂P, ω ∈ G → ∀ T0 : ℝ, 0 ≤ T0 → T0 < cap →
      (∀ r ∈ Icc 0 T0, Yp p.ε (y0 p w ω) (rp w ω) r ∈ Icc (4 * p.ε) (2 * π - 4 * p.ε)) →
      ∃ η' : ℝ → ℂ,
        IsLoewnerTraceLT (chD (a0 ω) p.ε (y0 p w ω) (rp w ω) T0)
          (up (a0 ω) p.ε (y0 p w ω) (rp w ω) T0) η' ∧
        ContinuousOn η' (Icc 0 (up (a0 ω) p.ε (y0 p w ω) (rp w ω) T0)) ∧
        ∀ v ∈ Ioc 0 (up (a0 ω) p.ε (y0 p w ω) (rp w ω) T0), η' v ∈ QuantumZipper.H := by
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
  have hH := N29_1.ae_localTrace_mem_H h.hq hq4 hF (N29_1.admissible_one_left hav)
    hE hT (h.T3_pos hcap hy4) hTτ hgood
  filter_upwards [htr, hH] with ω hω hH hG T0 hT0 hTc hin
  obtain ⟨η, hη, -⟩ := hω
  exact h.canon_interior_of_trace hG hη (hH η hη) hT0 hTc hin

end WinHyp
end IGBlueprint.Lib.ChartInst
