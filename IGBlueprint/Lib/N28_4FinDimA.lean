import IGBlueprint.Lib.N23_1ChartEvent
import IGBlueprint.Lib.N4_7Dim

/-!
# Companion of node 28.4: the dimension bound in the chordal chart of a radial window

`ae_local_dim`: the bound of node 4.7 for a local chordal evolution. `ae_canon_dim_right/left` and
`ae_canonW_dim`: the bound for the canonical chordal window of a radial process with one force
point. The arguments are those of `N23_1LocalPolarity`, `N23_1ChartPolarity`, `N23_1ChartEvent`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal Real ENNReal

namespace IGBlueprint.Lib.N28_4Fin
open IGBlueprint

/-- The dimension bound for a local chordal evolution. -/
theorem ae_local_dim {Ω : Type} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {k : ℝ} {w : Word}
    {W B : ℝ≥0 → Ω → ℝ} {VL : Fin w.left.length → ℝ≥0 → Ω → ℝ}
    {VR : Fin w.right.length → ℝ≥0 → Ω → ℝ} {τ : Ω → ℝ≥0∞} (hk : flowing k)
    (hw : w.legal)
    (hE : Sec2.IsSLEEvolutionUpTo k w.xL w.xR w.ρL w.ρR P 𝓕 W VL VR B τ)
    {T : Ω → ℝ≥0} (hT : IsStoppingTime (usualAugmentation 𝓕 P) fun ω => (T ω : WithTop ℝ≥0))
    (hT0 : ∀ ω, 0 < T ω) (hTτ : ∀ᵐ ω ∂P, (T ω : ℝ≥0∞) < τ ω)
    (hgood : ∀ᵐ ω ∂P, Sec2.Assembly2.GoodWord w.ρL w.ρR (Sec2.Assembly2.contWord W VL VR T ω)) :
    ∀ᵐ ω ∂P, ∀ η : ℝ≥0 → ℂ, IsGeneratingTrace (fun t => W t ω) (τ ω) η →
      dimH (η '' {t | (t : ℝ≥0∞) < τ ω} ∩ H) ≤ ENNReal.ofReal (1 + k / 8) := by
  obtain ⟨B',gW,gL,gR,ζ,hG,hEq⟩ := Sec5.Aux22Strip.exists_integrated_of_stop hk.1 hE hT hT0 hTτ hgood
  have hdim := N4_7Dim.ae_dimH_le hk.1 (by linarith [hk.2]) hG
  have hgen := IsIntegratedSLEEvolution.ae_exists_isGeneratingTrace (hE := hG) hk.1 hw.1
  filter_upwards [hEq,hdim,hgen,hG.2.2.2.2] with ω he hdim hgen hpath
  intro η hη
  obtain ⟨-,η',hη',-⟩ := hgen
  have hl : τ ω ≤ ζ ω := he.2.1
  have hηg : IsGeneratingTrace (fun s => gW s ω) (τ ω) η :=
    Sec7.IsGeneratingTrace.congr_lt hη fun s hs => (he.2.2 s hs).1.symm
  have hη'g : IsGeneratingTrace (fun s => gW s ω) (τ ω) η' := hη'.mono_horizon hl
  have hc : ContinuousOn (fun s => gW s ω) {s | (s : ℝ≥0∞) < τ ω} :=
    hpath.2.2.2.1.mono fun _ hs => lt_of_lt_of_le hs hl
  refine (dimH_mono ?_).trans (hdim η' hη')
  rintro _ ⟨⟨t,ht,rfl⟩,hH⟩
  have heq : η t = η' t :=
    (hηg.trace_eq hc hpath.1 ht).symm.trans (hη'g.trace_eq hc hpath.1 ht)
  exact ⟨⟨t,le_trans (le_of_lt ht) hl,heq.symm⟩,hH⟩

end IGBlueprint.Lib.N28_4Fin

namespace IGBlueprint.Lib.ChartInst.WinHyp

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.GapPath IGBlueprint.Lib.WinDet
  IGBlueprint.Lib.ChartPath IGBlueprint.Lib.ChartProc IGBlueprint.Lib.ChartIto

variable {Ω : Type} {mΩ : MeasurableSpace Ω}
  {𝓗 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {q μ ρ : ℝ} {p : Prm} {cap : ℝ≥0}
  {a0 : Ω → ℝ} {w g β βt : ℝ≥0 → Ω → ℝ} {m : ℝ} {G : Set Ω}

variable (h : WinHyp 𝓗 P q μ ρ p cap a0 w g β βt m G)
include h

theorem ae_canon_dim_right [IsProbabilityMeasure P] (hq : flowing q) (hρ : -2 < ρ) (hPG : ∀ᵐ ω ∂P, ω ∈ G)
    (hcap : 0 < cap) (hy4 : ∀ ω ∈ G, y0 p w ω ∈ Icc (4 * p.ε) (2 * π - 4 * p.ε))
    (hgap : ∀ ω ∈ G, GapOn (rp w ω) (rp g ω) (S2 p w G cap ω))
    (hpos : ∀ ω ∈ G, 0 < Real.sin (bb p.ε (y0 p w ω) (rp w ω) (rp g ω) 0)) {xr : ℝ}
    (hxr : 0 ≤ xr) (hx : ∀ ω ∈ G, Vh (a0 ω) p.ε (y0 p w ω) (rp w ω) (rp g ω) 0 = xr)
    :
    ∀ᵐ ω ∂P, ω ∈ G → ∀ T0 : ℝ, 0 ≤ T0 → T0 < cap →
      (∀ r ∈ Icc 0 T0, Yp p.ε (y0 p w ω) (rp w ω) r ∈ Icc (4 * p.ε) (2 * π - 4 * p.ε)) →
      ∃ η' : ℝ → ℂ,
        IsLoewnerTraceLT (chD (a0 ω) p.ε (y0 p w ω) (rp w ω) T0)
          (up (a0 ω) p.ε (y0 p w ω) (rp w ω) T0) η' ∧
        ContinuousOn η' (Icc 0 (up (a0 ω) p.ε (y0 p w ω) (rp w ω) T0)) ∧
      dimH ((η' '' Icc 0 (up (a0 ω) p.ε (y0 p w ω) (rp w ω) T0)) ∩ H) ≤ ENNReal.ofReal (1+q/8) := by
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
  have hw : (Word.one .right xr ρ).legal := N23_1.legal_one_of_side (by
    by_cases hz : xr = 0
    · exact mem_insert_iff.2 (Or.inl hz)
    · right
      change 0 < 1 * xr
      linarith [lt_of_le_of_ne hxr (Ne.symm hz)]) hρ
  have hxlw : (Word.one .right xr ρ).xL = ![] := funext fun i => i.elim0
  have hxrw : (Word.one .right xr ρ).xR = ![xr] := by funext i; fin_cases i; rfl
  have hrlw : (Word.one .right xr ρ).ρL = ![] := funext fun i => i.elim0
  have hrrw : (Word.one .right xr ρ).ρR = ![ρ] := by funext i; fin_cases i; rfl
  have hE' : Sec2.IsSLEEvolutionUpTo q (Word.one .right xr ρ).xL (Word.one .right xr ρ).xR
      (Word.one .right xr ρ).ρL (Word.one .right xr ρ).ρR P
      (Zhan.Retarget.timeChangeFilt 𝓗 h.isStoppingTime_invClk h.invClk_mono)
      (WE q ρ p cap a0 w g βt G) ![] (fun _ => VE q ρ p cap a0 w g βt G)
      (BE q ρ p cap a0 w g βt G) (τE p cap a0 w G) := by
    simp only [hxlw,hxrw,hrlw,hrrw]
    exact hE
  have hgood' : ∀ᵐ ω ∂P, Sec2.Assembly2.GoodWord (Word.one .right xr ρ).ρL (Word.one .right xr ρ).ρR
      (Sec2.Assembly2.contWord (WE q ρ p cap a0 w g βt G) ![] (fun _ => VE q ρ p cap a0 w g βt G) (T3 p cap a0 w G) ω) := by
    simp only [hrlw,hrrw]
    exact hgood
  have hp := N28_4Fin.ae_local_dim hq hw hE' hT (h.T3_pos hcap hy4) hTτ hgood'
  have htr := Sec7.SeedStop.ae_trace_of_complete_of_stop h.hq hE
    (isCompleteForceWord_of_ordered h.hq _ _ hF) hT (h.T3_pos hcap hy4) hTτ hgood
  filter_upwards [htr,hp] with ω htr hdim hω T0 hT0 hTc hin
  obtain ⟨η,hη,-⟩ := htr
  obtain ⟨htrace,hcont,hlt⟩ := h.canon_trace_of_trace hω hη hT0 hTc hin
  refine ⟨fun v => η v.toNNReal,htrace,hcont,(dimH_mono ?_).trans (hdim η hη)⟩
  rintro _ ⟨⟨v,hv,rfl⟩,hH⟩
  exact ⟨⟨v.toNNReal,hlt v hv,rfl⟩,hH⟩

theorem ae_canon_dim_left [IsProbabilityMeasure P] (hq : flowing q) (hρ : -2 < ρ) (hPG : ∀ᵐ ω ∂P, ω ∈ G)
    (hcap : 0 < cap) (hy4 : ∀ ω ∈ G, y0 p w ω ∈ Icc (4 * p.ε) (2 * π - 4 * p.ε))
    (hgap : ∀ ω ∈ G, GapOn (rp w ω) (rp g ω) (S2 p w G cap ω))
    (hneg : ∀ ω ∈ G, Real.sin (bb p.ε (y0 p w ω) (rp w ω) (rp g ω) 0) < 0) {xl : ℝ}
    (hxl : xl ≤ 0) (hx : ∀ ω ∈ G, Vh (a0 ω) p.ε (y0 p w ω) (rp w ω) (rp g ω) 0 = xl)
    :
    ∀ᵐ ω ∂P, ω ∈ G → ∀ T0 : ℝ, 0 ≤ T0 → T0 < cap →
      (∀ r ∈ Icc 0 T0, Yp p.ε (y0 p w ω) (rp w ω) r ∈ Icc (4 * p.ε) (2 * π - 4 * p.ε)) →
      ∃ η' : ℝ → ℂ,
        IsLoewnerTraceLT (chD (a0 ω) p.ε (y0 p w ω) (rp w ω) T0)
          (up (a0 ω) p.ε (y0 p w ω) (rp w ω) T0) η' ∧
        ContinuousOn η' (Icc 0 (up (a0 ω) p.ε (y0 p w ω) (rp w ω) T0)) ∧
      dimH ((η' '' Icc 0 (up (a0 ω) p.ε (y0 p w ω) (rp w ω) T0)) ∩ H) ≤ ENNReal.ofReal (1+q/8) := by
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
  have hw : (Word.one .left xl ρ).legal := N23_1.legal_one_of_side (by
    by_cases hz : xl = 0
    · exact mem_insert_iff.2 (Or.inl hz)
    · right
      change 0 < -1 * xl
      linarith [lt_of_le_of_ne hxl hz]) hρ
  have hxlw : (Word.one .left xl ρ).xL = ![xl] := by funext i; fin_cases i; rfl
  have hxrw : (Word.one .left xl ρ).xR = ![] := funext fun i => i.elim0
  have hrlw : (Word.one .left xl ρ).ρL = ![ρ] := by funext i; fin_cases i; rfl
  have hrrw : (Word.one .left xl ρ).ρR = ![] := funext fun i => i.elim0
  have hE' : Sec2.IsSLEEvolutionUpTo q (Word.one .left xl ρ).xL (Word.one .left xl ρ).xR
      (Word.one .left xl ρ).ρL (Word.one .left xl ρ).ρR P
      (Zhan.Retarget.timeChangeFilt 𝓗 h.isStoppingTime_invClk h.invClk_mono)
      (WE q ρ p cap a0 w g βt G) (fun _ => VE q ρ p cap a0 w g βt G) ![]
      (BE q ρ p cap a0 w g βt G) (τE p cap a0 w G) := by
    simp only [hxlw,hxrw,hrlw,hrrw]
    exact hE
  have hgood' : ∀ᵐ ω ∂P, Sec2.Assembly2.GoodWord (Word.one .left xl ρ).ρL (Word.one .left xl ρ).ρR
      (Sec2.Assembly2.contWord (WE q ρ p cap a0 w g βt G) (fun _ => VE q ρ p cap a0 w g βt G) ![] (T3 p cap a0 w G) ω) := by
    simp only [hrlw,hrrw]
    exact hgood
  have hp := N28_4Fin.ae_local_dim hq hw hE' hT (h.T3_pos hcap hy4) hTτ hgood'
  have htr := Sec7.SeedStop.ae_trace_of_complete_of_stop h.hq hE
    (isCompleteForceWord_of_ordered h.hq _ _ hF) hT (h.T3_pos hcap hy4) hTτ hgood
  filter_upwards [htr,hp] with ω htr hdim hω T0 hT0 hTc hin
  obtain ⟨η,hη,-⟩ := htr
  obtain ⟨htrace,hcont,hlt⟩ := h.canon_trace_of_trace hω hη hT0 hTc hin
  refine ⟨fun v => η v.toNNReal,htrace,hcont,(dimH_mono ?_).trans (hdim η hη)⟩
  rintro _ ⟨⟨v,hv,rfl⟩,hH⟩
  exact ⟨⟨v.toNNReal,hlt v hv,rfl⟩,hH⟩

end IGBlueprint.Lib.ChartInst.WinHyp

namespace IGBlueprint.Lib.ChartInst

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.GapPath IGBlueprint.Lib.WinDet
  IGBlueprint.Lib.ChartPath IGBlueprint.Lib.ChartProc

variable {Ω : Type} {mΩ : MeasurableSpace Ω}

/-- The canonical chordal window has a trace whose interior part satisfies the bound. -/
def CanonWDim (q : ℝ) (p : Prm) (cap : ℝ≥0) (a0 : Ω → ℝ) (w : ℝ≥0 → Ω → ℝ) (ω : Ω) : Prop :=
  ∀ T0 : ℝ, 0 ≤ T0 → T0 < cap →
    (∀ r ∈ Icc 0 T0, Yp p.ε (y0 p w ω) (rp w ω) r ∈ Icc (4 * p.ε) (2 * π - 4 * p.ε)) →
    ∃ η' : ℝ → ℂ,
      IsLoewnerTraceLT (chD (a0 ω) p.ε (y0 p w ω) (rp w ω) T0)
        (up (a0 ω) p.ε (y0 p w ω) (rp w ω) T0) η' ∧
      ContinuousOn η' (Icc 0 (up (a0 ω) p.ε (y0 p w ω) (rp w ω) T0)) ∧
      dimH ((η' '' Icc 0 (up (a0 ω) p.ε (y0 p w ω) (rp w ω) T0)) ∩ H) ≤ ENNReal.ofReal (1+q/8)

variable {𝓗 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P] {q μ ρ : ℝ} {p : Prm}
  {cap : ℝ≥0} {w g β : ℝ≥0 → Ω → ℝ} {Gd : Set Ω}

theorem ae_canonW_dim (hq : flowing q) (hε : 0 < p.ε) (hε4 : 4 * p.ε ≤ π) (hρ : -2 < ρ)
    (hcap : 0 < cap) (hwm : StronglyAdapted 𝓗 w) (hwc : ∀ ω, Continuous (w · ω))
    (hgm : StronglyAdapted 𝓗 g) (hgc : ∀ ω, Continuous (g · ω))
    (hβ : IsFilteredBrownianReal 𝓗 β P) (hβc : ∀ ω, Continuous (β · ω)) (hβ0 : ∀ ω, β 0 ω = 0)
    (hGd : MeasurableSet[𝓗 0] Gd)
    (hpath : ∀ ω ∈ Gd, GoodPath q μ ρ (rp w ω) (rp g ω) (rp β ω))
    (hgap : ∀ ω ∈ Gd, ∀ T : ℝ, 0 ≤ T → GapOn (rp w ω) (rp g ω) T) :
    ∀ᵐ ω ∂P, ω ∈ Gd → y0 p w ω ∈ Icc (4 * p.ε) (2 * π - 4 * p.ε) →
      Real.sin ((y0 p w ω - g 0 ω) / 2) ≠ 0 → CanonWDim q p cap (a0F p w g) w ω := by
  have hεπ : p.ε < π := by linarith
  refine ae_canonW_of_events hε hε4 hgap fun side xv hxv => ae_all_iff.2 fun m => ?_
  apply ae_canonW_transfer_event (R := CanonWDim q p cap (a0F p w g) w)
    hq hε hε4 hρ hcap hwm hwc hgm hgc hβ hβc hβ0 hGd hpath hgap m side xv
  intro Q hQ βt hW hPG
  let E := EvW p w g Gd m side xv
  have hy4 : ∀ ω ∈ E, y0 p w ω ∈ Icc (4 * p.ε) (2 * π - 4 * p.ε) := fun ω hω => hω.2.1
  have hgap' : ∀ ω ∈ E, GapOn (rp w ω) (rp g ω) (S2 p w E cap ω) := fun ω hω =>
    hgap ω hω.1 _ (NNReal.coe_nonneg _)
  have hx : ∀ ω ∈ E, Vh (a0F p w g ω) p.ε (y0 p w ω) (rp w ω) (rp g ω) 0 = xv := fun ω hω => by
    rw [Vh_zero_eq hwc hε hεπ]; exact hω.2.2.2.2
  cases side
  · have hneg : ∀ ω ∈ E, Real.sin (bb p.ε (y0 p w ω) (rp w ω) (rp g ω) 0) < 0 := fun ω hω => by
      rw [bb_zero hwc hε hεπ]; simpa using hω.2.2.2.1
    simp only [Bool.false_eq_true, ite_false] at hxv
    exact hW.ae_canon_dim_left hq hρ hPG hcap hy4 hgap' hneg hxv hx
  · have hpos : ∀ ω ∈ E, 0 < Real.sin (bb p.ε (y0 p w ω) (rp w ω) (rp g ω) 0) := fun ω hω => by
      rw [bb_zero hwc hε hεπ]; simpa using hω.2.2.2.1
    simp only [ite_true] at hxv
    exact hW.ae_canon_dim_right hq hρ hPG hcap hy4 hgap' hpos hxv hx

end IGBlueprint.Lib.ChartInst
