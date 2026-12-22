import IGBlueprint.Lib.N23_1ChartEvent
import IGBlueprint.Lib.N23_1LocalRecords
import IGBlueprint.Lib.N4_7Dim

/-!
# Chart traces of a radial window have no area

For `κ < 4` the local trace of a one-force evolution has no area in the upper half-plane (by the
dimension bound `1 + κ/8 < 2`). Through the window transfer this gives the same statement for the
canonical chordal charts of a radial path, collisions with the force point included.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N28_4

open IGBlueprint InteractingSLE

/-- A local one-force trace has no area in the upper half-plane. -/
theorem ae_local_trace_thin {Ω : Type} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {k : ℝ} {w : Word}
    {W B : ℝ≥0 → Ω → ℝ} {VL : Fin w.left.length → ℝ≥0 → Ω → ℝ}
    {VR : Fin w.right.length → ℝ≥0 → Ω → ℝ} {τ : Ω → ℝ≥0∞} (hk : flowing k) (hw : w.legal)
    (hE : Sec2.IsSLEEvolutionUpTo k w.xL w.xR w.ρL w.ρR P 𝓕 W VL VR B τ)
    {T : Ω → ℝ≥0} (hT : IsStoppingTime (usualAugmentation 𝓕 P) fun ω => (T ω : WithTop ℝ≥0))
    (hT0 : ∀ ω, 0 < T ω) (hTτ : ∀ᵐ ω ∂P, (T ω : ℝ≥0∞) < τ ω)
    (hgood : ∀ᵐ ω ∂P, Sec2.Assembly2.GoodWord w.ρL w.ρR (Sec2.Assembly2.contWord W VL VR T ω)) :
    ∀ᵐ ω ∂P, ∀ η : ℝ≥0 → ℂ, IsGeneratingTrace (fun t => W t ω) (τ ω) η →
      volume (η '' {t : ℝ≥0 | (t : ℝ≥0∞) < τ ω} ∩ QuantumZipper.H) = 0 := by
  obtain ⟨B',gW,gL,gR,ζ,hG,hEq⟩ := Sec5.Aux22Strip.exists_integrated_of_stop hk.1 hE hT hT0 hTτ hgood
  have hgen := IsIntegratedSLEEvolution.ae_exists_isGeneratingTrace (hE := hG) hk.1 hw.1
  have hk8 : k < 8 := lt_trans hk.2 (by norm_num)
  have hdim := N4_7Dim.ae_dimH_le hk.1 hk8 hG
  have hζ := Theorem14.GW0.ae_lifetime_eq_top_of_neg_two_lt hw.1 (N6_3.leftAdm hw) (N6_3.rightAdm hw) hG
  filter_upwards [hEq,hgen,hdim,hζ,hG.2.2.2.2] with ω he hgen hdim hζ hp
  intro η hη
  obtain ⟨-,η',hη',-⟩ := hgen
  have hl : τ ω ≤ ζ ω := he.2.1
  have hηg : IsGeneratingTrace (fun s => gW s ω) (τ ω) η :=
    Sec7.IsGeneratingTrace.congr_lt hη fun s hs => (he.2.2 s hs).1.symm
  have hη'g : IsGeneratingTrace (fun s => gW s ω) (τ ω) η' := hη'.mono_horizon hl
  have hc : Continuous (fun s => gW s ω) := continuousOn_univ.1
    (hp.2.2.2.1.mono fun s _ => by rw [hζ]; exact ENNReal.coe_lt_top)
  have hcτ : ContinuousOn (fun s => gW s ω) {s | (s : ℝ≥0∞) < τ ω} := hc.continuousOn
  have hηeq (t : ℝ≥0) (ht : (t : ℝ≥0∞) < τ ω) : η t = η' t :=
    (hηg.trace_eq hcτ hp.1 ht).symm.trans (hη'g.trace_eq hcτ hp.1 ht)
  refine InteractingSLE.volume_eq_zero_of_dimH_lt_two (lt_of_le_of_lt
    (le_trans (dimH_mono ?_) (hdim η' hη')) ?_)
  · rintro _ ⟨⟨t, ht, rfl⟩, hH⟩
    exact ⟨⟨t, ht.le.trans hl, (hηeq t ht).symm⟩, hH⟩
  · rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by linarith [hk.2])

end IGBlueprint.Lib.N28_4

namespace IGBlueprint.Lib.ChartInst

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.GapPath IGBlueprint.Lib.WinDet
  IGBlueprint.Lib.ChartPath IGBlueprint.Lib.ChartProc IGBlueprint.Lib.ChartIto

variable {Ω : Type} {mΩ : MeasurableSpace Ω}

/-- The canonical chordal window has an actual generating trace with no area in the half-plane. -/
def CanonWThin (p : Prm) (cap : ℝ≥0) (a0 : Ω → ℝ) (w : ℝ≥0 → Ω → ℝ) (ω : Ω) : Prop :=
  ∀ T0 : ℝ, 0 ≤ T0 → T0 < cap →
    (∀ r ∈ Icc 0 T0, Yp p.ε (y0 p w ω) (rp w ω) r ∈ Icc (4 * p.ε) (2 * π - 4 * p.ε)) →
    ∃ η' : ℝ → ℂ,
      IsLoewnerTraceLT (chD (a0 ω) p.ε (y0 p w ω) (rp w ω) T0)
        (up (a0 ω) p.ε (y0 p w ω) (rp w ω) T0) η' ∧
      ContinuousOn η' (Icc 0 (up (a0 ω) p.ε (y0 p w ω) (rp w ω) T0)) ∧
      volume (η' '' Icc 0 (up (a0 ω) p.ε (y0 p w ω) (rp w ω) T0) ∩ QuantumZipper.H) = 0

namespace WinHyp

variable {𝓗 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {q μ ρ : ℝ} {p : Prm} {cap : ℝ≥0}
  {a0 : Ω → ℝ} {w g β βt : ℝ≥0 → Ω → ℝ} {m : ℝ} {G : Set Ω}

variable (h : WinHyp 𝓗 P q μ ρ p cap a0 w g β βt m G)
include h

theorem ae_canon_thin_right [IsProbabilityMeasure P] (hq : flowing q) (hρ : -2 < ρ)
    (hPG : ∀ᵐ ω ∂P, ω ∈ G)
    (hcap : 0 < cap) (hy4 : ∀ ω ∈ G, y0 p w ω ∈ Icc (4 * p.ε) (2 * π - 4 * p.ε))
    (hgap : ∀ ω ∈ G, GapOn (rp w ω) (rp g ω) (S2 p w G cap ω))
    (hpos : ∀ ω ∈ G, 0 < Real.sin (bb p.ε (y0 p w ω) (rp w ω) (rp g ω) 0)) {xr : ℝ}
    (hxr : 0 ≤ xr) (hx : ∀ ω ∈ G, Vh (a0 ω) p.ε (y0 p w ω) (rp w ω) (rp g ω) 0 = xr) :
    ∀ᵐ ω ∂P, ω ∈ G → CanonWThin p cap a0 w ω := by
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
      (Sec2.Assembly2.contWord (WE q ρ p cap a0 w g βt G) ![] (fun _ => VE q ρ p cap a0 w g βt G)
        (T3 p cap a0 w G) ω) := by
    simp only [hrlw,hrrw]
    exact hgood
  have htr := Sec7.SeedStop.ae_trace_of_complete_of_stop h.hq hE
    (isCompleteForceWord_of_ordered h.hq _ _ hF) hT (h.T3_pos hcap hy4) hTτ hgood
  have hthin := IGBlueprint.Lib.N28_4.ae_local_trace_thin hq hw hE' hT (h.T3_pos hcap hy4) hTτ hgood'
  filter_upwards [htr,hthin] with ω htr hthin hω T0 hT0 hTc hin
  obtain ⟨η,hη,-⟩ := htr
  obtain ⟨htrace,hcont,hlt⟩ := h.canon_trace_of_trace hω hη hT0 hTc hin
  refine ⟨fun v => η v.toNNReal,htrace,hcont,measure_mono_null ?_ (hthin η hη)⟩
  rintro _ ⟨⟨v, hv, rfl⟩, hH⟩
  exact ⟨⟨v.toNNReal, hlt v hv, rfl⟩, hH⟩

theorem ae_canon_thin_left [IsProbabilityMeasure P] (hq : flowing q) (hρ : -2 < ρ)
    (hPG : ∀ᵐ ω ∂P, ω ∈ G)
    (hcap : 0 < cap) (hy4 : ∀ ω ∈ G, y0 p w ω ∈ Icc (4 * p.ε) (2 * π - 4 * p.ε))
    (hgap : ∀ ω ∈ G, GapOn (rp w ω) (rp g ω) (S2 p w G cap ω))
    (hneg : ∀ ω ∈ G, Real.sin (bb p.ε (y0 p w ω) (rp w ω) (rp g ω) 0) < 0) {xl : ℝ}
    (hxl : xl ≤ 0) (hx : ∀ ω ∈ G, Vh (a0 ω) p.ε (y0 p w ω) (rp w ω) (rp g ω) 0 = xl) :
    ∀ᵐ ω ∂P, ω ∈ G → CanonWThin p cap a0 w ω := by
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
      (Sec2.Assembly2.contWord (WE q ρ p cap a0 w g βt G) (fun _ => VE q ρ p cap a0 w g βt G) ![]
        (T3 p cap a0 w G) ω) := by
    simp only [hrlw,hrrw]
    exact hgood
  have htr := Sec7.SeedStop.ae_trace_of_complete_of_stop h.hq hE
    (isCompleteForceWord_of_ordered h.hq _ _ hF) hT (h.T3_pos hcap hy4) hTτ hgood
  have hthin := IGBlueprint.Lib.N28_4.ae_local_trace_thin hq hw hE' hT (h.T3_pos hcap hy4) hTτ hgood'
  filter_upwards [htr,hthin] with ω htr hthin hω T0 hT0 hTc hin
  obtain ⟨η,hη,-⟩ := htr
  obtain ⟨htrace,hcont,hlt⟩ := h.canon_trace_of_trace hω hη hT0 hTc hin
  refine ⟨fun v => η v.toNNReal,htrace,hcont,measure_mono_null ?_ (hthin η hη)⟩
  rintro _ ⟨⟨v, hv, rfl⟩, hH⟩
  exact ⟨⟨v.toNNReal, hlt v hv, rfl⟩, hH⟩

end WinHyp

section Win

variable {𝓗 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P] {q μ ρ : ℝ} {p : Prm}
  {cap : ℝ≥0} {w g β : ℝ≥0 → Ω → ℝ} {Gd : Set Ω}

/-- **Canonical window traces have no area**, almost surely, on the good event, for a pole with
clearance `4ε` at time 0 that is not the force point. -/
theorem ae_canonW_thin (hq : flowing q) (hε : 0 < p.ε) (hε4 : 4 * p.ε ≤ π) (hρ : -2 < ρ)
    (hcap : 0 < cap) (hwm : StronglyAdapted 𝓗 w) (hwc : ∀ ω, Continuous (w · ω))
    (hgm : StronglyAdapted 𝓗 g) (hgc : ∀ ω, Continuous (g · ω))
    (hβ : IsFilteredBrownianReal 𝓗 β P) (hβc : ∀ ω, Continuous (β · ω)) (hβ0 : ∀ ω, β 0 ω = 0)
    (hGd : MeasurableSet[𝓗 0] Gd)
    (hpath : ∀ ω ∈ Gd, GoodPath q μ ρ (rp w ω) (rp g ω) (rp β ω))
    (hgap : ∀ ω ∈ Gd, ∀ T : ℝ, 0 ≤ T → GapOn (rp w ω) (rp g ω) T) :
    ∀ᵐ ω ∂P, ω ∈ Gd → y0 p w ω ∈ Icc (4 * p.ε) (2 * π - 4 * p.ε) →
      Real.sin ((y0 p w ω - g 0 ω) / 2) ≠ 0 → CanonWThin p cap (a0F p w g) w ω := by
  have hεπ : p.ε < π := by linarith
  have hev : ∀ (side : Bool) (xv : ℝ), (if side then 0 ≤ xv else xv ≤ 0) →
      ∀ᵐ ω ∂P, ∀ m : ℕ, ω ∈ EvW p w g Gd m side xv → CanonWThin p cap (a0F p w g) w ω := by
    intro side xv hxv
    refine ae_all_iff.2 fun m : ℕ => ?_
    apply ae_canonW_transfer_event (R := CanonWThin p cap (a0F p w g) w)
      (μ := μ) hq hε hε4 hρ hcap hwm hwc hgm hgc hβ hβc hβ0 hGd hpath hgap m side xv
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
      simp only [Bool.false_eq_true, if_false] at hxv
      exact hW.ae_canon_thin_left hq hρ hPG hcap hy4 hgap' hneg hxv hx
    · have hpos : ∀ ω ∈ E, 0 < Real.sin (bb p.ε (y0 p w ω) (rp w ω) (rp g ω) 0) := fun ω hω => by
        rw [bb_zero hwc hε hεπ]; simpa using hω.2.2.2.1
      simp only [if_true] at hxv
      exact hW.ae_canon_thin_right hq hρ hPG hcap hy4 hgap' hpos hxv hx
  exact ae_canonW_of_events hε hε4 hgap hev

end Win

end IGBlueprint.Lib.ChartInst
