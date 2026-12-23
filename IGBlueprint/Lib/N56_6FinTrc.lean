import IGBlueprint.Lib.N56_6FinTrd

/-!
# Node 56.6: the lower dimension bound in the canonical chordal window

The argument of `N28_4FinDimA` with the lower bound; the force point is separated at the start.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal Real ENNReal

namespace IGBlueprint.Lib.ChartInst.WinHyp

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.GapPath IGBlueprint.Lib.WinDet
  IGBlueprint.Lib.ChartPath IGBlueprint.Lib.ChartProc IGBlueprint.Lib.ChartIto

variable {Ω : Type} {mΩ : MeasurableSpace Ω}
  {𝓗 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {q μ ρ : ℝ} {p : Prm} {cap : ℝ≥0}
  {a0 : Ω → ℝ} {w g β βt : ℝ≥0 → Ω → ℝ} {m : ℝ} {G : Set Ω}

variable (h : WinHyp 𝓗 P q μ ρ p cap a0 w g β βt m G)
include h

theorem ae_canon_ge_right [IsProbabilityMeasure P] (hq : flowing q) (hρ : -2 < ρ) (hPG : ∀ᵐ ω ∂P, ω ∈ G)
    (hcap : 0 < cap) (hy4 : ∀ ω ∈ G, y0 p w ω ∈ Icc (4 * p.ε) (2 * π - 4 * p.ε))
    (hgap : ∀ ω ∈ G, GapOn (rp w ω) (rp g ω) (S2 p w G cap ω))
    (hpos : ∀ ω ∈ G, 0 < Real.sin (bb p.ε (y0 p w ω) (rp w ω) (rp g ω) 0)) {xr : ℝ}
    (hxr : 0 < xr) (hx : ∀ ω ∈ G, Vh (a0 ω) p.ε (y0 p w ω) (rp w ω) (rp g ω) 0 = xr)
    :
    ∀ᵐ ω ∂P, ω ∈ G → ∀ T0 : ℝ, 0 < T0 → T0 < cap →
      (∀ r ∈ Icc 0 T0, Yp p.ε (y0 p w ω) (rp w ω) r ∈ Icc (4 * p.ε) (2 * π - 4 * p.ε)) →
      ∃ η' : ℝ → ℂ,
        IsLoewnerTraceLT (chD (a0 ω) p.ε (y0 p w ω) (rp w ω) T0)
          (up (a0 ω) p.ε (y0 p w ω) (rp w ω) T0) η' ∧
        ContinuousOn η' (Icc 0 (up (a0 ω) p.ε (y0 p w ω) (rp w ω) T0)) ∧
      ENNReal.ofReal (1+q/8) ≤ dimH ((η' '' Icc 0 (up (a0 ω) p.ε (y0 p w ω) (rp w ω) T0)) ∩ H) := by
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
  have hT := h.isStoppingTime_T3_aug hcap hy4
  have hTτ : ∀ᵐ ω ∂P, (T3 p cap a0 w G ω : ℝ≥0∞) < τE p cap a0 w G ω := by
    filter_upwards [hPG] with ω hω using h.T3_lt_τE hcap hy4 hω
  have hp := N56_6Fin.ae_local_dim_ge hq (fun i => i.elim0) (fun i => by fin_cases i; simpa using hxr.ne') hE hT (h.T3_pos hcap hy4) hTτ hgood
  have htr := Sec7.SeedStop.ae_trace_of_complete_of_stop h.hq hE
    (isCompleteForceWord_of_ordered h.hq _ _ hF) hT (h.T3_pos hcap hy4) hTτ hgood
  filter_upwards [htr,hp] with ω htr hdim hω T0 hT0 hTc hin
  obtain ⟨η,hη,-⟩ := htr
  obtain ⟨htrace,hcont,-⟩ := h.canon_trace_of_trace hω hη hT0.le hTc hin
  have hu : 0 < up (a0 ω) p.ε (y0 p w ω) (rp w ω) T0 := by
    have h1 := up_strictMonoOn (y0 := y0 p w ω) (continuous_rp h.hwc ω) h.hε h.hεπ (h.a0_pos hω) (mem_Ici.2 le_rfl) (mem_Ici.2 hT0.le) hT0
    rwa [up_zero] at h1
  refine ⟨fun v => η v.toNNReal,htrace,hcont,(hdim η hη _ (Real.toNNReal_pos.2 hu)).trans (dimH_mono (inter_subset_inter_left _ ?_))⟩
  rintro _ ⟨v,hv,rfl⟩
  exact ⟨v,⟨v.coe_nonneg,(Real.le_toNNReal_iff_coe_le hu.le).1 hv.2⟩,by simp only [Real.toNNReal_coe]⟩

theorem ae_canon_ge_left [IsProbabilityMeasure P] (hq : flowing q) (hρ : -2 < ρ) (hPG : ∀ᵐ ω ∂P, ω ∈ G)
    (hcap : 0 < cap) (hy4 : ∀ ω ∈ G, y0 p w ω ∈ Icc (4 * p.ε) (2 * π - 4 * p.ε))
    (hgap : ∀ ω ∈ G, GapOn (rp w ω) (rp g ω) (S2 p w G cap ω))
    (hneg : ∀ ω ∈ G, Real.sin (bb p.ε (y0 p w ω) (rp w ω) (rp g ω) 0) < 0) {xl : ℝ}
    (hxl : xl < 0) (hx : ∀ ω ∈ G, Vh (a0 ω) p.ε (y0 p w ω) (rp w ω) (rp g ω) 0 = xl)
    :
    ∀ᵐ ω ∂P, ω ∈ G → ∀ T0 : ℝ, 0 < T0 → T0 < cap →
      (∀ r ∈ Icc 0 T0, Yp p.ε (y0 p w ω) (rp w ω) r ∈ Icc (4 * p.ε) (2 * π - 4 * p.ε)) →
      ∃ η' : ℝ → ℂ,
        IsLoewnerTraceLT (chD (a0 ω) p.ε (y0 p w ω) (rp w ω) T0)
          (up (a0 ω) p.ε (y0 p w ω) (rp w ω) T0) η' ∧
        ContinuousOn η' (Icc 0 (up (a0 ω) p.ε (y0 p w ω) (rp w ω) T0)) ∧
      ENNReal.ofReal (1+q/8) ≤ dimH ((η' '' Icc 0 (up (a0 ω) p.ε (y0 p w ω) (rp w ω) T0)) ∩ H) := by
  have hE := h.isSLEEvolutionUpTo_left hρ hPG hgap hneg hx
  have hF : IsOrderedForceWord ![xl] (![] : Fin 0 → ℝ) :=
    ⟨fun a b _ => by rw [Subsingleton.elim a b], fun i => by fin_cases i; simpa using hxl.le,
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
  have hp := N56_6Fin.ae_local_dim_ge hq (fun i => by fin_cases i; simpa using hxl.ne) (fun i => i.elim0) hE hT (h.T3_pos hcap hy4) hTτ hgood
  have htr := Sec7.SeedStop.ae_trace_of_complete_of_stop h.hq hE
    (isCompleteForceWord_of_ordered h.hq _ _ hF) hT (h.T3_pos hcap hy4) hTτ hgood
  filter_upwards [htr,hp] with ω htr hdim hω T0 hT0 hTc hin
  obtain ⟨η,hη,-⟩ := htr
  obtain ⟨htrace,hcont,-⟩ := h.canon_trace_of_trace hω hη hT0.le hTc hin
  have hu : 0 < up (a0 ω) p.ε (y0 p w ω) (rp w ω) T0 := by
    have h1 := up_strictMonoOn (y0 := y0 p w ω) (continuous_rp h.hwc ω) h.hε h.hεπ (h.a0_pos hω) (mem_Ici.2 le_rfl) (mem_Ici.2 hT0.le) hT0
    rwa [up_zero] at h1
  refine ⟨fun v => η v.toNNReal,htrace,hcont,(hdim η hη _ (Real.toNNReal_pos.2 hu)).trans (dimH_mono (inter_subset_inter_left _ ?_))⟩
  rintro _ ⟨v,hv,rfl⟩
  exact ⟨v,⟨v.coe_nonneg,(Real.le_toNNReal_iff_coe_le hu.le).1 hv.2⟩,by simp only [Real.toNNReal_coe]⟩

end IGBlueprint.Lib.ChartInst.WinHyp

namespace IGBlueprint.Lib.ChartInst

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.GapPath IGBlueprint.Lib.WinDet
  IGBlueprint.Lib.ChartPath IGBlueprint.Lib.ChartProc

variable {Ω : Type} {mΩ : MeasurableSpace Ω}

/-- The canonical chordal window has a trace whose interior part has at least the full dimension. -/
def CanonWGe (q : ℝ) (p : Prm) (cap : ℝ≥0) (a0 : Ω → ℝ) (w : ℝ≥0 → Ω → ℝ) (ω : Ω) : Prop :=
  ∀ T0 : ℝ, 0 < T0 → T0 < cap →
    (∀ r ∈ Icc 0 T0, Yp p.ε (y0 p w ω) (rp w ω) r ∈ Icc (4 * p.ε) (2 * π - 4 * p.ε)) →
    ∃ η' : ℝ → ℂ,
      IsLoewnerTraceLT (chD (a0 ω) p.ε (y0 p w ω) (rp w ω) T0)
        (up (a0 ω) p.ε (y0 p w ω) (rp w ω) T0) η' ∧
      ContinuousOn η' (Icc 0 (up (a0 ω) p.ε (y0 p w ω) (rp w ω) T0)) ∧
      ENNReal.ofReal (1+q/8) ≤ dimH ((η' '' Icc 0 (up (a0 ω) p.ε (y0 p w ω) (rp w ω) T0)) ∩ H)

variable {𝓗 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P] {q μ ρ : ℝ} {p : Prm}
  {cap : ℝ≥0} {w g β : ℝ≥0 → Ω → ℝ} {Gd : Set Ω}

/-- Two fixed normalized force choices suffice for a separated force point. -/
theorem ae_canonW_of_events' (hε : 0 < p.ε) (hε4 : 4*p.ε ≤ π)
    (hgap : ∀ ω ∈ Gd, ∀ T : ℝ, 0 ≤ T → GapOn (rp w ω) (rp g ω) T)
    {R : Ω → Prop}
    (hev : ∀ (side : Bool) (xv : ℝ), (if side then 0 < xv else xv < 0) →
       ∀ᵐ ω ∂P, ∀ m : ℕ, ω ∈ EvW p w g Gd m side xv → R ω) :
    ∀ᵐ ω ∂P, ω ∈ Gd → y0 p w ω ∈ Icc (4*p.ε) (2*π-4*p.ε) →
      Real.sin ((y0 p w ω-g 0 ω)/2) ≠ 0 → g 0 ω ∈ Ioo 0 (2 * π) → R ω := by
  have hεπ : p.ε < π := by linarith
  filter_upwards [hev true 1 (by simp), hev (!true) (-1) (by simp)] with ω hR1 hL1 hω hy hb hgi
  have hg : g 0 ω ∈ Icc 0 (2 * π) := Ioo_subset_Icc_self hgi
  have hy' : y0 p w ω ∈ Icc p.ε (2 * π - p.ε) :=
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hv := vOf_eq hε hy' hg hb
  have hyI : y0 p w ω ∈ Ioo 0 (2 * π) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  obtain ⟨m, hm⟩ := exists_nat_mem_Icc (aOf_pos (g := g 0 ω) hyI)
  rcases lt_or_gt_of_ne hb with hneg | hpos
  · rw [if_pos hgi, if_neg (not_lt.2 hneg.le)] at hv
    exact hL1 m ⟨hω, hy, hm, by simpa using hneg, hv⟩
  · rw [if_pos hgi, if_pos hpos] at hv
    exact hR1 m ⟨hω, hy, hm, by simpa using hpos, hv⟩

theorem ae_canonW_ge (hq : flowing q) (hε : 0 < p.ε) (hε4 : 4 * p.ε ≤ π) (hρ : -2 < ρ)
    (hcap : 0 < cap) (hwm : StronglyAdapted 𝓗 w) (hwc : ∀ ω, Continuous (w · ω))
    (hgm : StronglyAdapted 𝓗 g) (hgc : ∀ ω, Continuous (g · ω))
    (hβ : IsFilteredBrownianReal 𝓗 β P) (hβc : ∀ ω, Continuous (β · ω)) (hβ0 : ∀ ω, β 0 ω = 0)
    (hGd : MeasurableSet[𝓗 0] Gd)
    (hpath : ∀ ω ∈ Gd, GoodPath q μ ρ (rp w ω) (rp g ω) (rp β ω))
    (hgap : ∀ ω ∈ Gd, ∀ T : ℝ, 0 ≤ T → GapOn (rp w ω) (rp g ω) T) :
    ∀ᵐ ω ∂P, ω ∈ Gd → y0 p w ω ∈ Icc (4 * p.ε) (2 * π - 4 * p.ε) →
      Real.sin ((y0 p w ω - g 0 ω) / 2) ≠ 0 → g 0 ω ∈ Ioo 0 (2 * π) → CanonWGe q p cap (a0F p w g) w ω := by
  have hεπ : p.ε < π := by linarith
  refine ae_canonW_of_events' hε hε4 hgap fun side xv hxv => ae_all_iff.2 fun m => ?_
  apply ae_canonW_transfer_event (R := CanonWGe q p cap (a0F p w g) w)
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
    exact hW.ae_canon_ge_left hq hρ hPG hcap hy4 hgap' hneg hxv hx
  · have hpos : ∀ ω ∈ E, 0 < Real.sin (bb p.ε (y0 p w ω) (rp w ω) (rp g ω) 0) := fun ω hω => by
      rw [bb_zero hwc hε hεπ]; simpa using hω.2.2.2.1
    simp only [ite_true] at hxv
    exact hW.ae_canon_ge_right hq hρ hPG hcap hy4 hgap' hpos hxv hx

end IGBlueprint.Lib.ChartInst
