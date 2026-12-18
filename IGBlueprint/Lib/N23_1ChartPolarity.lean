import IGBlueprint.Lib.N23_1LocalPolarity
import IGBlueprint.Lib.N23_1OneForceTrace
import IGBlueprint.Lib.N29_1InteriorChTrace

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal Real ENNReal

namespace IGBlueprint.Lib.ChartInst.WinHyp

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.GapPath IGBlueprint.Lib.WinDet
  IGBlueprint.Lib.ChartPath IGBlueprint.Lib.ChartProc IGBlueprint.Lib.ChartIto

/-- On a chordal capacity window, the trace is simple and its
positive-time real contacts advance strictly on the prescribed
force side beyond the initial force. -/
def ContactOrder (s : Side) (x : ℝ) (η : ℝ → ℂ) (T : ℝ) : Prop :=
  InjOn η (Icc 0 T) ∧ ∀ v ∈ Ioc 0 T, (η v).im = 0 →
    s.sign*x < s.sign*(η v).re ∧
    ∀ u ∈ Ico 0 v, (η u).im = 0 → s.sign*(η u).re < s.sign*(η v).re

variable {Ω : Type} {mΩ : MeasurableSpace Ω}
  {𝓗 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {q μ ρ : ℝ} {p : Prm} {cap : ℝ≥0}
  {a0 : Ω → ℝ} {w g β βt : ℝ≥0 → Ω → ℝ} {m : ℝ} {G : Set Ω}

variable (h : WinHyp 𝓗 P q μ ρ p cap a0 w g β βt m G)
include h

/-- The canonical chart reads the actual local generating trace on
every smaller cleared window, including its final capacity. -/
theorem canon_trace_of_trace {ω : Ω} (hω : ω ∈ G) {η : ℝ≥0 → ℂ}
    (hη : IsGeneratingTrace (fun t => WE q ρ p cap a0 w g βt G t ω) (τE p cap a0 w G ω) η)
    {T0 : ℝ} (hT0 : 0 ≤ T0) (hTc : T0 < cap)
    (hin : ∀ r ∈ Icc 0 T0, Yp p.ε (y0 p w ω) (rp w ω) r ∈ Icc (4 * p.ε) (2 * π - 4 * p.ε)) :
    IsLoewnerTraceLT (chD (a0 ω) p.ε (y0 p w ω) (rp w ω) T0)
        (up (a0 ω) p.ε (y0 p w ω) (rp w ω) T0) (fun v => η v.toNNReal) ∧
      ContinuousOn (fun v => η v.toNNReal) (Icc 0 (up (a0 ω) p.ε (y0 p w ω) (rp w ω) T0)) ∧
      ∀ v ∈ Icc 0 (up (a0 ω) p.ε (y0 p w ω) (rp w ω) T0),
        (v.toNNReal : ℝ≥0∞) < τE p cap a0 w G ω := by
  rw [h.ae_mem_lt hω] at hη ⊢
  have hTS := h.lt_S2_of_inside hω hT0 hTc hin
  have htrace := loewner_chD_direct (continuous_rp h.hwc ω) h.hε h.hεπ (h.a0_pos hω) hT0
    hTS (τ := fun v => (tauW q ρ p cap a0 w g βt G v ω : ℝ))
    (fun v hv => ⟨NNReal.coe_nonneg _, h.ut_tauW hω hv⟩) (fun v _ => rfl) hη
  refine ⟨htrace.1,htrace.2,fun v hv => ?_⟩
  have hmono := up_strictMonoOn (y0 := y0 p w ω) (continuous_rp h.hwc ω) h.hε h.hεπ (h.a0_pos hω)
  have hU := hmono (mem_Ici.2 hT0) (mem_Ici.2 (NNReal.coe_nonneg _)) hTS
  rw [← ENNReal.ofReal_coe_nnreal,Real.coe_toNNReal v hv.1]
  exact (ENNReal.ofReal_lt_ofReal_iff (by exact lt_of_le_of_lt hv.1 (hv.2.trans_lt hU))).2 (hv.2.trans_lt hU)

/-- An initially chosen nonseed point is avoided by the canonical
chordal trace on each smaller window. The endpoint is strictly before
the local evolution's horizon. -/
theorem canon_polar_of_trace {ω : Ω} (hω : ω ∈ G) {η : ℝ≥0 → ℂ} {y : ℝ}
    (hη : IsGeneratingTrace (fun t => WE q ρ p cap a0 w g βt G t ω) (τE p cap a0 w G ω) η)
    (hpol : ∀ t : ℝ≥0, (t : ℝ≥0∞) < τE p cap a0 w G ω → η t ≠ (y : ℂ))
    {T0 : ℝ} (hT0 : 0 ≤ T0) (hTc : T0 < cap)
    (hin : ∀ r ∈ Icc 0 T0, Yp p.ε (y0 p w ω) (rp w ω) r ∈ Icc (4 * p.ε) (2 * π - 4 * p.ε)) :
    ∃ σ : ℝ → ℂ,
      IsLoewnerTraceLT (chD (a0 ω) p.ε (y0 p w ω) (rp w ω) T0)
        (up (a0 ω) p.ε (y0 p w ω) (rp w ω) T0) σ ∧
      ContinuousOn σ (Icc 0 (up (a0 ω) p.ε (y0 p w ω) (rp w ω) T0)) ∧
      ∀ v ∈ Icc 0 (up (a0 ω) p.ε (y0 p w ω) (rp w ω) T0), σ v ≠ (y : ℂ) := by
  obtain ⟨htr,hc,hlt⟩ := h.canon_trace_of_trace hω hη hT0 hTc hin
  exact ⟨fun v => η v.toNNReal,htr,hc,fun v hv => hpol _ (hlt v hv)⟩

/-- Simplicity and the actual real-contact rule survive the canonical
clock change. -/
theorem canon_contact_of_trace {ω : Ω} (hω : ω ∈ G) {η : ℝ≥0 → ℂ}
    (hη : IsGeneratingTrace (fun t => WE q ρ p cap a0 w g βt G t ω) (τE p cap a0 w G ω) η)
    (hinj : InjOn η {t : ℝ≥0 | (t : ℝ≥0∞) < τE p cap a0 w G ω})
    (hrecord : ∀ t : ℝ≥0, 0 < t → (t : ℝ≥0∞) < τE p cap a0 w G ω → (η t).im = 0 →
      ∃ s : Side, (η t).re ∈ s.ray ∧ ∀ u : ℝ≥0, u < t → (η u).im = 0 →
        s.sign*(η u).re < s.sign*(η t).re)
    {s : Side} {x : ℝ} (hx : 0 ≤ s.sign*x)
    (hbank : ∀ t : ℝ≥0, (t : ℝ≥0∞) < τE p cap a0 w G ω → (η t).im = 0 →
      η t = 0 ∨ s.sign*x < s.sign*(η t).re)
    {T0 : ℝ} (hT0 : 0 ≤ T0) (hTc : T0 < cap)
    (hin : ∀ r ∈ Icc 0 T0, Yp p.ε (y0 p w ω) (rp w ω) r ∈ Icc (4*p.ε) (2*π-4*p.ε)) :
    ContactOrder s x (fun v => η v.toNNReal)
      (up (a0 ω) p.ε (y0 p w ω) (rp w ω) T0) := by
  obtain ⟨-, -, hlt⟩ := h.canon_trace_of_trace hω hη hT0 hTc hin
  refine ⟨?_,?_⟩
  · intro u hu v hv he
    have he' := hinj (hlt u hu) (hlt v hv) he
    have hreal := congrArg (fun t : ℝ≥0 => (t : ℝ)) he'
    rwa [Real.coe_toNNReal _ hu.1,Real.coe_toNNReal _ hv.1] at hreal
  · intro v hv him
    have hvI := Ioc_subset_Icc_self hv
    have hvL := hlt v hvI
    have hv0 : 0 < v.toNNReal := Real.toNNReal_pos.2 hv.1
    have h0L : (0 : ℝ≥0∞) < τE p cap a0 w G ω := bot_le.trans_lt hvL
    have hvne : η v.toNNReal ≠ 0 := fun he =>
      hv0.ne' (hinj hvL h0L (he.trans hη.1.symm))
    have hside := (hbank _ hvL him).resolve_left hvne
    obtain ⟨s',hsray,hrec⟩ := hrecord _ hv0 hvL him
    have hs' : s' = s := by
      cases s <;> cases s'
      all_goals try rfl
      all_goals
        simp [Side.ray,Side.sign,Side.select] at hside hx hsray
        linarith
    refine ⟨hside,fun u hu huim => ?_⟩
    subst s'
    exact hrec _ ((Real.toNNReal_lt_iff_lt_coe hu.1).2 (by
      rw [Real.coe_toNNReal v hv.1.le]; exact hu.2)) huim

/-- The initial filtration embeds in the initial filtration of the
chordal time change, so arbitrary initial observations can be transported. -/
theorem initial_measurable_tc {Y : Ω → ℝ} (hY : Measurable[𝓗 0] Y) :
    Measurable[Zhan.Retarget.timeChangeFilt 𝓗 h.isStoppingTime_invClk h.invClk_mono 0] Y := by
  apply hY.mono _ le_rfl
  exact (h.isStoppingTime_invClk 0).le_measurableSpace_of_const_le fun _ => bot_le

theorem ae_canon_polar_geometry_right [IsProbabilityMeasure P] (hq : flowing q) (hρ : -2 < ρ) (hPG : ∀ᵐ ω ∂P, ω ∈ G)
    (hcap : 0 < cap) (hy4 : ∀ ω ∈ G, y0 p w ω ∈ Icc (4 * p.ε) (2 * π - 4 * p.ε))
    (hgap : ∀ ω ∈ G, GapOn (rp w ω) (rp g ω) (S2 p w G cap ω))
    (hpos : ∀ ω ∈ G, 0 < Real.sin (bb p.ε (y0 p w ω) (rp w ω) (rp g ω) 0)) {xr : ℝ}
    (hxr : 0 ≤ xr) (hx : ∀ ω ∈ G, Vh (a0 ω) p.ε (y0 p w ω) (rp w ω) (rp g ω) 0 = xr)
    {Y : Ω → ℝ} (hY : Measurable[𝓗 0] Y) :
    ∀ᵐ ω ∂P, ω ∈ G → Y ω ≠ 0 → ∀ T0 : ℝ, 0 ≤ T0 → T0 < cap →
      (∀ r ∈ Icc 0 T0, Yp p.ε (y0 p w ω) (rp w ω) r ∈ Icc (4 * p.ε) (2 * π - 4 * p.ε)) →
      ∃ η' : ℝ → ℂ,
        IsLoewnerTraceLT (chD (a0 ω) p.ε (y0 p w ω) (rp w ω) T0)
          (up (a0 ω) p.ε (y0 p w ω) (rp w ω) T0) η' ∧
        ContinuousOn η' (Icc 0 (up (a0 ω) p.ε (y0 p w ω) (rp w ω) T0)) ∧
      ContactOrder .right xr η' (up (a0 ω) p.ε (y0 p w ω) (rp w ω) T0) ∧
      ∀ v ∈ Icc 0 (up (a0 ω) p.ε (y0 p w ω) (rp w ω) T0), η' v ≠ (Y ω : ℂ) := by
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
  have hp := N23_1.ae_local_initial_real_point_polar hq hw hE' hT (h.T3_pos hcap hy4) hTτ hgood'
    (h.initial_measurable_tc hY)
  have htr := Sec7.SeedStop.ae_trace_of_complete_of_stop h.hq hE
    (isCompleteForceWord_of_ordered h.hq _ _ hF) hT (h.T3_pos hcap hy4) hTτ hgood
  have hrec := N23_1.ae_local_trace_records hq hw hE' hT (h.T3_pos hcap hy4) hTτ hgood'
  have hbank := N23_1.ae_local_one_beyond hq hρ (s := .right) (x := xr) (by
    by_cases hz : xr = 0
    · exact mem_insert_iff.2 (Or.inl hz)
    · right
      change 0 < Side.right.sign*xr
      simp [Side.sign,Side.select]
      linarith [lt_of_le_of_ne hxr (Ne.symm hz)]) _ rfl hE' hT
    (h.T3_pos hcap hy4) hTτ hgood'
  filter_upwards [htr,hp,hrec,hbank] with ω htr hpol hrec hbank hω hy T0 hT0 hTc hin
  obtain ⟨η,hη,-⟩ := htr
  obtain ⟨htrace,hcont,hlt⟩ := h.canon_trace_of_trace hω hη hT0 hTc hin
  obtain ⟨hinj,hrecs⟩ := hrec η hη
  refine ⟨fun v => η v.toNNReal,htrace,hcont,?_ ,fun v hv => hpol hy η hη _ (hlt v hv)⟩
  exact h.canon_contact_of_trace hω hη hinj hrecs (by
    simp [Side.sign,Side.select]
    linarith [hxr]) (hbank η hη) hT0 hTc hin

theorem ae_canon_polar_right [IsProbabilityMeasure P] (hq : flowing q) (hρ : -2 < ρ) (hPG : ∀ᵐ ω ∂P, ω ∈ G)
    (hcap : 0 < cap) (hy4 : ∀ ω ∈ G, y0 p w ω ∈ Icc (4 * p.ε) (2 * π - 4 * p.ε))
    (hgap : ∀ ω ∈ G, GapOn (rp w ω) (rp g ω) (S2 p w G cap ω))
    (hpos : ∀ ω ∈ G, 0 < Real.sin (bb p.ε (y0 p w ω) (rp w ω) (rp g ω) 0)) {xr : ℝ}
    (hxr : 0 ≤ xr) (hx : ∀ ω ∈ G, Vh (a0 ω) p.ε (y0 p w ω) (rp w ω) (rp g ω) 0 = xr)
    {Y : Ω → ℝ} (hY : Measurable[𝓗 0] Y) :
    ∀ᵐ ω ∂P, ω ∈ G → Y ω ≠ 0 → ∀ T0 : ℝ, 0 ≤ T0 → T0 < cap →
      (∀ r ∈ Icc 0 T0, Yp p.ε (y0 p w ω) (rp w ω) r ∈ Icc (4 * p.ε) (2 * π - 4 * p.ε)) →
      ∃ η' : ℝ → ℂ,
        IsLoewnerTraceLT (chD (a0 ω) p.ε (y0 p w ω) (rp w ω) T0)
          (up (a0 ω) p.ε (y0 p w ω) (rp w ω) T0) η' ∧
        ContinuousOn η' (Icc 0 (up (a0 ω) p.ε (y0 p w ω) (rp w ω) T0)) ∧
      ∀ v ∈ Icc 0 (up (a0 ω) p.ε (y0 p w ω) (rp w ω) T0), η' v ≠ (Y ω : ℂ) := by
  filter_upwards [h.ae_canon_polar_geometry_right hq hρ hPG hcap hy4 hgap hpos hxr hx hY] with ω hgeom hω hy T0 hT0 hTc hin
  obtain ⟨η,hη,hηc,-,hp⟩ := hgeom hω hy T0 hT0 hTc hin
  exact ⟨η,hη,hηc,hp⟩


theorem ae_canon_polar_geometry_left [IsProbabilityMeasure P] (hq : flowing q) (hρ : -2 < ρ) (hPG : ∀ᵐ ω ∂P, ω ∈ G)
    (hcap : 0 < cap) (hy4 : ∀ ω ∈ G, y0 p w ω ∈ Icc (4 * p.ε) (2 * π - 4 * p.ε))
    (hgap : ∀ ω ∈ G, GapOn (rp w ω) (rp g ω) (S2 p w G cap ω))
    (hneg : ∀ ω ∈ G, Real.sin (bb p.ε (y0 p w ω) (rp w ω) (rp g ω) 0) < 0) {xl : ℝ}
    (hxl : xl ≤ 0) (hx : ∀ ω ∈ G, Vh (a0 ω) p.ε (y0 p w ω) (rp w ω) (rp g ω) 0 = xl)
    {Y : Ω → ℝ} (hY : Measurable[𝓗 0] Y) :
    ∀ᵐ ω ∂P, ω ∈ G → Y ω ≠ 0 → ∀ T0 : ℝ, 0 ≤ T0 → T0 < cap →
      (∀ r ∈ Icc 0 T0, Yp p.ε (y0 p w ω) (rp w ω) r ∈ Icc (4 * p.ε) (2 * π - 4 * p.ε)) →
      ∃ η' : ℝ → ℂ,
        IsLoewnerTraceLT (chD (a0 ω) p.ε (y0 p w ω) (rp w ω) T0)
          (up (a0 ω) p.ε (y0 p w ω) (rp w ω) T0) η' ∧
        ContinuousOn η' (Icc 0 (up (a0 ω) p.ε (y0 p w ω) (rp w ω) T0)) ∧
      ContactOrder .left xl η' (up (a0 ω) p.ε (y0 p w ω) (rp w ω) T0) ∧
      ∀ v ∈ Icc 0 (up (a0 ω) p.ε (y0 p w ω) (rp w ω) T0), η' v ≠ (Y ω : ℂ) := by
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
  have hp := N23_1.ae_local_initial_real_point_polar hq hw hE' hT (h.T3_pos hcap hy4) hTτ hgood'
    (h.initial_measurable_tc hY)
  have htr := Sec7.SeedStop.ae_trace_of_complete_of_stop h.hq hE
    (isCompleteForceWord_of_ordered h.hq _ _ hF) hT (h.T3_pos hcap hy4) hTτ hgood
  have hrec := N23_1.ae_local_trace_records hq hw hE' hT (h.T3_pos hcap hy4) hTτ hgood'
  have hbank := N23_1.ae_local_one_beyond hq hρ (s := .left) (x := xl) (by
    by_cases hz : xl = 0
    · exact mem_insert_iff.2 (Or.inl hz)
    · right
      change 0 < Side.left.sign*xl
      simp [Side.sign,Side.select]
      linarith [lt_of_le_of_ne hxl hz]) _ rfl hE' hT
    (h.T3_pos hcap hy4) hTτ hgood'
  filter_upwards [htr,hp,hrec,hbank] with ω htr hpol hrec hbank hω hy T0 hT0 hTc hin
  obtain ⟨η,hη,-⟩ := htr
  obtain ⟨htrace,hcont,hlt⟩ := h.canon_trace_of_trace hω hη hT0 hTc hin
  obtain ⟨hinj,hrecs⟩ := hrec η hη
  refine ⟨fun v => η v.toNNReal,htrace,hcont,?_ ,fun v hv => hpol hy η hη _ (hlt v hv)⟩
  exact h.canon_contact_of_trace hω hη hinj hrecs (by
    simp [Side.sign,Side.select]
    linarith [hxl]) (hbank η hη) hT0 hTc hin

theorem ae_canon_polar_left [IsProbabilityMeasure P] (hq : flowing q) (hρ : -2 < ρ) (hPG : ∀ᵐ ω ∂P, ω ∈ G)
    (hcap : 0 < cap) (hy4 : ∀ ω ∈ G, y0 p w ω ∈ Icc (4 * p.ε) (2 * π - 4 * p.ε))
    (hgap : ∀ ω ∈ G, GapOn (rp w ω) (rp g ω) (S2 p w G cap ω))
    (hneg : ∀ ω ∈ G, Real.sin (bb p.ε (y0 p w ω) (rp w ω) (rp g ω) 0) < 0) {xl : ℝ}
    (hxl : xl ≤ 0) (hx : ∀ ω ∈ G, Vh (a0 ω) p.ε (y0 p w ω) (rp w ω) (rp g ω) 0 = xl)
    {Y : Ω → ℝ} (hY : Measurable[𝓗 0] Y) :
    ∀ᵐ ω ∂P, ω ∈ G → Y ω ≠ 0 → ∀ T0 : ℝ, 0 ≤ T0 → T0 < cap →
      (∀ r ∈ Icc 0 T0, Yp p.ε (y0 p w ω) (rp w ω) r ∈ Icc (4 * p.ε) (2 * π - 4 * p.ε)) →
      ∃ η' : ℝ → ℂ,
        IsLoewnerTraceLT (chD (a0 ω) p.ε (y0 p w ω) (rp w ω) T0)
          (up (a0 ω) p.ε (y0 p w ω) (rp w ω) T0) η' ∧
        ContinuousOn η' (Icc 0 (up (a0 ω) p.ε (y0 p w ω) (rp w ω) T0)) ∧
      ∀ v ∈ Icc 0 (up (a0 ω) p.ε (y0 p w ω) (rp w ω) T0), η' v ≠ (Y ω : ℂ) := by
  filter_upwards [h.ae_canon_polar_geometry_left hq hρ hPG hcap hy4 hgap hneg hxl hx hY] with ω hgeom hω hy T0 hT0 hTc hin
  obtain ⟨η,hη,hηc,-,hp⟩ := hgeom hω hy T0 hT0 hTc hin
  exact ⟨η,hη,hηc,hp⟩


end IGBlueprint.Lib.ChartInst.WinHyp
