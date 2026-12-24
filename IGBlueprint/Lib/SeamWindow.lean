/-
Hölder arcs for the canonical chordal windows of radial `SLE_q(ρ)`, away from collisions.
-/
import IGBlueprint.Lib.SeamChordForceLeft
import IGBlueprint.Lib.N23_1ChartEvent

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.ChartInst

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.GapPath IGBlueprint.Lib.WinDet
  IGBlueprint.Lib.ChartPath IGBlueprint.Lib.ChartProc IGBlueprint.SeamCharts

variable {Ω : Type} {mΩ : MeasurableSpace Ω}

/-- **The Hölder arcs of a canonical chordal window.** On each window with cleared pole on which
the force point does not meet the driver, the chordal trace up to the end of the window has
Hölder arcs. -/
def CanonWHolder (p : Prm) (a0 : Ω → ℝ) (w g : ℝ≥0 → Ω → ℝ) (ω : Ω) : Prop :=
  ∀ T0 : ℝ, 0 ≤ T0 → T0 < 1 →
    (∀ r ∈ Icc 0 T0, Yp p.ε (y0 p w ω) (rp w ω) r ∈ Icc (4*p.ε) (2*π-4*p.ε)) →
    (∀ r ∈ Icc 0 T0, g r.toNNReal ω ∈ Ioo 0 (2*π)) →
    ∃ η : ℝ → ℂ,
      IsLoewnerTraceLT (chD (a0 ω) p.ε (y0 p w ω) (rp w ω) T0)
        (up (a0 ω) p.ε (y0 p w ω) (rp w ω) T0) η ∧
      ContinuousOn η (Icc 0 (up (a0 ω) p.ε (y0 p w ω) (rp w ω) T0)) ∧
      ∀ a : ℝ, 0 < a → HolderArc (η '' Icc a (up (a0 ω) p.ε (y0 p w ω) (rp w ω) T0))

section Win

variable {𝓗 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P] {q μ ρ : ℝ} {p : Prm}
  {a0 : Ω → ℝ} {w g β βt : ℝ≥0 → Ω → ℝ} {m : ℝ} {G : Set Ω} {Gd : Set Ω}

/-- One path: from the generating trace of the window evolution and the Hölder arcs of its trace. -/
theorem canonWHolder_of (h : WinHyp 𝓗 P q μ ρ p 2 a0 w g β βt m G) {ω : Ω} (hω : ω ∈ G)
    (hy4 : ∀ ω ∈ G, y0 p w ω ∈ Icc (4 * p.ε) (2 * π - 4 * p.ε))
    (hgap : GapOn (rp w ω) (rp g ω) (S2 p w G 2 ω))
    (hsin : Real.sin (bb p.ε (y0 p w ω) (rp w ω) (rp g ω) 0) ≠ 0) {η : ℝ≥0 → ℂ}
    (hη : IsGeneratingTrace (fun t => WE q ρ p 2 a0 w g βt G t ω) (τE p 2 a0 w G ω) η)
    (harc : ∀ W' : ℝ → ℝ, Continuous W' → W' 0 = 0 → ∀ a b : ℝ, 0 < a →
      b ≤ T3 p 2 a0 w G ω → EqOn W' (fun s => WE q ρ p 2 a0 w g βt G s.toNNReal ω) (Icc 0 b) →
      (∀ s ∈ Icc 0 b, WE q ρ p 2 a0 w g βt G s.toNNReal ω ≠ VE q ρ p 2 a0 w g βt G s.toNNReal ω) →
      HolderArc (QuantumZipper.trace W' '' Icc a b)) :
    CanonWHolder p a0 w g ω := by
  intro T0 hT0 hT1 hin hgI
  have h2 : (0 : ℝ≥0) < 2 := by norm_num
  have hTc : T0 < ((2 : ℝ≥0) : ℝ) := by push_cast; linarith
  obtain ⟨htr, hcont, -⟩ := h.canon_trace_of_trace hω hη hT0 hTc hin
  refine ⟨fun v => η v.toNNReal, htr, hcont, fun a ha => ?_⟩
  have hcp := h.clockPath (βt := βt) hω hgap hsin
  have hmono := up_strictMonoOn (y0 := y0 p w ω) (continuous_rp h.hwc ω) h.hε h.hεπ (h.a0_pos hω)
  set b := up (a0 ω) p.ε (y0 p w ω) (rp w ω) T0 with hbdef
  set c : ℝ := ut p a0 w (S2 p w G 2 ω) ω with hcdef
  have hT0S3 : T0 < S3 p w G 2 ω := by
    have hT0' : T0.toNNReal < (2 : ℝ≥0) / 2 := by
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hT0]; push_cast; linarith
    have hS := lt_Sx (G := G) (ℓ := 3 * p.ε) h.hwc h.hε h.hεπ hω hT0' fun t ht => by
      have ht' : (t : ℝ) ≤ T0 := by
        have := NNReal.coe_le_coe.2 ht
        rwa [Real.coe_toNNReal _ hT0] at this
      have hY := hin t ⟨t.coe_nonneg, ht'⟩
      rw [Yt_eq_Yp]
      have := h.hε
      exact ⟨by linarith [hY.1], by linarith [hY.2]⟩
    have := NNReal.coe_lt_coe.2 hS
    rwa [Real.coe_toNNReal _ hT0] at this
  have hbT3 : b ≤ T3 p 2 a0 w G ω := by
    rw [h.T3_coe h2 hy4 hω]
    exact (hmono (mem_Ici.2 hT0) (mem_Ici.2 (NNReal.coe_nonneg _)) hT0S3).le
  have hbc : b < c := lt_of_le_of_lt (by rw [h.T3_coe h2 hy4 hω] at hbT3; exact hbT3)
    (h.ut_S3_lt h2 hy4 hω)
  have hb0 : 0 ≤ b := by
    rcases hT0.eq_or_lt with h0 | h0
    · rw [hbdef, ← h0, up_zero]
    · have := hmono (mem_Ici.2 le_rfl) (mem_Ici.2 hT0) h0
      rw [up_zero] at this
      exact this.le
  have hc0 : 0 ≤ c := hb0.trans hbc.le
  set W' : ℝ → ℝ := fun s => WE q ρ p 2 a0 w g βt G (min s c).toNNReal ω with hW'def
  have hmin : ∀ s : ℝ, (((min s c).toNNReal : ℝ≥0) : ℝ) ≤ c := fun s => by
    rw [Real.coe_toNNReal']; exact max_le (min_le_right _ _) hc0
  have hW'c : Continuous W' := by
    refine (hcp.continuousOn_Wh).comp_continuous
      (f := fun s : ℝ => (tauW q ρ p 2 a0 w g βt G (min s c).toNNReal ω : ℝ)) ?_ fun s => ?_
    · exact continuous_subtype_val.comp ((h.continuous_tauW ω).comp
        (continuous_real_toNNReal.comp (continuous_id.min continuous_const)))
    · exact ⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.2 (h.tauW_le_S2 hω (hmin s))⟩
  have hEq : ∀ s ∈ Icc (0 : ℝ) c, W' s = WE q ρ p 2 a0 w g βt G s.toNNReal ω := fun s hs => by
    simp only [hW'def, min_eq_left hs.2]
  have hW'0 : W' 0 = 0 := by
    rw [hEq 0 ⟨le_rfl, hc0⟩]
    have h0 : (tauW q ρ p 2 a0 w g βt G (0 : ℝ).toNNReal ω : ℝ) = 0 := hcp.tau_zero
    simp only [WE, h0]
    exact Wh_zero
  have hcoll : ∀ s ∈ Icc 0 b, WE q ρ p 2 a0 w g βt G s.toNNReal ω
      ≠ VE q ρ p 2 a0 w g βt G s.toNNReal ω := by
    intro s hs
    have hsc : ((s.toNNReal : ℝ≥0) : ℝ) = s := Real.coe_toNNReal _ hs.1
    have hsc' : ((s.toNNReal : ℝ≥0) : ℝ) ≤ c := by rw [hsc]; exact hs.2.trans hbc.le
    set r := tauW q ρ p 2 a0 w g βt G s.toNNReal ω with hr
    have hrS : r ≤ S2 p w G 2 ω := h.tauW_le_S2 hω hsc'
    have hur : up (a0 ω) p.ε (y0 p w ω) (rp w ω) r = s := (h.ut_tauW hω hsc').trans hsc
    have hrT : (r : ℝ) ≤ T0 := by
      refine le_of_not_gt fun hlt => ?_
      have := hmono (mem_Ici.2 hT0) (mem_Ici.2 r.coe_nonneg) hlt
      rw [hur, ← hbdef] at this
      exact not_le_of_gt this hs.2
    have hrI : (r : ℝ) ∈ Icc (0 : ℝ) (S2 p w G 2 ω) := ⟨r.coe_nonneg, NNReal.coe_le_coe.2 hrS⟩
    have hd := hcp.Vh_sub_Wh_eq hrI
    have hg : rp g ω r ∈ Ioo 0 (2 * π) := hgI r ⟨r.coe_nonneg, hrT⟩
    have hsg : 0 < Real.sin (rp g ω r / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hg.1]) (by linarith [hg.2])
    have hsY := sin_pos_of_mem h.hε (hcp.inside r hrI)
    have hsb := hcp.sin_ne hrI
    have hA := Ap_pos (ε := p.ε) (y0 := y0 p w ω) (w := rp w ω) (h.a0_pos hω) (r : ℝ)
    have hne : Vh (a0 ω) p.ε (y0 p w ω) (rp w ω) (rp g ω) r
        - Wh (a0 ω) p.ε (y0 p w ω) (rp w ω) r ≠ 0 := by
      rw [hd]
      exact div_ne_zero (mul_ne_zero hA.ne' hsg.ne') (mul_ne_zero hsb hsY.ne')
    intro he
    exact hne (sub_eq_zero.2 he.symm)
  have hA := harc W' hW'c hW'0 a b ha hbT3 (fun s hs => hEq s ⟨hs.1, hs.2.trans hbc.le⟩) hcoll
  have himg : QuantumZipper.trace W' '' Icc a b = (fun v => η v.toNNReal) '' Icc a b := by
    refine image_congr fun s hs => ?_
    have hs0 : 0 ≤ s := ha.le.trans hs.1
    have hτ : τE p 2 a0 w G ω = ENNReal.ofReal c := h.ae_mem_lt hω
    have hη' : IsGeneratingTrace (fun t : ℝ≥0 => W' t) (τE p 2 a0 w G ω) η := by
      refine Sec7.IsGeneratingTrace.congr_lt hη fun t ht => ?_
      rw [hτ, ← ENNReal.ofReal_coe_nnreal] at ht
      have htc : (t : ℝ) ≤ c := ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg t.coe_nonneg).1 ht).le
      rw [hEq _ ⟨t.coe_nonneg, htc⟩, Real.toNNReal_coe]
    have hfun : (fun x : ℝ => W' (x.toNNReal : ℝ)) = W' := by
      funext x
      rcases le_total 0 x with hx | hx
      · rw [Real.coe_toNNReal _ hx]
      · have hx0 : (min x c).toNNReal = 0 := Real.toNNReal_of_nonpos ((min_le_left _ _).trans hx)
        simp only [hW'def, Real.toNNReal_of_nonpos hx, NNReal.coe_zero, min_eq_left hc0,
          Real.toNNReal_zero, hx0]
    have ht : ((s.toNNReal : ℝ≥0) : ℝ≥0∞) < τE p 2 a0 w G ω := by
      rw [hτ, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ hs0]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs0).2 (hs.2.trans_lt hbc)
    have htr' := hη'.trace_eq (hW'c.comp NNReal.continuous_coe).continuousOn
      (by simpa using hW'0) ht
    rwa [hfun, Real.coe_toNNReal _ hs0] at htr'
  rwa [himg] at hA

/-- The window statement on one initial event. -/
theorem ae_canonW_holder_event (hq : flowing q) (hε : 0 < p.ε) (hε4 : 4 * p.ε ≤ π) (hρ : -2 < ρ)
    (hwm : StronglyAdapted 𝓗 w) (hwc : ∀ ω, Continuous (w · ω))
    (hgm : StronglyAdapted 𝓗 g) (hgc : ∀ ω, Continuous (g · ω))
    (hβ : IsFilteredBrownianReal 𝓗 β P) (hβc : ∀ ω, Continuous (β · ω)) (hβ0 : ∀ ω, β 0 ω = 0)
    (hGd : MeasurableSet[𝓗 0] Gd)
    (hpath : ∀ ω ∈ Gd, GoodPath q μ ρ (rp w ω) (rp g ω) (rp β ω))
    (hgap : ∀ ω ∈ Gd, ∀ T : ℝ, 0 ≤ T → GapOn (rp w ω) (rp g ω) T)
    (m : ℕ) (side : Bool) (xv : ℝ) (hxv : if side then 0 ≤ xv else xv ≤ 0) :
    ∀ᵐ ω ∂P, ω ∈ EvW p w g Gd m side xv → CanonWHolder p (a0F p w g) w g ω := by
  have hεπ : p.ε < π := by linarith
  have h2 : (0 : ℝ≥0) < 2 := by norm_num
  apply ae_canonW_transfer_event (R := CanonWHolder p (a0F p w g) w g) (cap := 2)
    hq hε hε4 hρ h2 hwm hwc hgm hgc hβ hβc hβ0 hGd hpath hgap m side xv
  intro Q hQ βt hW hPG
  let E := EvW p w g Gd m side xv
  have hy4 : ∀ ω ∈ E, y0 p w ω ∈ Icc (4 * p.ε) (2 * π - 4 * p.ε) := fun ω hω => hω.2.1
  have hgap' : ∀ ω ∈ E, GapOn (rp w ω) (rp g ω) (S2 p w E 2 ω) := fun ω hω =>
    hgap ω hω.1 _ (NNReal.coe_nonneg _)
  have hx : ∀ ω ∈ E, Vh (a0F p w g ω) p.ε (y0 p w ω) (rp w ω) (rp g ω) 0 = xv := fun ω hω => by
    rw [Vh_zero_eq hwc hε hεπ]; exact hω.2.2.2.2
  have hT := hW.isStoppingTime_T3_aug h2 hy4
  have hTτ : ∀ᵐ ω ∂Q, (T3 p 2 (a0F p w g) w E ω : ℝ≥0∞) < τE p 2 (a0F p w g) w E ω := by
    filter_upwards [hPG] with ω hω using hW.T3_lt_τE h2 hy4 hω
  cases side
  · have hneg : ∀ ω ∈ E, Real.sin (bb p.ε (y0 p w ω) (rp w ω) (rp g ω) 0) < 0 := fun ω hω => by
      rw [bb_zero hwc hε hεπ]; simpa using hω.2.2.2.1
    simp only [Bool.false_eq_true, ite_false] at hxv
    have hE := hW.isSLEEvolutionUpTo_left hρ hPG hgap' hneg hx
    have hF : IsOrderedForceWord ![xv] (![] : Fin 0 → ℝ) :=
      ⟨fun a b _ => by rw [Subsingleton.elim a b], fun i => by fin_cases i; simpa using hxv,
        fun i => i.elim0, fun i => i.elim0⟩
    have hgood : ∀ᵐ ω ∂Q, Sec2.Assembly2.GoodWord ![ρ] (![] : Fin 0 → ℝ)
        (Sec2.Assembly2.contWord (WE q ρ p 2 (a0F p w g) w g βt E)
          (fun _ => VE q ρ p 2 (a0F p w g) w g βt E) ![] (T3 p 2 (a0F p w g) w E) ω) := by
      filter_upwards [hPG] with ω hω
      have hcp := hW.clockPath (βt := βt) hω (hgap' ω hω) (hneg ω hω).ne
      have hd := hcp.Vh_le_Wh (hneg ω hω) (hW.S3_mem h2 hy4 hω)
      have hd' := hW.VE_sub_WE_T3 h2 hy4 hω
      refine ⟨fun _ j => j.elim0, ⟨fun a b _ => by rw [Subsingleton.elim a b], fun i => ?_,
        fun i => i.elim0, fun i => i.elim0⟩, not_threshold_one' hρ _ _ _⟩
      simp only [Sec2.Assembly2.contWord]
      rw [hd']
      linarith
    have htr := Sec7.SeedStop.ae_trace_of_complete_of_stop hW.hq hE
      (isCompleteForceWord_of_ordered hW.hq _ _ hF) hT (hW.T3_pos h2 hy4) hTτ hgood
    have harc := ae_holderArc_of_evolution_left hq.1 hq.2 hρ hxv hE hT (hW.T3_pos h2 hy4) hTτ hgood
    filter_upwards [htr, harc] with ω htr harc hω
    obtain ⟨η, hη, -⟩ := htr
    exact canonWHolder_of hW hω hy4 (hgap' ω hω) (hneg ω hω).ne hη harc
  · have hpos : ∀ ω ∈ E, 0 < Real.sin (bb p.ε (y0 p w ω) (rp w ω) (rp g ω) 0) := fun ω hω => by
      rw [bb_zero hwc hε hεπ]; simpa using hω.2.2.2.1
    simp only [ite_true] at hxv
    have hE := hW.isSLEEvolutionUpTo_right hρ hPG hgap' hpos hx
    have hF : IsOrderedForceWord (![] : Fin 0 → ℝ) ![xv] :=
      ⟨fun i => i.elim0, fun i => i.elim0, fun a b _ => by rw [Subsingleton.elim a b],
        fun i => by fin_cases i; simpa using hxv⟩
    have hgood : ∀ᵐ ω ∂Q, Sec2.Assembly2.GoodWord (![] : Fin 0 → ℝ) ![ρ]
        (Sec2.Assembly2.contWord (WE q ρ p 2 (a0F p w g) w g βt E) ![]
          (fun _ => VE q ρ p 2 (a0F p w g) w g βt E) (T3 p 2 (a0F p w g) w E) ω) := by
      filter_upwards [hPG] with ω hω
      have hcp := hW.clockPath (βt := βt) hω (hgap' ω hω) (hpos ω hω).ne'
      have hd := hcp.Wh_le_Vh (hpos ω hω) (hW.S3_mem h2 hy4 hω)
      have hd' := hW.VE_sub_WE_T3 h2 hy4 hω
      refine ⟨fun i => i.elim0, ⟨fun i => i.elim0, fun i => i.elim0,
        fun a b _ => by rw [Subsingleton.elim a b], fun i => ?_⟩, not_threshold_one hρ _ _ _⟩
      simp only [Sec2.Assembly2.contWord]
      rw [hd']
      linarith
    have htr := Sec7.SeedStop.ae_trace_of_complete_of_stop hW.hq hE
      (isCompleteForceWord_of_ordered hW.hq _ _ hF) hT (hW.T3_pos h2 hy4) hTτ hgood
    have harc := ae_holderArc_of_evolution hq.1 hq.2 hρ hxv hE hT (hW.T3_pos h2 hy4) hTτ hgood
    filter_upwards [htr, harc] with ω htr harc hω
    obtain ⟨η, hη, -⟩ := htr
    exact canonWHolder_of hW hω hy4 (hgap' ω hω) (hpos ω hω).ne' hη harc

/-- **Every canonical window has Hölder arcs**, almost surely, on the good event, for a pole with
clearance `4ε` at time 0 which is not the force point. -/
theorem ae_canonW_holder (hq : flowing q) (hε : 0 < p.ε) (hε4 : 4 * p.ε ≤ π) (hρ : -2 < ρ)
    (hwm : StronglyAdapted 𝓗 w) (hwc : ∀ ω, Continuous (w · ω))
    (hgm : StronglyAdapted 𝓗 g) (hgc : ∀ ω, Continuous (g · ω))
    (hβ : IsFilteredBrownianReal 𝓗 β P) (hβc : ∀ ω, Continuous (β · ω)) (hβ0 : ∀ ω, β 0 ω = 0)
    (hGd : MeasurableSet[𝓗 0] Gd)
    (hpath : ∀ ω ∈ Gd, GoodPath q μ ρ (rp w ω) (rp g ω) (rp β ω))
    (hgap : ∀ ω ∈ Gd, ∀ T : ℝ, 0 ≤ T → GapOn (rp w ω) (rp g ω) T) :
    ∀ᵐ ω ∂P, ω ∈ Gd → y0 p w ω ∈ Icc (4 * p.ε) (2 * π - 4 * p.ε) →
      Real.sin ((y0 p w ω - g 0 ω) / 2) ≠ 0 → CanonWHolder p (a0F p w g) w g ω := by
  have hev := fun (side : Bool) (xv : ℝ) (hxv : if side then 0 ≤ xv else xv ≤ 0) =>
    ae_all_iff.2 fun m : ℕ => ae_canonW_holder_event (μ := μ) (P := P) hq hε hε4 hρ hwm hwc
      hgm hgc hβ hβc hβ0 hGd hpath hgap m side xv hxv
  exact ae_canonW_of_events hε hε4 hgap hev

end Win

end IGBlueprint.Lib.ChartInst
