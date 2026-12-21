import IGBlueprint.Lib.N3_2AxisIntegrated
import IGBlueprint.Lib.N3_2FiniteTargetTrace
import InteractingSLE.Spec.Zhan.TargetChangeProcessPullEnd

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N3_2
open scoped Classical
open InteractingSLE QuantumZipper Sec2 Zhan.Retarget

/-- The actual finite-target one-force axis has a finite original
lifetime and its generating trace extends to that time at the
prescribed physical target. The transformed axis is the actual
ordinary one-force evolution with infinite capacity. -/
theorem finite_target_right_terminal {Ω : Type} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
    {k ρ d : ℝ} (hk : 0<k) (hk4 : k<4) (hρ : 0≤ρ) (hd : 0<d)
    {W B : ℝ≥0→Ω→ℝ} {VL : Fin 0→ℝ≥0→Ω→ℝ} {VR : Fin 2→ℝ≥0→Ω→ℝ} {ζ : Ω→ℝ≥0∞}
    (h : IsIntegratedSLEEvolution k (Fin.elim0 : Fin 0→ℝ) ![0,d]
      Fin.elim0 ![ρ,k-6-ρ] P 𝓕 W VL VR B ζ) :
    ∀ᵐ ω∂P,ζ ω≠⊤ ∧ ∃ η : ℝ≥0→ℂ,
      IsGeneratingTrace (W · ω) (ζ ω) η ∧ η (ζ ω).toNNReal=d ∧
      InjOn η {t | (t:ℝ≥0∞)≤ζ ω} ∧ ∀ t,0<t→(t:ℝ≥0∞)<ζ ω→η t∈H := by
  obtain ⟨𝓘,β,τ,hτ,hI⟩ := actual_axis_retarget_integrated hk hk4 hρ hd h
  have hTop := actual_axis_retarget_horizon_top hk hk4 hρ hd h
  let xL : Fin 0→ℝ := Fin.elim0
  let xR : Fin 1→ℝ := fun _=>0
  let ρL : Fin 0→ℝ := Fin.elim0
  let ρR : Fin 1→ℝ := fun _=>ρ
  have hord : IsOrderedForceWord xL xR :=
    ⟨fun i=>i.elim0,fun i=>i.elim0,fun _ _ _=>le_rfl,fun _=>le_rfl⟩
  have hc : LP.IsCompleteForceWord.{0} k xL xR ρL ρR :=
    ChartInst.isCompleteForceWord_of_ordered hk ρL ρR hord
  have htr := hI.isSLEEvolutionUpTo.ae_trace_of_complete hk hord (fun i=>i.elim0) hc
  have htr' := ae_ae_of_ae_prod htr
  filter_upwards [h.ae_isIntegratedSLEPath,finite_target_right_trace hk hk4 hρ hd h,hτ,hTop,htr'] with
    ω hp ⟨hζ,hsep,η₀,hη₀,hInj,hηH⟩ hτω htop htrω
  have hSep (t : ℝ≥0) (ht : (t:ℝ≥0∞)<ζ ω) : W t ω<VR 1 t ω := by
    rcases eq_zero_or_pos t with he|he
    · subst t
      rw [hp.1,hp.isForcePath.vR_zero]
      simpa using hd
    · exact hsep t he ht 1
  have hsepTime : sepTime (W · ω) (VR 1 · ω) (ζ ω)=ζ ω := by
    unfold sepTime
    have he : (⨅ (s : ℝ≥0) (_ : (s:ℝ≥0∞)<ζ ω ∧ VR 1 s ω≤W s ω),(s:ℝ≥0∞))=⊤ := by
      apply top_le_iff.1
      refine le_iInf fun s=>le_iInf fun hs=>?_ 
      exact False.elim ((hSep s hs.1).not_ge hs.2)
    rw [he,min_top]
  rw [hsepTime] at htop
  have hPull : PullData (W · ω) (VR 1 · ω) d (ζ ω) := by
    refine ⟨hd,hp.1,?_,?_⟩
    · intro S hS hSζ
      have hm : MapsTo Real.toNNReal (Icc 0 S) {t | (t:ℝ≥0∞)<ζ ω} :=
        fun s hs=>(ENNReal.coe_le_coe.2 (Real.toNNReal_le_toNNReal hs.2)).trans_lt hSζ
      exact ⟨hS,hp.isForcePath.continuousOn_w.comp Real.continuous_toNNReal.continuousOn hm,
        (hp.isForcePath.continuousOn_vR 1).comp Real.continuous_toNNReal.continuousOn hm,
        fun s hs=>sub_pos.2 (hSep _ (hm hs))⟩
    · intro t ht
      have he := hp.isForcePath.vR_eq ht 1
      rw [hp.isForcePath.vR_zero] at he
      simpa using he
  obtain ⟨ω',η',hη',htr'⟩ := htrω.exists
  rw [hτω] at hη' htr'
  -- The transformed literal word has the native newDrv as its driver.
  change IsGeneratingTrace (newDrv d (W · ω) (VR 1 · ω)) ⊤ η' at hη'
  rw [←htop] at hη'
  have hTrans := htr' rfl
  have hfin : ζ ω≠⊤ := by
    intro hζtop
    rw [hζtop] at hPull hη' htop
    have hEnd := (hPull.isGeneratingTrace_top hη' (fun _=>hTrans)).2
    have hclk := hPull.tendsto_clk_of_eq_top isLeftOf_atTop htop
    have hlim : Tendsto (pullTrace d (W · ω) (VR 1 · ω) η') atTop (𝓝 (d:ℂ)) :=
      tendsto_targetChangeInv_cobounded.comp ((tendsto_norm_atTop_iff_cobounded.1 hTrans).comp hclk)
    exact not_tendsto_atTop_of_tendsto_nhds hlim.norm hEnd
  let η t := if (t:ℝ≥0∞)<ζ ω then pullTrace d (W · ω) (VR 1 · ω) η' t else (d:ℂ)
  have hη : IsGeneratingTrace (W · ω) (ζ ω) η := hPull.isGeneratingTrace_of_top hη' htop hTrans
  have hηEnd : η (ζ ω).toNNReal=d := by simp [η,ENNReal.coe_toNNReal hfin]
  have hAgree (t : ℝ≥0) (ht : (t:ℝ≥0∞)<ζ ω) : η t=η₀ t := by
    obtain ⟨s,hts,hsζ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 ht
    have hcont := hp.isForcePath.continuousOn_w
    exact (LP.traceAt_eq_of_isGeneratingTrace hη hcont hp.1 ht).symm.trans
      (LP.traceAt_eq_of_isGeneratingTrace (hη₀ s hsζ) (hcont.mono fun r hr=>hr.trans hsζ) hp.1 hts)
  refine ⟨hfin,η,hη,hηEnd,?_,fun t ht htz=>hAgree t htz ▸ hηH t ht htz⟩
  intro s hs t ht he
  rcases hs.lt_or_eq with hs'|hs' <;> rcases ht.lt_or_eq with ht'|ht'
  · exact hInj hs' ht' ((hAgree s hs').symm.trans (he.trans (hAgree t ht')))
  · have ht'': t=(ζ ω).toNNReal := ENNReal.coe_inj.1 (ht'.trans (ENNReal.coe_toNNReal hfin).symm)
    have hst : s≠0 := by
      intro hs0;rw [hs0,hη.1,ht'',hηEnd] at he;exact hd.ne' (Complex.ofReal_inj.1 he.symm)
    have hIm := hηH s (bot_lt_iff_ne_bot.2 hst) hs'
    rw [←hAgree s hs',he,ht'',hηEnd] at hIm
    simp [H] at hIm
  · have hs'': s=(ζ ω).toNNReal := ENNReal.coe_inj.1 (hs'.trans (ENNReal.coe_toNNReal hfin).symm)
    have hst : t≠0 := by
      intro ht0;rw [ht0,hη.1,hs'',hηEnd] at he;exact hd.ne' (Complex.ofReal_inj.1 he)
    have hIm := hηH t (bot_lt_iff_ne_bot.2 hst) ht'
    rw [←hAgree t ht',←he,hs'',hηEnd] at hIm
    simp [H] at hIm
  · exact ENNReal.coe_inj.1 (hs'.trans ht'.symm)


/-- Reflection gives the same finite lifetime and full physical chord
for the actual left-force word ending at a negative target. -/
theorem finite_target_left_terminal {Ω : Type} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
    {k ρ d : ℝ} (hk : 0<k) (hk4 : k<4) (hρ : 0≤ρ) (hd : 0<d)
    {W B : ℝ≥0→Ω→ℝ} {VL : Fin 2→ℝ≥0→Ω→ℝ} {VR : Fin 0→ℝ≥0→Ω→ℝ} {ζ : Ω→ℝ≥0∞}
    (h : IsIntegratedSLEEvolution k ![0,-d] (Fin.elim0 : Fin 0→ℝ)
      ![ρ,k-6-ρ] Fin.elim0 P 𝓕 W VL VR B ζ) :
    ∀ᵐ ω∂P,ζ ω≠⊤ ∧ ∃ η : ℝ≥0→ℂ,
      IsGeneratingTrace (W · ω) (ζ ω) η ∧ η (ζ ω).toNNReal=(-d:ℝ) ∧
      InjOn η {t | (t:ℝ≥0∞)≤ζ ω} ∧ ∀ t,0<t→(t:ℝ≥0∞)<ζ ω→η t∈H := by
  have hL : -(Fin.elim0 : Fin 0→ℝ)=Fin.elim0 := by ext i;exact i.elim0
  have hR : (-(![0,-d] : Fin 2→ℝ))=![0,d] := by ext i;fin_cases i <;> simp
  have hh := h.reflect
  rw [hL,hR] at hh
  filter_upwards [finite_target_right_terminal hk hk4 hρ hd hh] with ω ⟨hfin,η,hη,hEnd,hInj,hH⟩
  refine ⟨hfin,LP.reflectC ∘ η,?_,?_,?_,?_⟩
  · have he := LP.isGeneratingTrace_reflect hη
    have hW : (-(fun t=> (-W) t ω))=(W · ω) := by ext t;simp
    rwa [hW] at he
  · simp [Function.comp_apply,hEnd,LP.reflectC]
  · intro t ht s hs he
    exact hInj ht hs (LP.reflectHomeo.injective he)
  · intro t ht htz
    exact LP.reflectC_mem_H_iff.2 (hH t ht htz)

end IGBlueprint.Lib.N3_2
