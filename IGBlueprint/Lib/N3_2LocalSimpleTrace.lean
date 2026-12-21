import InteractingSLE.Spec.Zhan.TargetChangeProcessTraceLocal
import InteractingSLE.Spec.Zhan.TransienceTrace

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N3_2
open InteractingSLE Sec2 Sec2.Assembly Sec2.Assembly2 Sec2.Restart Sec7 QuantumZipper QuantumZipper.RS

/-- The native canonical solution construction, exposed at its actual
Brownian path space and chosen code. -/
theorem canonical_evolution_of_ae_mem {a : ℝ} {nL nR : ℕ} {xL : Fin nL → ℝ}
    {xR : Fin nR → ℝ} {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ} (hsep : ∀ i j, xL i < xR j)
    {μ : Measure CPath} [IsProbabilityMeasure μ] (hμ : IsBrownianReal canonBM μ)
    (hae : ∀ᵐ f ∂μ, encC f ∈ Prod.fst '' CRel a xL xR ρL ρR) :
    IsIntegratedSLEEvolution a xL xR ρL ρR μ (solFiltration (a:=a) (ρL:=ρL) (ρR:=ρR) hsep)
      (fun t f=>cw (cOf a xL xR ρL ρR f) t)
      (fun i t f=>cvL (cOf a xL xR ρL ρR f) i t)
      (fun j t f=>cvR (cOf a xL xR ρL ρR f) j t)
      canonBM (fun f=>cζ (cOf a xL xR ρL ρR f)) := by
  set G := solGood a xL xR ρL ρR
  have hGm : MeasurableSet G := measurableSet_solGood hsep
  have hGμ : μ Gᶜ = 0 := by rw [← ae_iff.1 hae]; rfl
  set c := cOf a xL xR ρL ρR
  refine ⟨⟨hμ, fun t => ?_, fun s t hst => ?_⟩, ?_, fun i => ?_, fun j => ?_, ?_⟩
  · -- `B` is adapted
    have : Measurable[MeasurableSpace.comap (solObs a xL xR ρL ρR t) inferInstance]
        (canonBM t) := measurable_fst.comp (Measurable.of_comap_le le_rfl)
    exact this.mono (comap_solObs_le hsep le_rfl) le_rfl
  · -- independent increments
    exact indep_increment_of_le_satSpace hμ.toIsPreBrownianReal hst hGm hGμ
      (solFiltration_le_satSpace hsep s)
  · intro t A hA
    refine comap_solObs_le hsep le_rfl _ ⟨{y | y.2.1 = 1 ∧ y.2.2.1 ∈ A}, ?_, ?_⟩
    · exact (measurableSet_eq_fun (measurable_fst.comp measurable_snd) measurable_const).inter
        (hA.preimage (measurable_fst.comp (measurable_snd.comp measurable_snd)))
    · ext f
      simp only [solObs, mem_preimage, mem_ofPred_eq]
      split_ifs with h <;> simp [c, h]
  · intro t A hA
    refine comap_solObs_le hsep le_rfl _ ⟨{y | y.2.1 = 1 ∧ y.2.2.2.1 i ∈ A}, ?_, ?_⟩
    · exact (measurableSet_eq_fun (measurable_fst.comp measurable_snd) measurable_const).inter
        (hA.preimage ((measurable_pi_apply i).comp
          (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))))
    · ext f
      simp only [solObs, mem_preimage, mem_ofPred_eq]
      split_ifs with h <;> simp [c, h]
  · intro t A hA
    refine comap_solObs_le hsep le_rfl _ ⟨{y | y.2.1 = 1 ∧ y.2.2.2.2 j ∈ A}, ?_, ?_⟩
    · exact (measurableSet_eq_fun (measurable_fst.comp measurable_snd) measurable_const).inter
        (hA.preimage ((measurable_pi_apply j).comp
          (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))))
    · ext f
      simp only [solObs, mem_preimage, mem_ofPred_eq]
      split_ifs with h <;> simp [c, h]
  · filter_upwards [hae] with f hf
    exact isIntegratedSLEPath_cOf hsep hf


/-- A local ordinary evolution of an admissible force word with
κ<4 agrees with the global canonical simple trace throughout its
strict horizon. In particular every positive local time has an
interior tip; this strengthens the generating-trace-only conclusion. -/
theorem local_admissible_simple_trace {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {κ : ℝ}
    {nL nR : ℕ} {xL : Fin nL→ℝ} {xR : Fin nR→ℝ}
    {ρL : Fin nL→ℝ} {ρR : Fin nR→ℝ} (hk : 0<κ) (hk4 : κ<4)
    (hF : IsOrderedForceWord xL xR) (hsep : ∀ i j,xL i<xR j)
    (hadm : Sec4.HasAdmissiblePartialSums κ ρL ρR xL xR)
    {W B : ℝ≥0→Ω→ℝ} {VL : Fin nL→ℝ≥0→Ω→ℝ} {VR : Fin nR→ℝ≥0→Ω→ℝ}
    {τ : Ω→ℝ≥0∞} (hE : IsSLEEvolutionUpTo κ xL xR ρL ρR P 𝓕 W VL VR B τ) :
    ∀ᵐ ω∂P,∃ η : ℝ≥0→ℂ,IsGeneratingTrace (W · ω) (τ ω) η ∧
      Function.Injective η ∧ ∀ t : ℝ≥0,0<t→η t∈H := by
  obtain ⟨Ω₀,m₀,P₀,hP₀,F₀,W₀,VL₀,VR₀,B₀,ζ₀,hE₀⟩ :=
    exists_isIntegratedSLEEvolution_assembled hk hF
  have hSol := ae_solvable_of_isIntegratedSLEEvolution hk hsep hE₀
  obtain ⟨B',hm,hBc,_,hbm,hbae⟩ := QuantumZipper.RS.exists_good_version0 hE.brownian.1
  let f := toCPath B' hBc
  have hf : Measurable f := measurable_toCPath hm hBc
  let μ := P.map f
  haveI : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map hf.aemeasurable
  have hμ : IsBrownianReal canonBM μ := isBrownianReal_canonBM hbm.toIsPreBrownianReal hm hBc
  have hlaw : P.map (fun p s=>B' s p)=wienerPath := map_path_eq_wienerPath hbm.toIsPreBrownianReal (measurable_pi_iff.2 hm)
  have hSol' : ∀ᵐ p∂P,encC (f p)∈Prod.fst '' CRel κ xL xR ρL ρR := by
    rw [←hlaw] at hSol
    exact ae_of_ae_map (measurable_pi_iff.2 hm).aemeasurable hSol
  have hmGood := measurableSet_solGood (a:=κ) (ρL:=ρL) (ρR:=ρR) hsep
  have hSolμ : ∀ᵐ g∂μ,encC g∈Prod.fst '' CRel κ xL xR ρL ρR :=
    (ae_map_iff hf.aemeasurable hmGood).2 hSol'
  have hCanon := canonical_evolution_of_ae_mem hsep hμ hSolμ
  have hSimple := Zhan.IsIntegratedSLEEvolution.ae_simple_trace hk hk4.le hF hadm hCanon
  have hSimple' := ae_of_ae_map hf.aemeasurable hSimple
  filter_upwards [hSimple',hSol',hbae,hE.ae_path] with ω ⟨hTop,_,η,hη,hInj,hH,_⟩ hGood hBω hp
  have hGlobal := isIntegratedSLEPath_cOf hsep hGood
  have hLocal := hp.congr_b (fun t _=>hBω t)
  obtain ⟨hle,hAgree⟩ := le_lifetime_of_upTo hsep hLocal hGlobal
  refine ⟨η,IsGeneratingTrace.congr_lt (hη.mono_horizon (show τ ω≤⊤ from le_top))
    (fun t ht=>(hAgree t ht).1),hInj,hH⟩

end IGBlueprint.Lib.N3_2
