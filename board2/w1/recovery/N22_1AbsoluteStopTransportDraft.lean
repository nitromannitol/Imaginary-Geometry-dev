import IGBlueprint.Lib.N22_1AbsoluteExitLaw
import IGBlueprint.Lib.N22_1AeMapContinuousSigma
import IGBlueprint.Lib.N22_1PlaneExit
import IGBlueprint.Lib.N22_1Clip
import IGBlueprint.Lib.N22_1GivenSigmaPull

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N20_0 N21_2

/-- Restriction of a full absolute entrance intensity to a genuine
first exit preserves the complete marked conditional field law. -/
theorem absolute_exit_law_of_stop {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    {S : Measure Ω} {R : Ω→PlaneRay} {F : Ω→PlaneField} (hR : Measurable R) (hF : Measurable F)
    (p : Seed) (V : Window) (hV : 0∈points V)
    (hCont : ∀ᵐ x∂S,R x∈planeCont)
    (hGeom : ∀ᵐ x∂S,Tendsto (R x).η atBot (𝓝 0) ∧ ∃ t,(R x).η t∉points V)
    (hStopped : ∀ᵐ x∂S,(R x).exitRay V |>.stoppedAt V ∧
      ((R x).exitRay V).admissibleTo (((R x).exitRay V).exitTime V) ∧
      (p.ρ=0→((R x).exitRay V).passiveTo (((R x).exitRay V).exitTime V)))
    [SigmaFinite (S.map F)]
    (hFull : ∀ τ : PlaneRay→ℝ,RecordStop (S.map R) PlaneRay.absolute τ →
      let H := fun x:Ω=>(τ (R x),(R x).absolute (τ (R x)))
      SigmaFinite (S.map H) ∧
      ∃ K : Kernel MarkedHistory PlaneField,∃ _ : IsMarkovKernel K,∃ M : MarkedHistory→PlaneField,
        Measurable M ∧ Given S H F K ∧
        (∀ φ : PlaneTest,∀ᵐ x∂S,(K (H x)).map (fun g=>g φ)=gaussianReal (M (H x) φ)
          (greenCov ((R x).outside (τ (R x))) φ φ).toNNReal) ∧
        ∀ᵐ x∂S,(R x).hasBanks p (τ (R x)) ∧ Represents (M (H x)) ((R x).outside (τ (R x))) ((R x).mean p (τ (R x)))) :
    AbsoluteExitLaw p V (S.map (fun x=>((R x).exitRay V,F x))) := by
  let I (x : Ω) := ((R x).exitRay V,F x)
  let J := S.map I
  have hI : AEMeasurable I S := (aemeasurable_exitRay hR hCont V).prodMk hF.aemeasurable
  have hJfield : J.map Prod.snd=S.map F := by
    rw [show J.map Prod.snd=S.map (Prod.snd∘I) from AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hI]
    rfl
  haveI : SigmaFinite J := by apply SigmaFinite.of_map _ measurable_snd.aemeasurable;rw [hJfield];infer_instance
  have hIc : ∀ᵐ x∂S,(I x).1∈planeCont := by
    filter_upwards [hCont] with x hx
    exact ⟨⟨hx.1.1.comp (continuous_const.min continuous_id),hx.1.2.comp (continuous_const.min continuous_id)⟩,
      hx.2.comp (continuous_const.min continuous_id)⟩
  have hJc : ∀ᵐ x∂J,x.1∈planeCont := (ae_map_iff hI (measurableSet_planeCont.preimage measurable_fst)).2 hIc
  have hJgeom := ae_map_continuous_pair_sigmaFinite hI hIc hStopped
  refine ⟨inferInstance,hJgeom,?_⟩
  intro τ hτ hbound
  have hRay : J.map Prod.fst=(S.map R).map (fun e=>e.exitRay V) := by
    rw [show J.map Prod.fst=S.map (Prod.fst∘I) from AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hI]
    rw [Measure.map_map_of_aemeasurable (aemeasurable_exitRay measurable_id (ae_of_ae_map hR.aemeasurable ?_) V) hR.aemeasurable]
    -- The needed continuous-ray property follows from the measurable locus.
    exact (ae_map_iff hR.aemeasurable measurableSet_planeCont).2 hCont
  have hRgeom : ∀ᵐ e∂S.map R,e∈planeCont ∧ Tendsto e.η atBot (𝓝 0) ∧ ∃ t,e.η t∉points V := by
    haveI : SigmaFinite S := SigmaFinite.of_map _ hF.aemeasurable
    haveI : SigmaFinite ((S.map R).map (fun e=>encodePlane e)) := by
      -- This is the ray marginal, which can have infinite mass at
      -- every set if the height parameter is forgotten. Avoid using
      -- its sigma-finiteness: descend the predicate by the original
      -- marked sample instead, using J's sigma-finite field marginal.
      exact inferInstance
    exact ae_map_pred_sigmaFinite hR (hCont.and hGeom)
  have hτ' : RecordStop (S.map R) PlaneRay.absolute (fun e=>τ (e.exitRay V)) :=
    recordStop_comp_exit_of_hit hV hRgeom (hRay ▸ hτ) (by rwa [←hRay,ae_map_iff measurable_fst.aemeasurable])
  -- Remaining transport uses the equality of the two marked records.
  obtain ⟨hFin,K,hK,M,hM,hGiven,hChar,hRep⟩ := hFull _ hτ'
  letI := hK
  let H := fun x : Ω=>(τ ((R x).exitRay V),(R x).absolute (τ ((R x).exitRay V)))
  have hObs : H=ᵐ[S] markedObservation τ∘I := by
    filter_upwards [hCont,hGeom,ae_of_ae_map hI hbound] with x hx hg hτb
    have hT := (exitRay_stopped_of_hit hV hx.1.2 hg.1 hg.2).1
    change τ ((R x).exitRay V)≤((R x).exitRay V).exitTime V at hτb
    rw [hT] at hτb
    exact Prod.ext rfl (by simp [PlaneRay.exitRay,absolute_absolute,min_eq_right hτb])
  have hObsM : AEMeasurable (markedObservation τ) J := by
    have ht := hτ.1.comp_aemeasurable measurable_fst.aemeasurable
    exact ht.prodMk (aemeasurable_absolute measurable_fst hJc ht)
  have hObsLaw : J.map (markedObservation τ)=S.map H := by
    rw [AEMeasurable.map_map_of_aemeasurable hObsM hI,Measure.map_congr hObs.symm]
  haveI : SigmaFinite (J.map (markedObservation τ)) := hObsLaw.symm ▸ hFin
  let I' := hI.mk I
  have hI' := hI.measurable_mk
  have hEq : S.map I'=J := Measure.map_congr hI.ae_eq_mk.symm
  have hG' : Given S (markedObservation τ∘I') (Prod.snd∘I') K := by
    apply RMk.given_congr hGiven
    · exact hObs.trans (hI.ae_eq_mk.mono fun _ h=>congrArg (markedObservation τ) h)
    · exact hI.ae_eq_mk.mono fun _ h=>congrArg Prod.snd h
  have hJGiven := N20_0.given_map_of_comp hI' (hEq.symm ▸ hObsM)
    measurable_snd.aemeasurable K.measurable hG'
  rw [hEq] at hJGiven
  refine ⟨inferInstance,K,hK,M,hM,hJGiven,?_,?_⟩
  · intro φ
    apply ae_map_continuous_pair_sigmaFinite hI hIc
    filter_upwards [hChar φ,hObs,hCont,hGeom,ae_of_ae_map hI hbound] with x hx hr hc hg ht
    have hT := (exitRay_stopped_of_hit hV hc.1.2 hg.1 hg.2).1
    change τ ((R x).exitRay V)≤((R x).exitRay V).exitTime V at ht
    rw [hT] at ht
    have htTrace : ((R x).exitRay V).trace (τ ((R x).exitRay V))=(R x).trace (τ ((R x).exitRay V)) := by
      ext z
      simp only [PlaneRay.trace,PlaneRay.exitRay,PlaneRay.absolute]
      constructor
      · rintro (rfl|⟨u,hu,rfl⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨min u ((R x).exitTime V),(min_le_left _ _).trans hu,rfl⟩
      · rintro (rfl|⟨u,hu,rfl⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨u,hu,by rw [min_eq_left (hu.trans ht)]⟩
    simpa only [←hr,PlaneRay.outside,htTrace] using hx
  · apply ae_map_continuous_pair_sigmaFinite hI hIc
    filter_upwards [hRep,hObs,hCont,hGeom,ae_of_ae_map hI hbound] with x hx hr hc hg ht
    have hT := (exitRay_stopped_of_hit hV hc.1.2 hg.1 hg.2).1
    change τ ((R x).exitRay V)≤((R x).exitRay V).exitTime V at ht
    rw [hT] at ht
    -- The bank mean and all trace data at this cut only depend on the
    -- observed prefix; use the existing exact absolute-clip lemmas.
    have hBank := hx.1
    have hRep' := hx.2
    rw [←hr]
    exact ⟨hasBanks_absolute_of_le hBank ht,by simpa [PlaneRay.exitRay,mean_absolute_of_le ht,outside_absolute_of_le ht] using hRep'⟩

end IGBlueprint.Lib.N22_1
