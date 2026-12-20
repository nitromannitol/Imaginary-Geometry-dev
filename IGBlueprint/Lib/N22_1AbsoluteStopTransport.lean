import IGBlueprint.Lib.N22_1AbsoluteExitLaw
import IGBlueprint.Lib.N22_1AeMapContinuousSigma
import IGBlueprint.Lib.N22_1PlaneExit
import IGBlueprint.Lib.N22_1Clip
import IGBlueprint.Lib.N22_1AeMapSourceSigma
import IGBlueprint.Lib.N22_1GroundClip
import IGBlueprint.Lib.N22_1GivenSigmaPull

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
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
    (hStopped : ∀ᵐ x∂S,((R x).exitRay V).stoppedAt V ∧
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
  have hJgeom : ∀ᵐ x∂J,x.1.stoppedAt V ∧ x.1.admissibleTo (x.1.exitTime V) ∧
      (p.ρ=0→x.1.passiveTo (x.1.exitTime V)) := ae_map_continuous_pair_sigmaFinite hI hIc hStopped
  refine ⟨inferInstance,hJgeom,?_⟩
  intro τ hτ hbound
  haveI : SigmaFinite S := SigmaFinite.of_map _ hF.aemeasurable inferInstance
  have hRc : ∀ᵐ x∂S.map R,x∈planeCont := (ae_map_iff hR.aemeasurable measurableSet_planeCont).2 hCont
  have hRay : J.map Prod.fst=(S.map R).map (fun e=>e.exitRay V) := by
    have he : AEMeasurable (fun e : PlaneRay=>e.exitRay V) (S.map R) := aemeasurable_exitRay measurable_id hRc V
    rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hI,
      AEMeasurable.map_map_of_aemeasurable he hR.aemeasurable]
    rfl
  have hRgeom : ∀ᵐ e∂S.map R,e∈planeCont ∧ Tendsto e.η atBot (𝓝 0) ∧ ∃ t,e.η t∉points V :=
    ae_map_continuous_ray_sigmaFinite hR.aemeasurable hCont (hCont.and hGeom)
  have hBoundRay : ∀ᵐ e∂(S.map R).map (fun e=>e.exitRay V),τ e≤e.exitTime V := by
    rw [←hRay,AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hI]
    exact ae_map_continuous_ray_sigmaFinite (aemeasurable_exitRay hR hCont V) hIc
      (ae_of_ae_map hI hbound)
  have hτ' : RecordStop (S.map R) PlaneRay.absolute (fun e=>τ (e.exitRay V)) :=
    recordStop_comp_exit_of_hit hV hRgeom (hRay ▸ hτ) hBoundRay
  -- Remaining transport uses the equality of the two marked records.
  obtain ⟨hFin,K,hK,M,hM,hGiven,hChar,hRep⟩ := hFull _ hτ'
  letI := hK
  let H := fun x : Ω=>(τ ((R x).exitRay V),(R x).absolute (τ ((R x).exitRay V)))
  have hObs : H=ᵐ[S] markedObservation τ∘I := by
    filter_upwards [hCont,hGeom,ae_of_ae_map hI hbound] with x hx hg hτb
    have hT := (exitRay_stopped_of_hit hV hx.1.2 hg.1 hg.2).1
    change τ ((R x).exitRay V)≤((R x).exitRay V).exitTime V at hτb
    rw [hT] at hτb
    change (τ ((R x).exitRay V),(R x).absolute (τ ((R x).exitRay V))) =
      (τ ((R x).exitRay V),((R x).exitRay V).absolute (τ ((R x).exitRay V)))
    refine Prod.ext (by rfl) ?_
    change (R x).absolute (τ ((R x).exitRay V)) = ((R x).exitRay V).absolute (τ ((R x).exitRay V))
    change _ = ((R x).absolute ((R x).exitTime V)).absolute (τ ((R x).exitRay V))
    rw [absolute_absolute,min_eq_right hτb]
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
      change ((R x).absolute ((R x).exitTime V)).trace (τ ((R x).exitRay V)) = _
      rw [trace_absolute,min_eq_right ht]
    change (K ((markedObservation τ∘I) x)).map (fun g=>g φ) = gaussianReal (M ((markedObservation τ∘I) x) φ) (greenCov (((R x).exitRay V).outside (τ ((R x).exitRay V))) φ φ).toNNReal
    rw [←hr,PlaneRay.outside,htTrace]
    exact hx
  · apply ae_map_continuous_pair_sigmaFinite hI hIc
    filter_upwards [hRep,hObs,hCont,hGeom,ae_of_ae_map hI hbound] with x hx hr hc hg ht
    have hT := (exitRay_stopped_of_hit hV hc.1.2 hg.1 hg.2).1
    change τ ((R x).exitRay V)≤((R x).exitRay V).exitTime V at ht
    rw [hT] at ht
    obtain ⟨hm,hb⟩ := banks_absolute ht p hg.1 hc.1.2.continuousOn hx.1
    have hTrace : ((R x).exitRay V).outside (τ ((R x).exitRay V))=(R x).outside (τ ((R x).exitRay V)) := by
      change (((R x).absolute ((R x).exitTime V)).trace (τ ((R x).exitRay V)))ᶜ = ((R x).trace (τ ((R x).exitRay V)))ᶜ
      rw [trace_absolute,min_eq_right ht]
    change ((R x).exitRay V).hasBanks p (τ ((R x).exitRay V)) ∧
      Represents (M ((markedObservation τ∘I) x)) (((R x).exitRay V).outside (τ ((R x).exitRay V)))
      (((R x).exitRay V).mean p (τ ((R x).exitRay V)))
    rw [←hr,hTrace]
    refine ⟨hb,?_⟩
    intro φ hφ
    rw [hx.2 φ hφ]
    apply integral_congr_ae
    exact ae_of_all _ fun z=>by
      change _*φ z=_*φ z
      by_cases hz : z∈tsupport φ
      · exact congrArg (fun a : ℝ=>a*φ z) (hm (hφ hz)).symm
      · rw [image_eq_zero_of_notMem_tsupport hz,mul_zero,mul_zero]

end IGBlueprint.Lib.N22_1
