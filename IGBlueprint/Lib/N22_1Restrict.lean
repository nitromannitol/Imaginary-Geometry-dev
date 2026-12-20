import IGBlueprint.Lib.N22_1GroundClip
import IGBlueprint.Lib.N22_1GreenPush
import IGBlueprint.Lib.N22_1StopPull
import IGBlueprint.Lib.N22_1AeFst
import IGBlueprint.Lib.N22_1AbsoluteRead
import IGBlueprint.Lib.N22_1MarkovCore

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Real Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N20_0 N25_2 LQGMetric

/-- The restriction of a compact-exit prescription to any smaller
window is again an exit prescription, including every marked record stop. -/
theorem exitPrescription_restrict {p : Seed} {U V O : Window} {m : ℂ→ℝ}
    {J : Measure (ExitPair U)} (hJ : ExitPrescription p m O J)
    (hm : Harmonic (points U) m) (hV : 0∈points V) (hVO : points V⊆points O) :
    ExitPrescription p m V (J.map (exitRestrict V)) := by
  let I := exitRestrict (U:=U) V
  let Q := J.map I
  letI := hJ.1.1
  have hI := aemeasurable_exitRestrict (V:=V) hJ
  haveI : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff hI).2 inferInstance
  have hc := exit_continuous hJ
  have hcI : ∀ᵐ x∂J,(I x).1∈planeCont := by
    filter_upwards [hc] with x hx
    let t := x.1.exitTime V
    have hmin : Continuous (min t) := continuous_const.min continuous_id
    exact ⟨⟨hx.1.1.comp hmin,hx.1.2.comp hmin⟩,hx.2.comp hmin⟩
  have hcQ : ∀ᵐ x∂Q,x.1∈planeCont := ae_map_exitPair_pred hI hc hcI hcI
  have hGeo := exit_geometry_restrict hJ hV hVO
  have hGeoQ := ae_map_exitPair_pred hI hc hcI (A:=fun x=>x.1.stoppedAt V ∧ x.1.admissibleTo (x.1.exitTime V) ∧ (p.ρ=0→x.1.passiveTo (x.1.exitTime V))) hGeo
  have hGFF : GFF Q Prod.snd m := by
    have hml : LocallyIntegrableOn m (points U) := (continuousOn_of_harmonic hm).locallyIntegrableOn U.isOpen.measurableSet
    refine (gff_iff hml).2 ⟨inferInstance,measurable_snd,?_⟩
    apply InteractingSLE.WangWu.isZeroBoundaryGFF_of_map_eq ((gff_iff hml).1 hJ.1).2.2
      ((measurable_sub_fld _).comp measurable_snd)
    exact AEMeasurable.map_map_of_aemeasurable ((measurable_sub_fld _).comp measurable_snd).aemeasurable hI
  refine ⟨hGFF,hGeoQ,?_⟩
  intro τ hτ
  let τ' (e : PlaneRay) := τ (e.exitRay V)
  let P := J.map Prod.fst
  haveI : IsProbabilityMeasure P := inferInstance
  have hPr : ∀ᵐ e∂P,e∈planeCont ∧ e.stoppedAt O ∧ Tendsto e.η atBot (𝓝 0) := by
    apply ae_fst_pred
    filter_upwards [hc,hJ.2.1] with x hx hy
    exact ⟨hx,hy.1,hy.2.1.1.1⟩
  have hR : AEMeasurable (fun e : PlaneRay=>e.exitRay V) P := aemeasurable_exitRay measurable_id (hPr.mono fun _ h=>h.1) V
  have hmap : Q.map Prod.fst=P.map (fun e=>e.exitRay V) := by
    change (J.map I).map Prod.fst=(J.map Prod.fst).map (fun e=>e.exitRay V)
    rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hI,
      AEMeasurable.map_map_of_aemeasurable hR measurable_fst.aemeasurable]
    rfl
  have hτr : RecordStop (P.map (fun e=>e.exitRay V)) PlaneRay.absolute τ := hmap ▸ hτ.1
  have hτb : ∀ᵐ e∂P.map (fun e=>e.exitRay V),τ e≤e.exitTime V := hmap ▸ ae_fst_pred hτ.2
  have hτr' : RecordStop P PlaneRay.absolute τ' := recordStop_comp_exit hV hVO hPr hτr hτb
  have hstop : ∀ᵐ x∂J,τ' x.1 ≤ x.1.exitTime V ∧ x.1.exitTime V ≤ x.1.exitTime O := by
    filter_upwards [hc,hJ.2.1,ae_of_ae_map hI hτ.2] with x hx hy hz
    obtain ⟨ht,hT,_⟩ := stoppedAt_restrict hV hVO hy.1 hx.1.2 hy.2.1.1.1
    change τ (x.1.exitRay V)≤(x.1.exitRay V).exitTime V at hz
    rw [hT] at hz
    exact ⟨hz,ht⟩
  have hτ' : exitStop O J τ' := ⟨hτr',hstop.mono fun _ h=>h.1.trans h.2⟩
  obtain ⟨M,hM,hG⟩ := hJ.2.2 τ' hτ'
  let R (x : ExitPair U) := (τ' x.1,x.1.absolute (τ' x.1))
  let S (x : ExitPair U) := (τ x.1,x.1.absolute (τ x.1))
  have hτm : AEMeasurable (fun x : ExitPair U=>τ' x.1) J := hτr'.1.comp_measurable measurable_fst
  have hτQ : AEMeasurable (fun x : ExitPair U=>τ x.1) Q := hτ.1.1.comp_measurable measurable_fst
  have hRm : AEMeasurable R J := hτm.prodMk (aemeasurable_absolute measurable_fst hc hτm)
  have hSm : AEMeasurable S Q := hτQ.prodMk (aemeasurable_absolute measurable_fst hcQ hτQ)
  have hRS : R=ᵐ[J] S ∘ I := by
    filter_upwards [hstop] with x hx
    change (τ' x.1,x.1.absolute (τ' x.1))=(τ' x.1,(x.1.exitRay V).absolute (τ' x.1))
    simp only [PlaneRay.exitRay,absolute_absolute,min_eq_right hx.1]
  let A (x : ExitPair U) := points U \ x.1.trace (τ' x.1)
  let B (x : ExitPair U) := points U \ x.1.trace (τ x.1)
  have hAB : A=ᵐ[J] B ∘ I := by
    filter_upwards [hstop] with x hx
    change points U \ x.1.trace (τ' x.1)=points U \ (x.1.absolute (x.1.exitTime V)).trace (τ' x.1)
    rw [trace_absolute,min_eq_right hx.1]
  obtain ⟨N,hMN,hNG⟩ := greenGiven_push_exit hI hc hcI hRm hSm hRS (ae_of_all _ fun _=>rfl) hAB hG
  refine ⟨N,?_ ,hNG⟩
  have hg : ∀ᵐ x∂J,(I x).1.grounded p m (τ (I x).1) (N (I x)) := by
    filter_upwards [hstop,hM,hMN,hc,hJ.2.1] with x ht hx hy hz hg
    change (x.1.absolute (x.1.exitTime V)).grounded p m (τ' x.1) (N (I x))
    rw [←show M x=N (I x) from hy]
    exact grounded_absolute ht.1 p m (M x) hg.2.1.1.1 hz.1.2.continuousOn hx
  exact ae_map_exitPair_pred hI hc hcI hg

end IGBlueprint.Lib.N22_1
