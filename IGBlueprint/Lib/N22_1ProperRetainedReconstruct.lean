import IGBlueprint.Lib.N22_1ReverseExitCertificates
import IGBlueprint.Lib.N22_1ExitRecordStop
import IGBlueprint.Lib.N22_1NestedGiven
import IGBlueprint.Lib.N22_1AeMapSourceSigma

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical
open LQGMetric InteractingSLE.GFF
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N21_3 N25_2

/-- The exact conditional exterior law at the terminal marked record
reconstructs the full proper exit law from its retained ray-field law. -/
theorem proper_retained_reconstruct {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω→PlaneField} (hh : IsNormalizedWPGFF h P)
    {p : Seed} {U V O : Window} {m : ℂ→ℝ} (hU : properData U m) (hV : exitWindow V U)
    (G : ExitSeamSetup U O (closure (points V)))
    (Lw : Kernel (Fld G.Y) (Fld G.E)) [IsMarkovKernel Lw]
    (hLw : Given ((P.prod volume).map (model 1 h)) (restrictDist G.Y) (restrictDist G.E) Lw)
    (Lp : Kernel (Fld G.Y) (Fld G.EU)) [IsMarkovKernel Lp]
    (hLp : Given (gffLaw U m) (restrictDist G.Y) (restrictDist G.EU) Lp)
    {J : Measure (ExitPair U)} (hJ : ExitPrescription p m V J) :
    J=((J.map (fun z=>(z.1,restrictDist G.A z.2))) ⊗ₘ
      (G.properGlue Lp).comap Prod.snd measurable_snd).map (fun z : (PlaneRay×Fld G.A)×Fld U=>(z.1.1,z.2)) := by
  letI := hJ.1.1
  have hUne : (points U).Nonempty := ⟨0,hU.2.2.1⟩
  have hJc := exit_continuous hJ
  let E (x : ExitPair U) : PlaneCode×Fld U := (encodePlane x.1,x.2)
  let D (x : PlaneCode×Fld U) : ExitPair U := (decodePlane x.1,x.2)
  have hE : Measurable E := (measurable_encodePlane.comp measurable_fst).prodMk measurable_snd
  have hD : Measurable D := (measurable_decodePlane.comp measurable_fst).prodMk measurable_snd
  let B := J.map E
  have hBD : B.map D=J := by
    have hDE : D∘E=ᵐ[J] id := hJc.mono fun x hx=>by
      change (decodePlane (encodePlane x.1),x.2)=x
      exact Prod.ext (decodePlane_encode hx) rfl
    rw [Measure.map_map hD hE,Measure.map_congr hDE,Measure.map_id]
  haveI : IsProbabilityMeasure B := inferInstance
  have hRay : B.map (Prod.fst∘D)=J.map Prod.fst := by rw [←Measure.map_map measurable_fst hD,hBD]
  have hGeom : ∀ᵐ e∂J.map Prod.fst,e∈planeCont ∧ e.stoppedAt V := by
    rw [←hRay]
    exact ae_map_continuous_ray_sigmaFinite (measurable_fst.comp hD).aemeasurable
      (ae_of_ae_map hD.aemeasurable (hBD.symm ▸ hJc))
      (ae_of_ae_map hD.aemeasurable (hBD.symm ▸ (hJc.and (hJ.2.1.mono fun x hx=>hx.1))))
  let τ (e : PlaneRay) := e.exitTime V
  have hτ : exitStop V J τ := ⟨exit_time_recordStop hGeom,ae_of_all _ fun _=>le_rfl⟩
  obtain ⟨R,hR,hRH,K,hK,hGiven,hCert⟩ := reverse_exit_certificates_with_proper hh G hV hU.1.2 hUne
    hU.2.2.2.2 Lw hLw Lp hLp hJ hτ
  letI := hK
  have hL : ∀ᵐ x∂J,Given (K (R x)) (restrictDist G.A) id (G.properGlue Lp) :=
    hCert.mono fun _ hx=>hx.2.2.2.1
  have hJoint := nested_given_exterior_source hR measurable_snd K hGiven
    (measurable_restrictDist G.A) measurable_id (G.properGlue Lp) hL
  have hRray : ∀ᵐ x∂J,(R x).2=x.1 := by
    filter_upwards [hRH,hJ.2.1] with x hx hg
    rw [hx]
    exact hg.1.2.2
  let A (z : ExitPair U) := (z.1,restrictDist G.A z.2)
  let Ar (z : ExitPair U) := (R z,restrictDist G.A z.2)
  let Jr := J.map A
  have hA : Measurable A := measurable_fst.prodMk ((measurable_restrictDist G.A).comp measurable_snd)
  have hAr : Measurable Ar := hR.prodMk ((measurable_restrictDist G.A).comp measurable_snd)
  let I (z : (PlaneRay×Fld G.A)×Fld U) : ExitPair U := (z.1.1,z.2)
  let Ir (z : (MarkedHistory×Fld G.A)×Fld U) : ExitPair U := (z.1.1.2,z.2)
  have hI : Measurable I := measurable_fst.fst.prodMk measurable_snd
  have hIr : Measurable Ir := measurable_fst.fst.snd.prodMk measurable_snd
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf hI]
  change (∫⁻ x,f x∂J)=∫⁻ z,(f∘I) z∂Jr ⊗ₘ (G.properGlue Lp).comap Prod.snd measurable_snd
  rw [Measure.lintegral_compProd (hf.comp hI)]
  let g (z : PlaneRay×Fld G.A) := ∫⁻ u,f (z.1,u)∂G.properGlue Lp z.2
  have hg : Measurable g := Measurable.lintegral_kernel_prod_right'
    (κ:=(G.properGlue Lp).comap Prod.snd measurable_snd) (hf.comp hI)
  change (∫⁻ x,f x∂J)=∫⁻ x,g x∂Jr
  rw [lintegral_map hg hA]
  have hRead : Ir∘(fun x : ExitPair U=>((R x,restrictDist G.A x.2),id x.2))=ᵐ[J] id :=
    hRray.mono fun x hx=>by change ((R x).2,x.2)=x;exact Prod.ext hx rfl
  have hMap : (J.map (fun x : ExitPair U=>((R x,restrictDist G.A x.2),id x.2))).map Ir = J := by
    exact (Measure.map_map hIr (hAr.prodMk measurable_snd)).trans
      ((Measure.map_congr hRead).trans Measure.map_id)
  conv_lhs => rw [←hMap,lintegral_map hf hIr,hJoint]
  change (∫⁻ z,(f∘Ir) z∂(J.map Ar) ⊗ₘ (G.properGlue Lp).comap Prod.snd measurable_snd) = _
  rw [Measure.lintegral_compProd (hf.comp hIr)]
  change (∫⁻ z,∫⁻ u,f (z.1.2,u)∂G.properGlue Lp z.2∂J.map Ar)=_
  have he : Measurable (fun z : MarkedHistory×Fld G.A=>g (z.1.2,z.2)) :=
    hg.comp (measurable_fst.snd.prodMk measurable_snd)
  change (∫⁻ z,g (z.1.2,z.2)∂J.map Ar)=_
  rw [lintegral_map he hAr]
  apply lintegral_congr_ae
  filter_upwards [hRray] with x hx
  change g ((R x).2,restrictDist G.A x.2)=g (x.1,restrictDist G.A x.2)
  rw [hx]

end IGBlueprint.Lib.N22_1
