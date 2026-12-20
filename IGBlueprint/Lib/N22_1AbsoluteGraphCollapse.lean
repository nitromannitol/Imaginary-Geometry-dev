import IGBlueprint.Lib.N22_1FixedSeamKernels
import IGBlueprint.Lib.N22_1AbsoluteGraph
import IGBlueprint.Lib.N22_1AbsoluteExitLaw
import IGBlueprint.Lib.N22_1ForwardExitCertificates
import IGBlueprint.Lib.N22_1PrefixRead
import IGBlueprint.Lib.N22_1ExitRecordStop
import IGBlueprint.Lib.N22_1NestedGiven
import IGBlueprint.Lib.N22_1GraphGivenHistory
import IGBlueprint.Lib.N22_1AeMapSourceSigma

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical
open LQGMetric InteractingSLE.GFF
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N21_3 N25_2

/-- The exterior conditional law depends only on the retained field.
A full-field first-exit graph descends to that retained field. -/
theorem absolute_graph_collapse {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω→PlaneField} (hh : IsNormalizedWPGFF h P)
    {p : Seed} {U V O : Window} {m : ℂ→ℝ} (hU : properData U m) (hV : exitWindow V U)
    (G : ExitSeamSetup U O (closure (points V)))
    {S : Measure (PlaneRay×PlaneField)} (hS : AbsoluteExitLaw p V S)
    (hGraph : Recovers S Prod.snd (fun x=>x.1.exitPath V)) :
    Recovers S (restrictDist G.A∘Prod.snd) (fun x=>x.1.exitPath V) := by
  letI := hS.1
  obtain ⟨_,f,hf,hfAE⟩ := hGraph
  have hUne : (points U).Nonempty := ⟨0,hU.2.2.1⟩
  have hSc : ∀ᵐ x∂S,x.1∈planeCont := hS.2.1.mono fun x hx=>continuous_stopped_plane hx.1 hx.2.1
  obtain ⟨Lw,hLw,Lp,hLp,hLwG,hLpG⟩ := exists_fixed_seam_kernels hh.1 G hU.1.2 hU.2.2.2.2
  letI := hLw
  letI := hLp
  let E (x : PlaneRay×PlaneField) : PlaneCode×PlaneField := (encodePlane x.1,x.2)
  let D (x : PlaneCode×PlaneField) : PlaneRay×PlaneField := (decodePlane x.1,x.2)
  have hE : Measurable E := (measurable_encodePlane.comp measurable_fst).prodMk measurable_snd
  have hD : Measurable D := (measurable_decodePlane.comp measurable_fst).prodMk measurable_snd
  let B := S.map E
  have hBD : B.map D=S := by
    have hDE : D∘E=ᵐ[S] id := hSc.mono fun x hx=>by
      change (decodePlane (encodePlane x.1),x.2)=x
      exact Prod.ext (decodePlane_encode hx) rfl
    rw [Measure.map_map hD hE,Measure.map_congr hDE,Measure.map_id]
  haveI : SigmaFinite B := by apply SigmaFinite.of_map _ hD.aemeasurable;rw [hBD];infer_instance
  have hRay : B.map (Prod.fst∘D)=S.map Prod.fst := by rw [←Measure.map_map measurable_fst hD,hBD]
  have hGeom : ∀ᵐ e∂S.map Prod.fst,e∈planeCont ∧ e.stoppedAt V := by
    rw [←hRay]
    exact ae_map_continuous_ray_sigmaFinite (measurable_fst.comp hD).aemeasurable
      (ae_of_ae_map hD.aemeasurable (hBD.symm ▸ hSc))
      (ae_of_ae_map hD.aemeasurable (hBD.symm ▸ (hSc.and (hS.2.1.mono fun x hx=>hx.1))))
  let τ (e : PlaneRay) := e.exitTime V
  have hτ : RecordStop (S.map Prod.fst) PlaneRay.absolute τ := exit_time_recordStop hGeom
  obtain ⟨hFin,K,hK,hGiven,hCert⟩ := forward_exit_certificates hh G hV hU.1.2 hUne hU.2.2.2.2 Lw hLwG Lp hLpG hS hτ
    (ae_of_all _ fun _=>le_rfl)
  letI := hK
  let H := markedObservation τ
  let R := hGiven.1.mk H
  have hR := hGiven.1.measurable_mk
  have hHR : H=ᵐ[S] R := hGiven.1.ae_eq_mk
  have hGiven' : Given S R Prod.snd K := RMk.given_congr hGiven hHR EventuallyEq.rfl
  haveI : SigmaFinite (S.map R) := (Measure.map_congr hHR) ▸ hFin
  let L := Lw.comap (restrictDist G.Y : Fld G.A→Fld G.Y) (measurable_restrictDist G.Y)
  have hL : ∀ᵐ x∂S,Given (K (R x)) (restrictDist G.A) (restrictDist G.E) L := by
    filter_upwards [hCert,hHR] with x hx hr
    change H x=R x at hr
    rw [←hr]
    exact hx.2.2.1
  have hJoint := nested_given_exterior_source hR measurable_snd K hGiven'
    (measurable_restrictDist G.A) (measurable_restrictDist G.E) L hL
  have hPrefix : ∀ᵐ x∂S,prefixRead (R x)=x.1.exitPath V := by
    filter_upwards [hS.2.1,hSc,hHR] with x hx hc hr
    change H x=R x at hr
    rw [←hr]
    change prefixRead (x.1.exitTime V,x.1.absolute (x.1.exitTime V))=_
    have hstop : x.1.absolute (x.1.exitTime V)=x.1 := hx.1.2.2
    rw [hstop]
    exact prefixRead_eq (prefixRegular_of_cont hc hx.2.1.1.1) _
  let glue : Fld G.A×Fld G.E→PlaneField := glue_field (U:=⊤) (A:=G.A) (E:=G.E) G.J.ψsmooth
    (inter_subset_right.trans (G.J.ψside.trans G.J.Binner)) (inter_subset_right.trans G.J.ψcomplement)
  have hglue : Measurable glue := measurable_glue_field _ _ _
  have hGraph' : ∀ᵐ x∂S,prefixRead (R x)=(f∘glue) (restrictDist G.A x.2,restrictDist G.E x.2) := by
    filter_upwards [hPrefix,hfAE] with x hx hg
    rw [hx,Function.comp_apply,show glue (restrictDist G.A x.2,restrictDist G.E x.2)=x.2 from
      glue_field_restrict le_top le_top _ _ _ _]
    exact hg.symm
  obtain ⟨hB,g,hgm,hgAE⟩ := graph_of_exterior_given_history hR.aemeasurable measurable_prefixRead
    ((measurable_restrictDist G.A).comp measurable_snd).aemeasurable
    ((measurable_restrictDist G.E).comp measurable_snd).aemeasurable hJoint (hf.comp hglue) hGraph'
  refine ⟨hB,g,hgm,?_⟩
  filter_upwards [hgAE,hPrefix] with x hx hy
  exact hx.trans hy

end IGBlueprint.Lib.N22_1
