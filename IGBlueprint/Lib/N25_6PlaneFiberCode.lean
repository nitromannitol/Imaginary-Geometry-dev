import IGBlueprint.Lib.N25_6CodedDisintegration
import IGBlueprint.Lib.N22_1AeMapSourceSigma
import IGBlueprint.Lib.N22_1AeMapContinuousSigma
import IGBlueprint.Lib.N22_1MarkedRecord

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N22_1 LQGMetric

def planeFieldCode {U : Window} (x : PlaneRay×Fld U) : PlaneCode×Fld U := (encodePlane x.1,x.2)

def planeFieldDecode {U : Window} (x : PlaneCode×Fld U) : PlaneRay×Fld U := (decodePlane x.1,x.2)

theorem measurable_planeFieldCode {U : Window} : Measurable (planeFieldCode (U:=U)) :=
  (measurable_encodePlane.comp measurable_fst).prodMk measurable_snd

theorem measurable_planeFieldDecode {U : Window} : Measurable (planeFieldDecode (U:=U)) :=
  (measurable_decodePlane.comp measurable_fst).prodMk measurable_snd

theorem planeFieldDecode_code {U : Window} {x : PlaneRay×Fld U} (hx : x.1∈planeCont) :
    planeFieldDecode (planeFieldCode x)=x := Prod.ext (decodePlane_encode hx) rfl

/-- The continuous-path standard Borel code is a sigma-finite source
for the original sample whenever the latter is sigma-finite. -/
theorem planeField_code_law {U : Window} {P : Measure (PlaneRay×Fld U)}
    (hc : ∀ᵐ x∂P,x.1∈planeCont) [SigmaFinite P] :
    (P.map planeFieldCode).map planeFieldDecode=P ∧ SigmaFinite (P.map planeFieldCode) := by
  have hLaw : (P.map planeFieldCode).map planeFieldDecode=P := by
    rw [Measure.map_map measurable_planeFieldDecode measurable_planeFieldCode,
      Measure.map_congr (show planeFieldDecode∘planeFieldCode=ᵐ[P] id from
        hc.mono fun _ hx=>planeFieldDecode_code hx),Measure.map_id]
  exact ⟨hLaw,SigmaFinite.of_map _ measurable_planeFieldDecode.aemeasurable (hLaw.symm ▸ inferInstance)⟩

/-- An arbitrary assertion about the ray can descend from a
continuous path-and-field law by its actual standard Borel code. -/
theorem ae_ray_of_pair {U : Window} {P : Measure (PlaneRay×Fld U)}
    [SigmaFinite P] (hc : ∀ᵐ x∂P,x.1∈planeCont) {A : PlaneRay→Prop}
    (h : ∀ᵐ x∂P,A x.1) : ∀ᵐ e∂P.map Prod.fst,A e := by
  obtain ⟨hLaw,hFin⟩ := planeField_code_law hc
  letI : SigmaFinite (P.map planeFieldCode) := hFin
  letI : StandardBorelSpace (PlaneCode×Fld U) := StandardBorelSpace.prod
  let R := Prod.fst∘(planeFieldDecode (U:=U))
  have hr : Measurable R := measurable_fst.comp measurable_planeFieldDecode
  have hR : ∀ᵐ z∂P.map planeFieldCode,R z∈planeCont := ae_of_all _ fun z=>decodePlane_cont z.1
  have hA : ∀ᵐ z∂P.map planeFieldCode,A (R z) :=
    ae_of_ae_map measurable_planeFieldDecode.aemeasurable (hLaw.symm ▸ h)
  rw [←hLaw,Measure.map_map measurable_fst measurable_planeFieldDecode]
  exact ae_map_continuous_ray_sigmaFinite hr.aemeasurable hR hA

/-- The marked clock and continuous prefix have an exact standard
Borel code, preserving the complete observed history. -/
def historyCode (z : MarkedHistory) : ℝ×PlaneCode := (z.1,encodePlane z.2)

def historyDecode (z : ℝ×PlaneCode) : MarkedHistory := (z.1,decodePlane z.2)

theorem measurable_historyCode : Measurable historyCode :=
  measurable_fst.prodMk (measurable_encodePlane.comp measurable_snd)

theorem measurable_historyDecode : Measurable historyDecode :=
  measurable_fst.prodMk (measurable_decodePlane.comp measurable_snd)

theorem historyDecode_code {z : MarkedHistory} (hz : z.2∈planeCont) :
    historyDecode (historyCode z)=z := Prod.ext rfl (decodePlane_encode hz)

theorem sigmaFinite_historyCode {P : Measure MarkedHistory} [SigmaFinite P]
    (hc : ∀ᵐ z∂P,z.2∈planeCont) : SigmaFinite (P.map historyCode) := by
  apply SigmaFinite.of_map _ measurable_historyDecode.aemeasurable
  rw [Measure.map_map measurable_historyDecode measurable_historyCode,
    Measure.map_congr (show historyDecode∘historyCode=ᵐ[P] id from
      hc.mono fun _ hz=>historyDecode_code hz),Measure.map_id]
  infer_instance

/-- Arbitrary assertions on a standard Borel read of the coded
continuous experiment descend to its observation marginal. -/
theorem ae_read_of_plane_pair {U : Window} {P : Measure (PlaneRay×Fld U)} [SigmaFinite P]
    (hc : ∀ᵐ x∂P,x.1∈planeCont) {Z : Type} [MeasurableSpace Z] [MeasurableEq Z]
    {A : PlaneRay×Fld U→Z} (hA : AEMeasurable A P) {R : Z→Prop}
    (h : ∀ᵐ x∂P,R (A x)) : ∀ᵐ z∂P.map A,R z := by
  obtain ⟨hLaw,hFin⟩ := planeField_code_law hc
  letI : SigmaFinite (P.map planeFieldCode) := hFin
  letI : StandardBorelSpace (PlaneCode×Fld U) := StandardBorelSpace.prod
  let A' := A∘(planeFieldDecode (U:=U))
  have hA' : AEMeasurable A' (P.map planeFieldCode) :=
    (hLaw.symm ▸ hA).comp_measurable measurable_planeFieldDecode
  have hR' : ∀ᵐ x∂P.map planeFieldCode,R (A' x) :=
    ae_of_ae_map measurable_planeFieldDecode.aemeasurable (hLaw.symm ▸ h)
  have h := ae_map_pred_source_sigmaFinite hA'.measurable_mk
    (p:=R) (by filter_upwards [hR',hA'.ae_eq_mk] with x hx he; rwa [←he])
  rw [Measure.map_congr hA'.ae_eq_mk.symm,←AEMeasurable.map_map_of_aemeasurable
    (hLaw.symm ▸ hA) measurable_planeFieldDecode.aemeasurable,hLaw] at h
  exact h

end IGBlueprint.Lib.N25_6
