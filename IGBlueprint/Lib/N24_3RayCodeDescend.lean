import IGBlueprint.Lib.N21_2GoodCode
import IGBlueprint.Lib.N21_2AeDescendPred
import IGBlueprint.Lib.N22_1AbsoluteRead

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib N20_0 N21_2

/-- An arbitrary almost-sure assertion can be descended through the
continuous plane-ray code to a countably distinguished record space.
The map itself may have only an a.e. measurable version. -/
theorem ae_map_continuous_plane_record {H : Type} [MeasurableSpace H] [MeasurableEq H]
    {P : Measure PlaneRay} [IsProbabilityMeasure P]
    (hc : ∀ᵐ e∂P,e∈planeCont)
    {F : PlaneRay→H} (hF : AEMeasurable F P) {A : H→Prop}
    (h : ∀ᵐ e∂P,A (F e)) : ∀ᵐ z∂P.map F,A z := by
  let Q := P.map encodePlane
  haveI : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff measurable_encodePlane.aemeasurable).2 inferInstance
  have hQP : Q.map decodePlane=P := by
    change (P.map encodePlane).map decodePlane=P
    rw [Measure.map_map measurable_decodePlane measurable_encodePlane]
    change P.map (fun e=>decodePlane (encodePlane e))=P
    rw [Measure.map_congr (hc.mono fun e he=>decodePlane_encode he),Measure.map_id']
  let F' := hF.mk F
  have hF'm := hF.measurable_mk
  have hA : ∀ᵐ e∂P,A (F' e) := by
    filter_upwards [h,hF.ae_eq_mk] with e he hEq
    change A (hF.mk F e)
    rwa [←hEq]
  have hAQ := ae_of_ae_map measurable_decodePlane.aemeasurable (hQP.symm ▸ hA)
  have hh := ae_map_pred_standard (P:=Q) (hF'm.comp measurable_decodePlane) hAQ
  have he : Q.map (F'∘decodePlane)=P.map F := by
    rw [←Measure.map_map hF'm measurable_decodePlane,hQP,Measure.map_congr hF.ae_eq_mk.symm]
  rwa [he] at hh

end IGBlueprint.Lib.N24_3
