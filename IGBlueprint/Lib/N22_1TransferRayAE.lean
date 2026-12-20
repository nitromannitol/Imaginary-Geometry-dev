import IGBlueprint.Lib.N22_1AeMapSourceSigma
import LQGMetric.Field.StandardBorelRange

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N20_0 N21_2

/-- Transfer a pathwise assertion, including an assertion containing
an arbitrary geometric predicate, across equal continuous-ray
marginals. -/
theorem ae_transfer_ray_predicate {P Q : Measure (PlaneRay×PlaneField)}
    [SigmaFinite P] (hCont : ∀ᵐ x∂P,x.1∈planeCont)
    (hLaw : P.map Prod.fst=Q.map Prod.fst)
    {A : PlaneRay→Prop} (hA : ∀ᵐ x∂P,A x.1) :
    ∀ᵐ x∂Q,A x.1 := by
  let E (x : PlaneRay×PlaneField) := (encodePlane x.1,x.2)
  let D (x : PlaneCode×PlaneField) : PlaneRay×PlaneField := (decodePlane x.1,x.2)
  let B := P.map E
  have hE : Measurable E := (measurable_encodePlane.comp measurable_fst).prodMk measurable_snd
  have hD : Measurable D := (measurable_decodePlane.comp measurable_fst).prodMk measurable_snd
  have hBD : B.map D=P := by
    rw [show B=P.map E from rfl,Measure.map_map hD hE]
    conv_rhs => rw [←Measure.map_id (μ:=P)]
    apply Measure.map_congr
    filter_upwards [hCont] with x hx
    exact Prod.ext (decodePlane_encode hx) rfl
  haveI : SigmaFinite B := by apply SigmaFinite.of_map _ hD.aemeasurable;rw [hBD];infer_instance
  have hRay : B.map (Prod.fst∘D)=P.map Prod.fst := by rw [←Measure.map_map measurable_fst hD,hBD]
  have h := ae_map_continuous_ray_sigmaFinite (measurable_fst.comp hD).aemeasurable
    (ae_of_ae_map hD.aemeasurable (hBD.symm ▸ hCont)) (ae_of_ae_map hD.aemeasurable (hBD.symm ▸ hA))
  rw [hRay,hLaw] at h
  exact ae_of_ae_map measurable_fst.aemeasurable h

end IGBlueprint.Lib.N22_1
