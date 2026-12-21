import IGBlueprint.Lib.N22_1AbsoluteRayCode
import LQGMetric.Field.StandardBorelRange

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N21_3

/-- Encode the actual ray while retaining the entire sampled plane
field. Decoding is an exact sigma-finite realization of the original
joint law in a standard Borel space. -/
theorem absolute_sample_code {p : Seed} {V : Window} {J : Measure (PlaneRay×PlaneField)}
    (hJ : AbsoluteExitLaw p V J) {s : ℝ}
    (hvol : J.map (fun x=>centerValue x.1 p s)=volume) :
    let Q := J.map (fun x=>(encodePlane x.1,x.2))
    SigmaFinite Q ∧ Q.map (fun x=>(decodePlane x.1,x.2))=J := by
  intro Q
  let D (x : PlaneCode×PlaneField) := (decodePlane x.1,x.2)
  have hD : Measurable D := (measurable_decodePlane.comp measurable_fst).prodMk measurable_snd
  have hE : Measurable (fun x : PlaneRay×PlaneField=>(encodePlane x.1,x.2)) :=
    (measurable_encodePlane.comp measurable_fst).prodMk measurable_snd
  have hDecode : Q.map D=J := by
    rw [show Q=J.map (fun x=>(encodePlane x.1,x.2)) from rfl,Measure.map_map hD hE]
    conv_rhs => rw [←Measure.map_id (μ:=J)]
    apply Measure.map_congr
    filter_upwards [hJ.2.1] with x hx
    exact Prod.ext (decodePlane_encode (continuous_stopped_plane hx.1 hx.2.1)) rfl
  have hRead : Q.map (((fun e=>centerValue e p s)∘Prod.fst)∘D)=volume := by
    rw [←Measure.map_map ((measurable_centerValue p s).comp measurable_fst) hD,hDecode]
    exact hvol
  refine ⟨?_,hDecode⟩
  apply SigmaFinite.of_map _ (((measurable_centerValue p s).comp measurable_fst).comp hD).aemeasurable
  rw [hRead]
  infer_instance

end IGBlueprint.Lib.N22_1
