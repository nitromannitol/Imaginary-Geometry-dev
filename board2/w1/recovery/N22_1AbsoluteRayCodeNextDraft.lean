import IGBlueprint.Lib.N22_1AbsoluteExitLaw
import IGBlueprint.Lib.N22_1CompletedCenterRead
import IGBlueprint.Lib.N21_2PlaneCode

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N21_3 QuantumZipper.RS

/-- The absolute stopped ray has a sigma-finite continuous-path code
law, and decoding returns its exact ray marginal. -/
theorem absolute_ray_code {p : Seed} {V : Window} {J : Measure (PlaneRay×PlaneField)}
    (hJ : AbsoluteExitLaw p V J) {s : ℝ}
    (hvol : J.map (fun x=>centerValue x.1 p s)=volume) :
    let Q := J.map (encodePlane∘Prod.fst)
    SigmaFinite Q ∧ Q.map decodePlane=J.map Prod.fst := by
  intro Q
  have hDecode : Q.map decodePlane=J.map Prod.fst := by
    rw [show Q=J.map (encodePlane∘Prod.fst) from rfl,
      Measure.map_map measurable_decodePlane (measurable_encodePlane.comp measurable_fst)]
    apply Measure.map_congr
    filter_upwards [hJ.2.1] with x hx
    exact decodePlane_encode (continuous_stopped_plane hx.1 hx.2.1)
  have hRead : Q.map ((fun e=>centerValue e p s)∘decodePlane)=volume := by
    rw [←Measure.map_map (measurable_centerValue p s) measurable_decodePlane,hDecode,
      Measure.map_map (measurable_centerValue p s) measurable_fst]
    exact hvol
  refine ⟨?_,hDecode⟩
  apply SigmaFinite.of_map _ ((measurable_centerValue p s).comp measurable_decodePlane).aemeasurable
  rw [hRead]
  infer_instance

end IGBlueprint.Lib.N22_1
