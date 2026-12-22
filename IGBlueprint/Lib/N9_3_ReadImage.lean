import IGBlueprint.Bands
import IGBlueprint.Lib.N9_2
import IGBlueprint.Lib.N10_1Tail
import IGBlueprint.Lib.N10_1MarkedTail
import IGBlueprint.Lib.N10_2Ext
import IGBlueprint.Lib.N5_4Mirror
import IGBlueprint.Lib.N25_1ZeroOnly
import IGBlueprint.Lib.N25_2Dual
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N7_3OnePass
import IGBlueprint.Lib.N4_6RandomMap

/-! 9.3/28. Borel reading of the image of a stage path. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N9_3

open IGBlueprint IGBlueprint.Lib

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

theorem ReadImage :
    ∃ R : SphereMap × Stage → Curve, Measurable R ∧
    ∀ f : SphereMap, ContinuousOn f (closure half) → ∀ a : Stage, a.generated →
      R (f,a) = a.path.map f := by
  obtain ⟨T, hT, hTe⟩ := N7_3OnePass.exists_chart_code
  refine ⟨fun p => Curve.ofRaw (N4_6RandomMap.rawImage (T p.1)
    (Curve.ofRaw (PathMeasurable.raw p.2))), ?_, fun f hf a ha => ?_⟩
  · exact CurveBorel.continuous_ofRaw.measurable.comp
      ((N4_6RandomMap.measurable_rawImage (K := closure half) isClosed_closure.isCompact
        ⟨pole, N17_2Chart.pole_mem⟩).comp
        ((hT.comp measurable_fst).prodMk (PathMeasurable.measurable_path'.comp measurable_snd)))
  · have e : Curve.ofRaw (PathMeasurable.raw a) = a.path :=
      (PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated ha)).symm
    simp only [e]
    exact N4_6RandomMap.rawImage_eq isClosed_closure.isCompact hf (hTe f hf)
      (N7_3Geometry.path_in_closure_half ha)

end IGBlueprint.Lib.N9_3
