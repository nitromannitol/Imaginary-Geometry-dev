import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.CurveMeasCore

/-! Composition of a curve with a continuous map of the sphere is measurable. -/

namespace IGBlueprint.Lib.N79_1CurveMap
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel

theorem measurable_map_cont {Φ : Sph → Sph} (hΦ : Continuous Φ) : Measurable fun c : Curve => c.map Φ := by
  let R : RawCurve → RawCurve := fun f => ⟨fun s => Φ (f s), hΦ.comp f.continuous⟩
  have hR : Continuous R := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact hΦ.comp (continuous_eval.comp (continuous_fst.prodMk continuous_snd))
  have e : (fun c : Curve => c.map Φ) = fun c => Curve.ofRaw (R c.rep) := by
    funext c
    change Curve.ofFun (Φ ∘ c.run) = _
    unfold Curve.ofFun
    congr 1
    ext s
    rw [Lib.N1_2.ofFun_spec (hΦ.comp_continuousOn (Lib.N1_2.continuousOn_run c)) s]
    change Φ (c.run s) = Φ (c.rep s)
    rw [CurveMeas.run_rep c s.2]
  rw [e]
  exact (CurveBorel.continuous_ofRaw.comp hR).measurable.comp CurveRepMeasurable.measurable_rep

theorem measurableSet_traceIn {K : Set Sph} (hK : IsClosed K) : MeasurableSet {c : Curve | c.trace ⊆ K} :=
  (N17_2Chart.isClosed_traceIn hK).measurableSet

end
end IGBlueprint.Lib.N79_1CurveMap
