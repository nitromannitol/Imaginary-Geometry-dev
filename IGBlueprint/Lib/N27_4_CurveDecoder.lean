import IGBlueprint.Lib.CurveRepMeasurable
import IGBlueprint.Lib.PathMeasurable
import Mathlib.MeasureTheory.Constructions.Polish.Basic

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology TopologicalSpace

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib.CurveBorel

attribute [local instance] sphMetric sph_secondCountable IGBlueprint.Lib.PathMeasurable.sph_borel

/-- A curve is a Borel function of the values of any raw parametrization at a fixed
countable set of times. -/
theorem exists_curve_decoder :
    ∃ (q : ℕ → unitInterval) (D : (ℕ → Sph) → Curve), Measurable D ∧
      ∀ c : RawCurve, D (fun n => c (q n)) = Curve.ofRaw c := by
  set q : ℕ → unitInterval := denseSeq unitInterval with hq
  set E : RawCurve → (ℕ → Sph) := fun c n => c (q n) with hEdef
  have hE : Continuous E := continuous_pi fun n => continuous_eval_const (q n)
  have hinj : Function.Injective E := by
    intro c d h
    have hcd : (c : unitInterval → Sph) = d :=
      Continuous.ext_on (denseRange_denseSeq unitInterval) c.continuous d.continuous
        (by
          rintro _ ⟨n, rfl⟩
          exact congrFun h n)
    exact DFunLike.coe_injective hcd
  haveI : PolishSpace RawCurve := inferInstance
  have hemb : MeasurableEmbedding E := hE.measurableEmbedding hinj
  obtain ⟨D, hD, hDE⟩ := hemb.exists_measurable_extend continuous_ofRaw.measurable
    (fun _ => ⟨Curve.ofRaw default⟩)
  exact ⟨q, D, hD, fun c => congrFun hDE c⟩

end IGBlueprint.Lib.N27_4
