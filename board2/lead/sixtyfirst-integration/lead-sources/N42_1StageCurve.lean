import IGBlueprint.Lib.PathMeasurable
import IGBlueprint.Lib.N1_2Axis
import IGBlueprint.Lib.N4_1Stage

/-! Borel versions of the actual finite directed stage prefixes and full
paths. These use the frozen Curve.ofFun and are valid at capacity zero. -/

set_option autoImplicit false
noncomputable section

open Set Topology MeasureTheory
open scoped NNReal Classical

namespace IGBlueprint.Lib.N42_1StageCurve

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

set_option maxHeartbeats 800000 in
/-- Read the regularized actual trace at a variable observed time. -/
theorem measurable_etaTime : Measurable fun p : Stage × ℝ≥0 => StageLaw.creg p.1.η p.2 := by
  have h (t : ℝ≥0) : Measurable fun a : Stage => StageLaw.creg a.η t :=
    (measurable_pi_apply t).comp (StageLaw.measurable_creg PathMeasurable.measurable_eta_at)
  exact (measurable_uncurry_of_continuous_of_measurable (fun a : Stage => StageLaw.continuous_creg a.η) h).comp
    measurable_swap

/-- The actual stopped path at any finite recorded duration, with a
continuous representative on all samples of the Borel code. -/
def rawSegment (p : Stage × ℝ≥0) : RawCurve :=
  ⟨fun u => pt (StageLaw.creg p.1.η ((p.2:ℝ)*(u:ℝ)).toNNReal),
    OnePoint.continuous_coe.comp ((StageLaw.continuous_creg _).comp
      (continuous_real_toNNReal.comp (continuous_subtype_val.const_mul _)))⟩

theorem measurable_rawSegment : Measurable rawSegment := by
  apply ContinuousMap.measurable_iff_eval.2
  intro u
  exact PathMeasurable.measurable_pt.comp (measurable_etaTime.comp
    (measurable_fst.prodMk (measurable_real_toNNReal.comp
      ((NNReal.continuous_coe.measurable.comp measurable_snd).mul_const (u:ℝ)))))

def segment (a : Stage) (t : ℝ≥0) : Curve := Curve.ofRaw (rawSegment (a,t))

theorem measurable_segment : Measurable fun p : Stage × ℝ≥0 => segment p.1 p.2 :=
  CurveBorel.continuous_ofRaw.measurable.comp measurable_rawSegment

theorem segment_eq (a : Stage) (t : ℝ≥0) (hη : Continuous a.η) : segment a t = a.segment t := by
  unfold segment Stage.segment
  congr 1
  ext u
  rw [N1_2.ofFun_spec (f := fun x : ℝ => pt (a.η ((t:ℝ)*x).toNNReal))
    (OnePoint.continuous_coe.comp (hη.comp
      (continuous_real_toNNReal.comp (continuous_id.const_mul (t:ℝ))))).continuousOn u]
  simp [rawSegment,StageLaw.creg_eq hη]

/-- Read the same full directed path including an infinite hold. -/
theorem path_eq (a : Stage) (ha : a.generated) : Curve.ofRaw (PathMeasurable.raw a) = a.path :=
  (PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated ha)).symm

end IGBlueprint.Lib.N42_1StageCurve

#print axioms IGBlueprint.Lib.N42_1StageCurve.measurable_segment
#print axioms IGBlueprint.Lib.N42_1StageCurve.segment_eq
