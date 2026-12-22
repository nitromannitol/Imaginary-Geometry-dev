import IGBlueprint.Lib.N27_1_TubePoints
import IGBlueprint.Lib.N27_1_DirectInside
import IGBlueprint.Lib.N17_2Window
import IGBlueprint.Lib.N1_1LiftMeas
import IGBlueprint.Lib.N3_2ChartGraph
import IGBlueprint.Lib.PathMeasurable
import IGBlueprint.Lib.N27_1_StayGraph

/-! 27.1: the graph of first landings is Borel. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

def hitGraph : Set ((HitCode × C(ℝ, Sph)) × ℝ × ℝ) :=
  {x | x.2.1 ∈ Ioc (0 : ℝ) 1 ∧ x.2.2 ∈ hitJ x.1.1 ∧
    x.1.2 x.2.1 = realPt x.2.2 ∧ staysTube x.1.1 x.1.2 x.2.1}

theorem FirstHitSet  :
    MeasurableSet hitGraph := by
  have h1 : MeasurableSet {x : (HitCode × C(ℝ, Sph)) × ℝ × ℝ | x.2.1 ∈ Ioc (0 : ℝ) 1} :=
    measurableSet_Ioc.preimage (measurable_fst.comp measurable_snd)
  have h2 : MeasurableSet {x : (HitCode × C(ℝ, Sph)) × ℝ × ℝ | x.2.2 ∈ hitJ x.1.1} := by
    have hc : Measurable (fun x : (HitCode × C(ℝ, Sph)) × ℝ × ℝ => x.1.1.1) := by fun_prop
    have hr : Measurable (fun x : (HitCode × C(ℝ, Sph)) × ℝ × ℝ => x.1.1.2.2) := by fun_prop
    have hx : Measurable (fun x : (HitCode × C(ℝ, Sph)) × ℝ × ℝ => x.2.2) := by fun_prop
    exact (measurableSet_lt (hc.sub hr) hx).inter (measurableSet_lt hx (hc.add hr))
  have h3 : MeasurableSet {x : (HitCode × C(ℝ, Sph)) × ℝ × ℝ | x.1.2 x.2.1 = realPt x.2.2} := by
    have hc : Continuous (fun x : (HitCode × C(ℝ, Sph)) × ℝ × ℝ => x.1.2 x.2.1) :=
      continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk
        (continuous_fst.comp continuous_snd))
    have hr : Continuous (fun x : (HitCode × C(ℝ, Sph)) × ℝ × ℝ => realPt x.2.2) :=
      OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp
        (continuous_snd.comp continuous_snd))
    exact (isClosed_eq hc hr).measurableSet
  have h4 : MeasurableSet {x : (HitCode × C(ℝ, Sph)) × ℝ × ℝ | staysTube x.1.1 x.1.2 x.2.1} := by
    have hm : Measurable (fun x : (HitCode × C(ℝ, Sph)) × ℝ × ℝ => (x.1.1, x.1.2, x.2.1)) := by
      fun_prop
    exact StayGraph.preimage hm
  exact h1.inter (h2.inter (h3.inter h4))

end IGBlueprint.Lib.N27_1
