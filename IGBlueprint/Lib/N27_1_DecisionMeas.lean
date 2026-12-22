import IGBlueprint.Lib.N27_1Pieces

/-! Node 27.1, piece 5h: the wall decision is a measurable set. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1.Q025
open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 N25_6
open N29_1

namespace Items
namespace WallReadout
variable {k d : ℝ} {e : Side} {R : Reader} {A : Ang} {x : WallSample}

-- 5h
theorem decisionMeas (hr : correct WallU R) (ha : angles WallU A)
    (e : Side) (d : ℝ) : MeasurableSet {x : WallSample | decision R A e d x.1} := by
  have hT (m : ℕ) : Measurable fun v : Ray => R.T v m := (measurable_pi_apply m).comp hr.1
  have hp (f : Ray → ℝ) (hf : Measurable f) : Measurable fun v => pointR R v (f v) :=
    ((hr.2.1.comp (measurable_id.prodMk hf)).cexp).add_const _
  have hxr : Measurable fun v : Ray => xR R v := by
    have h (m : ℕ) : Measurable fun v => (pointR R v (R.T v m)).re :=
      Complex.measurable_re.comp (hp _ (hT m))
    exact (StronglyMeasurable.limUnder fun m => (h m).stronglyMeasurable).measurable
  have hxc : Measurable fun v : Ray => (xR R v : ℂ) := Complex.measurable_ofReal.comp hxr
  have hroom : Measurable fun v => room R v := by
    unfold room
    refine Measurable.forall fun m => Measurable.exists fun r =>
      measurable_const.and (Measurable.forall fun t => Measurable.imp ?_ ?_)
    · exact measurableSet_setOfPred.1 (measurableSet_lt measurable_const (hT m))
    · exact measurableSet_setOfPred.1
        (measurableSet_le (hp _ measurable_const).norm measurable_const)
  have hends : Measurable fun v => ends R v := by
    unfold ends
    refine Measurable.forall fun ε => Measurable.imp measurable_const
      (Measurable.exists fun m => Measurable.forall fun t => Measurable.imp ?_
        (Measurable.imp (Measurable.exists fun l => ?_) ?_))
    · exact measurableSet_setOfPred.1 (measurableSet_lt (hT m) measurable_const)
    · exact measurableSet_setOfPred.1 (measurableSet_lt measurable_const (hT l))
    · exact measurableSet_setOfPred.1
        (measurableSet_le ((hp _ measurable_const).dist hxc) measurable_const)
  have hidx (j : ℤ) : Measurable fun v => indexTest R A v j := by
    have h (m : ℕ) : MeasurableSet {v : Ray | Tendsto (fun l => A (v, R.T v m, R.T v l)) atTop
        (𝓝 (((xR R v : ℂ) - pointR R v (R.T v m)).arg + (j : ℝ) * fullTurn))} :=
      measurableSet_tendsto_fun
        (fun l => ha.1.comp (measurable_id.prodMk ((hT m).prodMk (hT l))))
        ((Complex.measurable_arg.comp (hxc.sub (hp _ (hT m)))).add_const _)
    unfold indexTest
    simp only [eventually_atTop]
    exact Measurable.exists fun N => Measurable.forall fun m =>
      Measurable.imp measurable_const (measurableSet_setOfPred.1 (h m))
  have hset : MeasurableSet {v : Ray | decision R A e d v} :=
    measurableSet_setOfPred.2 (hroom.and (hends.and
      ((measurableSet_setOfPred.1 (hxr (measurableSet_Ioo (a := -d) (b := d)))).and
        ((measurableSet_setOfPred.1 (measurableSet_lt hxr.abs measurable_const)).and
          (hidx _)))))
  exact measurable_fst hset

end WallReadout
end Items
end IGBlueprint.Lib.N27_1.Q025
