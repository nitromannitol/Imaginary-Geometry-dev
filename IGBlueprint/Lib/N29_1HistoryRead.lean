import IGBlueprint.Lib.N21_3Meas
import IGBlueprint.Lib.N24_5H

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N29_1
open IGBlueprint

abbrev History := ℝ → ℂ × ℝ × ℂ

/-- The circle history keeps the real driving lift at every nonnegative cut
once the angle at zero has been normalized. -/
def historyDriver (h : History) (s : ℝ) : ℝ :=
  Complex.arg (h 0).1+N21_3.liftInc (fun u => (h u).1) 0 s

/-- The unmarked path projection of the full history. -/
def historyCirclePair (h : History) : ℝ → ℂ × ℂ := fun u => ((h u).1,(h u).2.2)

theorem measurable_historyCirclePair : Measurable historyCirclePair := by
  refine measurable_pi_iff.2 fun u => ?_
  have hpi : Measurable fun h : History => h u := measurable_pi_apply u
  exact (measurable_fst.comp hpi).prodMk (measurable_snd.comp (measurable_snd.comp hpi))

set_option maxHeartbeats 1000000 in
theorem measurable_historyDriver (s : ℝ) : Measurable fun h : History => historyDriver h s := by
  have hpi : Measurable fun h : History => h 0 := measurable_pi_apply 0
  have harg : Measurable fun h : History => Complex.arg (h 0).1 :=
    Complex.measurable_arg.comp (measurable_fst.comp hpi)
  have hl := (N21_3.measurable_liftInc 0 s).comp measurable_historyCirclePair
  exact harg.add hl

theorem historyDriver_past {e : PlaneRay} (he : e.generated) (hN : e.normalized)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    historyDriver (e.past t) s = e.U s := by
  have ht : 0 ≤ t := hs.trans hst
  have hC : Continuous (fun u => e.U (min u t)) :=
    (N24_5.continuous_U_of_generated he).comp (continuous_id.min continuous_const)
  unfold historyDriver
  change Complex.arg (cis (e.U (min 0 t)))+
    N21_3.liftInc (fun u => cis (e.U (min u t))) 0 s = _
  rw [N21_3.liftInc_eq hC 0 hs,zero_add,min_eq_left ht,min_eq_left hst]
  change e.U 0 = Complex.arg (cis (e.U 0)) at hN
  rw [← hN]
  ring

end IGBlueprint.Lib.N29_1
