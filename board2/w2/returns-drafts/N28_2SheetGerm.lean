import IGBlueprint.Lib.N28_2HelperCalibration
import IGBlueprint.Lib.N29_1Z

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- Two marked logarithm sheets at the same physical point agree
on a smaller disk around that point. -/
theorem sheet_eq_near {l j : Sheet} {O V : Window} {z : ℂ}
    (hl : l.«over» O) (hj : j.«over» V) (hzO : z ∈ points O) (hzV : z ∈ points V)
    (hseed : l.z = j.z) (hmark : l.log z = j.log z) :
    ∀ᶠ w in 𝓝 z, w ∈ points O ∧ w ∈ points V ∧ l.log w = j.log w := by
  have hO : points O ∈ 𝓝 z := O.isOpen.mem_nhds hzO
  have hV : points V ∈ 𝓝 z := V.isOpen.mem_nhds hzV
  have hlc : ContinuousAt l.log z := ((hl.1 z hzO).continuousWithinAt).continuousAt hO
  have hjc : ContinuousAt j.log z := ((hj.1 z hzV).continuousWithinAt).continuousAt hV
  have hln : ∀ᶠ w in 𝓝 z, l.log w ∈ ball (l.log z) 1 := hlc.eventually (ball_mem_nhds _ zero_lt_one)
  have hjn : ∀ᶠ w in 𝓝 z, j.log w ∈ ball (l.log z) 1 := hjc.eventually (by
    rw [hmark]; exact ball_mem_nhds _ zero_lt_one)
  filter_upwards [hO,hV,hln,hjn] with w hwO hwV hwL hwJ
  refine ⟨hwO,hwV,N29_1.exp_injOn_ball (l.log z) hwL hwJ ?_⟩
  rw [hl.2 w hwO,hj.2 w hwV,hseed]

/-- The same local identity applies to the actual regularized field
on every smaller window with matching sheet values. -/
theorem sheet_field_eq {l j : Sheet} {W O V U : Window} {p : Seed} {h : Fld U}
    (hl : l.«over» O) (hj : j.«over» V) (hWO : W ≤ O) (hWV : W ≤ V)
    (he : ∀ z ∈ points W, l.log z = j.log z) :
    l.field W p h = j.field W p h := by
  have hli : ContinuousOn (l.insertion p) (points W) := by
    unfold Sheet.insertion
    exact (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn (hl.1.continuousOn.mono hWO))).sub
      (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn (hl.1.continuousOn.mono hWO)))
  have hji : ContinuousOn (j.insertion p) (points W) := by
    unfold Sheet.insertion
    exact (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn (hj.1.continuousOn.mono hWV))).sub
      (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn (hj.1.continuousOn.mono hWV)))
  unfold Sheet.field
  congr 1
  apply N4_1.regular_congr (hli.locallyIntegrableOn W.isOpen.measurableSet) (hji.locallyIntegrableOn W.isOpen.measurableSet)
  intro z hz
  unfold Sheet.insertion
  rw [he z hz]

end IGBlueprint.Lib.N28_2
