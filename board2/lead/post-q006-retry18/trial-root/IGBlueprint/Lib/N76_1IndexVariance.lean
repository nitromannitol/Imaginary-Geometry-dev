import IGBlueprint.Lib.N76_1CircleIndex
import IGBlueprint.Lib.N76_1ProbeRegular
import IGBlueprint.Lib.N76_1ClosureMesh

/-! The Gaussian variance bound on the actual analytic metric index
class, using common source angle and independent target smoothing. -/

set_option autoImplicit false
noncomputable section

open Set Metric MeasureTheory ProbabilityTheory QuantumZipper LQGMetric GaussianLQG
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N76_1IndexVariance

open N76_1CircleIndex N76_1TargetSmooth N76_1TargetBuffer N76_1ProbeRegular N76_1CoupledProbe
  N76_1GaussianVariance N76_1ClosureMesh

/-- Exact physical test increment variance at a fixed lower chord scale. -/
theorem variance_le {U : Window} (hU : ZBAdmissible U) {R B a m : ℝ} {n : ℕ}
    (ha : 0<a) (hm : 0 < m) (x y : good U R B a m n) {D : ℝ} (hD : 0<D)
    (hsmall : D*(m*(1/2:ℝ)^n)≤1) (hdist : 2*dist x y≤D) :
    zeroGFFTestCov U (test ha x-test ha y) (test ha x-test ha y)≤14*Real.sqrt (D/(m*(1/2:ℝ)^n)) := by
  let d := m*(1/2:ℝ)^n
  have hd : 0<d := by dsimp [d];positivity
  let A := good U R B a m n
  have hB (x : A) (z : ℂ) (hz : ‖z‖=1) : ‖circleEval x.val z‖≤B := by
    let u : UnitCircle := ⟨z,by simpa [mem_sphere,dist_zero_right] using hz⟩
    change ‖circleEval x.val u.val‖≤B
    rw [circleEval_coe]
    simpa [mem_closedBall,dist_zero_right] using (x.property.2.1 u).1
  have hLow (x : A) (z w : ℂ) (hz : ‖z‖=1) (hw : ‖w‖=1) : d*‖z-w‖≤‖circleEval x.val z-circleEval x.val w‖ := by
    let u : UnitCircle := ⟨z,by simpa [mem_sphere,dist_zero_right] using hz⟩
    let v : UnitCircle := ⟨w,by simpa [mem_sphere,dist_zero_right] using hw⟩
    change d*‖u.val-v.val‖≤‖circleEval x.val u.val-circleEval x.val v.val‖
    rw [circleEval_coe,circleEval_coe]
    exact x.property.2.2.1 u v
  have hpair (z : ℂ) (hz : ‖z‖=1) :
      ‖circleEval x.val z-circleEval y.val z‖+|x.val.2-y.val.2|≤D := by
    let u : UnitCircle := ⟨z,by simpa [mem_sphere,dist_zero_right] using hz⟩
    change ‖circleEval x.val u.val-circleEval y.val u.val‖+|x.val.2-y.val.2|≤D
    rw [circleEval_coe,circleEval_coe]
    exact (curve_width_dist x.val y.val u).trans hdist
  obtain ⟨P,hP1,hP2,hdisp⟩ := exists_probe_coupling (measurable_circleEval x.val) (measurable_circleEval y.val)
    x.property.1.1 y.property.1.1 hpair
  have hμ (x : A) : IsProbabilityMeasure (weight volume (test ha x)) := by
    change IsProbabilityMeasure (weight volume (targetKernel x.val.2 ((circleUnif 0 1).map (circleEval x.val))))
    rw [←probe_law (measurable_circleEval x.val) x.property.1.1]
    letI : IsProbabilityMeasure base := base_probability
    infer_instance
  letI := hμ x
  letI := hμ y
  have hmass (x : A) : ∫ z,test ha x z=1 := targetKernel_integral x.property.1.1 _
  have hpos (x : A) (z : ℂ) : 0≤test ha x z := targetKernel_nonneg x.property.1.1 _ z
  have hreg (x : A) : IsRegular (weight volume (test ha x)) :=
    probe_regular (measurable_circleEval x.val) x.property.1.1 hd (hB x) (hLow x)
  have hball (x : A) (z : ℂ) (r : ℝ) (hr : 0<r) (_ : r≤1) :
      ((weight volume (test ha x)) (ball z r)).toReal≤(6/d)*r :=
    probe_ball (measurable_circleEval x.val) x.property.1.1 hd (hLow x) z hr
  exact covariance_bound hU (test ha x) (test ha y) (hmass x) (hmass y) (hpos x) (hpos y)
    (hreg x) (hreg y) hd hD hsmall (hball x) (hball y) hP1 hP2 hdisp

end IGBlueprint.Lib.N76_1IndexVariance

#print axioms IGBlueprint.Lib.N76_1IndexVariance.variance_le
