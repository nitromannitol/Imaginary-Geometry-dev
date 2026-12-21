import QuantumZipper.Proofs.Loewner.TwoPoint
import QuantumZipper.Proofs.GFF.CircleMeanValue
import Mathlib.MeasureTheory.Measure.Prod

/-! Uniform small-ball bound for image-circle measures even after
independent target smoothing. The lower chord estimate is applied only
to two points with the same smoothing translation. -/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Topology Metric Filter
open scoped ENNReal Real

namespace IGBlueprint.Lib.N76_1ProbeMass

open QuantumZipper

/-- Existing angular arc estimate, normalized to a probability law. -/
theorem unitCircle_ball_le (z : ℂ) {R : ℝ} (hR : 0≤R) :
    circleUnif 0 1 (closedBall z R)≤ENNReal.ofReal (3*R) := by
  rw [circleUnif,Measure.smul_apply,smul_eq_mul,
    Measure.map_apply (measurable_circleMap 0 1) measurableSet_closedBall,
    Measure.restrict_apply (measurable_circleMap 0 1 measurableSet_closedBall)]
  have he : circleMap 0 1 ⁻¹' closedBall z R ∩ Ico 0 (2*π)=
      {θ : ℝ | θ∈Ico 0 (2*π) ∧ ‖circleMap 0 1 θ-z‖≤R} := by
    ext θ
    simp [mem_closedBall,dist_eq_norm,and_comm]
  rw [he]
  calc
    _ ≤ (ENNReal.ofReal (2*π))⁻¹*ENNReal.ofReal (6*π*R/1) :=
      by
        gcongr
        exact TwoPoint.volume_arc_le 0 z (show (0:ℝ)<1 by norm_num) R
    _ = ENNReal.ofReal (3*R) := by
      rw [←ENNReal.ofReal_inv_of_pos (by positivity : 0<2*π),←ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp [Real.pi_ne_zero]
      ring

/-- Restricting to one translated fiber of the smoothing mixture reduces
the preimage of the test ball to a single small ball on the unit circle. -/
theorem fiber_ball_le {M : ℂ → ℂ} {m : ℝ} (hm : 0 < m)
    (hLower : ∀ z w : ℂ,‖z‖=1 → ‖w‖=1 → m*‖z-w‖≤‖M z-M w‖)
    (c y : ℂ) {q : ℝ} (hq : 0≤q) :
    circleUnif 0 1 {z | ‖M z+c-y‖≤q}≤ENNReal.ofReal (6*q/m) := by
  let E : Set ℂ := {z | ‖z‖=1 ∧ ‖M z+c-y‖≤q}
  have hae : ∀ᵐ z∂circleUnif 0 1,‖z‖=1 := by
    simpa using CircleMV.ae_circleUnif 0 1
  rcases E.eq_empty_or_nonempty with he|⟨w,hw,hwq⟩
  · have hz : ∀ᵐ z∂circleUnif 0 1,z∉{z | ‖M z+c-y‖≤q} := by
      filter_upwards [hae] with z hz
      intro h
      have hz' : z∈E := ⟨hz,h⟩
      rw [he] at hz'
      exact hz'.elim
    rw [measure_eq_zero_iff_ae_notMem.2 hz]
    exact zero_le
  · have hsub : ∀ᵐ z∂circleUnif 0 1,z∈{z | ‖M z+c-y‖≤q} → z∈closedBall w (2*q/m) := by
      filter_upwards [hae] with z hz hqz
      have hqz' : ‖M z+c-y‖≤q := hqz
      have ht := hLower z w hz hw
      have htri : ‖M z-M w‖≤2*q := by
        calc
          _ = ‖(M z+c-y)-(M w+c-y)‖ := by congr 1; ring
          _ ≤ ‖M z+c-y‖+‖M w+c-y‖ := norm_sub_le _ _
          _ ≤ _ := by linarith
      apply mem_closedBall.2
      rw [dist_eq_norm,le_div_iff₀ hm]
      nlinarith
    exact (measure_mono_ae hsub).trans (by
      convert unitCircle_ball_le w (R:=2*q/m) (by positivity) using 1
      congr 1
      ring)

/-- Every smoothing mixture of such an image circle has small-ball mass
bounded linearly in the radius. The estimate is uniform over the full
probability law of the common translation and includes zero smoothing. -/
theorem mixture_ball_le {M : ℂ → ℂ} (hM : Measurable M) {m : ℝ} (hm : 0 < m)
    (hLower : ∀ z w : ℂ,‖z‖=1 → ‖w‖=1 → m*‖z-w‖≤‖M z-M w‖)
    (μ : Measure ℂ) [IsProbabilityMeasure μ] (y : ℂ) {q : ℝ} (hq : 0≤q) :
    ((μ.prod (circleUnif 0 1)).map (fun p : ℂ × ℂ=>M p.2+p.1)) (closedBall y q)≤
      ENNReal.ofReal (6*q/m) := by
  let F (p : ℂ × ℂ) := M p.2+p.1
  have hF : Measurable F := (hM.comp measurable_snd).add measurable_fst
  rw [Measure.map_apply hF measurableSet_closedBall,Measure.prod_apply (hF measurableSet_closedBall)]
  calc
    _ ≤ ∫⁻ c,ENNReal.ofReal (6*q/m)∂μ := by
      apply lintegral_mono
      intro c
      have he : Prod.mk c ⁻¹' (F ⁻¹' closedBall y q) = {z | ‖M z+c-y‖≤q} := by
        ext z
        simp [F,mem_closedBall,dist_eq_norm]
      change circleUnif 0 1 (Prod.mk c ⁻¹' (F ⁻¹' closedBall y q))≤ENNReal.ofReal (6*q/m)
      rw [he]
      exact fiber_ball_le hm hLower c y hq
    _ = _ := by simp

end IGBlueprint.Lib.N76_1ProbeMass

#print axioms IGBlueprint.Lib.N76_1ProbeMass.unitCircle_ball_le
#print axioms IGBlueprint.Lib.N76_1ProbeMass.fiber_ball_le
#print axioms IGBlueprint.Lib.N76_1ProbeMass.mixture_ball_le
