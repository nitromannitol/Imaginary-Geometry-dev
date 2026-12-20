import IGBlueprint.Lib.N24_5DCore

/-! Dilation of the whole-plane covariance on zero-mass tests.
Change variables in each integral separately. The diagonal is null
for the inner integral and the additive logarithm integrates to zero. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
namespace IGBlueprint.Lib.N24_4
open N24_5 SupercriticalConformalCovariance.ZBConformal

theorem dilated_potential {a : ℂ} (ha : a ≠ 0) {ψ : PlaneTest} (hψ : mass ψ = 0)
    (z : ℂ) :
    (∫ w, -Real.log ‖a * z - w‖ * push ha ψ w) = ∫ w, -Real.log ‖z-w‖ * ψ w := by
  have hc := integral_mul_confPushTest (bij_scale ha) ψ (fun w => -Real.log ‖a * z - w‖)
  refine hc.trans ?_
  let F := fun w : ℂ => -Real.log ‖z-w‖ * ψ w
  let G := fun w : ℂ => Real.log ‖a‖ * ψ w
  have hg : Integrable G :=
    (ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport).const_mul _
  have hz : (∫ w, G w) = 0 := by
    unfold G
    rw [integral_const_mul,show (∫ w, ψ w) = 0 from hψ,mul_zero]
  have he : (∫ w, -Real.log ‖a * z - a * w‖ * ψ w) = ∫ w, F w - G w := by
    apply integral_congr_ae
    filter_upwards [Measure.ae_ne volume z] with w hw
    unfold F G
    rw [← mul_sub,norm_mul,Real.log_mul (norm_ne_zero_iff.mpr ha)
      (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hw.symm))]
    ring
  rw [he]
  by_cases hf : Integrable F
  · rw [integral_sub hf hg,hz,sub_zero]
  · have hn : ¬ Integrable (fun w => F w - G w) := fun h =>
      hf (by simpa [Pi.sub_def,Pi.add_def] using h.add hg)
    exact (integral_undef hn).trans (integral_undef hf).symm

theorem planeCov_scale {a : ℂ} (ha : a ≠ 0) (φ : PlaneTest) {ψ : PlaneTest} (hψ : mass ψ = 0) :
    planeCov (push ha φ) (push ha ψ) = planeCov φ ψ := by
  have he (α β : PlaneTest) :
      planeCov α β = ∫ z, (∫ w, -Real.log ‖z-w‖ * β w) * α z := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    dsimp only
    rw [← integral_mul_const]
    exact integral_congr_ae (Filter.Eventually.of_forall fun w => mul_right_comm _ _ _)
  rw [he,he]
  have hc := integral_mul_confPushTest (bij_scale ha) φ
    (fun z => ∫ w, -Real.log ‖z-w‖ * push ha ψ w)
  refine hc.trans (integral_congr_ae (Filter.Eventually.of_forall fun z => ?_))
  exact congrArg (· * φ z) (dilated_potential ha hψ z)

end IGBlueprint.Lib.N24_4
