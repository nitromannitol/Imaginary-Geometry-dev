import IGBlueprint.Lib.N76_1TargetSmooth
import Mathlib.MeasureTheory.Group.Convolution

/-! The exact probability measure of the smooth target test is the law
of the image point plus the independent mollifier displacement. -/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Topology Metric
open scoped ENNReal

namespace IGBlueprint.Lib.N76_1TargetDensity

open N76_1TargetSmooth N76_1MollifierMass N76_1CircleRead

/-- The mollifier is a probability density for every positive width. -/
theorem bump_probability {ε : ℝ} (hε : 0<ε) : IsProbabilityMeasure (weight volume (scaledBump ε)) := by
  have hi : Integrable (scaledBump ε) := (scaledBump_smooth ε).continuous.integrable_of_hasCompactSupport (scaledBump_compact hε)
  refine ⟨?_⟩
  unfold weight
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ←ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (scaledBump_nonneg hε)),scaledBump_integral hε,ENNReal.ofReal_one]

/-- The target kernel represents the additive convolution with the
normalized mollifier measure, exactly and on every measurable set. -/
theorem target_density {ε : ℝ} (hε : 0<ε) (μ : Measure ℂ) [IsProbabilityMeasure μ] :
    μ ∗ (weight volume (scaledBump ε)) = weight volume (targetKernel ε μ) := by
  let ν := weight volume (scaledBump ε)
  letI : IsProbabilityMeasure ν := bump_probability hε
  let b := fun u : ℂ=>ENNReal.ofReal (scaledBump ε u)
  have hb : Measurable b := (scaledBump_smooth ε).continuous.measurable.ennreal_ofReal
  obtain ⟨M,hM⟩ := (show IsCompact (tsupport (scaledBump ε)) from scaledBump_compact hε).exists_bound_of_continuousOn (scaledBump_smooth ε).continuous.continuousOn
  have hi (w : ℂ) : Integrable (fun v=>scaledBump ε (w-v)) μ := by
    apply Integrable.of_bound ((scaledBump_smooth ε).continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable (max M 0)
    apply ae_of_all
    intro v
    change ‖scaledBump ε (w-v)‖ ≤ max M 0
    by_cases h : w-v∈tsupport (scaledBump ε)
    · exact (hM _ h).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport h,norm_zero]
      exact le_max_right _ _
  have hden (w : ℂ) : (∫⁻ v,b (w-v)∂μ)=ENNReal.ofReal (targetKernel ε μ w) :=
    (ofReal_integral_eq_lintegral_ofReal (hi w) (ae_of_all _ (fun v=>scaledBump_nonneg hε (w-v)))).symm
  ext A hA
  let f : ℂ→ℝ≥0∞ := A.indicator 1
  have hf : Measurable f := measurable_const.indicator hA
  have hg : Measurable (fun (p : ℂ × ℂ) =>b (p.2-p.1)*f p.2) :=
    (hb.comp (measurable_snd.sub measurable_fst)).mul (hf.comp measurable_snd)
  calc
    (μ ∗ ν) A = ∫⁻ w,f w∂(μ ∗ ν) := (lintegral_indicator_one hA).symm
    _ = ∫⁻ v,∫⁻ u,f (v+u)∂ν ∂μ := Measure.lintegral_conv hf
    _ = ∫⁻ v,∫⁻ u,b u*f (v+u)∂volume ∂μ := by
      apply lintegral_congr
      intro v
      exact lintegral_withDensity_eq_lintegral_mul volume hb (hf.comp (measurable_const.add measurable_id))
    _ = ∫⁻ v,∫⁻ w,b (w-v)*f w∂volume ∂μ := by
      apply lintegral_congr
      intro v
      have he := lintegral_add_right_eq_self (μ:=volume) (fun w : ℂ=>b (w-v)*f w) v
      simpa [add_comm v,Function.comp_def] using he
    _ = ∫⁻ w,∫⁻ v,b (w-v)*f w∂μ ∂volume := lintegral_lintegral_swap hg.aemeasurable
    _ = ∫⁻ w,ENNReal.ofReal (targetKernel ε μ w)*f w∂volume := by
      apply lintegral_congr
      intro w
      rw [lintegral_mul_const (μ:=μ) (f:=fun v : ℂ=>b (w-v)) (f w) (hb.comp (measurable_const.sub measurable_id)),hden]
    _ = ∫⁻ w,f w∂weight volume (targetKernel ε μ) :=
      (lintegral_withDensity_eq_lintegral_mul volume (targetKernel_smooth hε μ).continuous.measurable.ennreal_ofReal hf).symm
    _ = _ := lintegral_indicator_one hA

end IGBlueprint.Lib.N76_1TargetDensity

#print axioms IGBlueprint.Lib.N76_1TargetDensity.bump_probability
#print axioms IGBlueprint.Lib.N76_1TargetDensity.target_density
