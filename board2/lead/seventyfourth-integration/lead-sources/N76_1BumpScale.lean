import IGBlueprint.Lib.N76_1TargetDensity
import QuantumZipper.Proofs.LQG.GoodSample
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! The literal scaled mollifier is the pushforward of the one fixed
unit bump by multiplication by its positive smoothing width. -/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Metric Topology
open scoped ENNReal

namespace IGBlueprint.Lib.N76_1BumpScale

open N76_1CircleRead N76_1MollifierMass N76_1TargetDensity

/-- Exact pointwise scaling of the frozen mollifier formula. -/
theorem bump_scale {ε : ℝ} (hε : 0<ε) (z : ℂ) :
    scaledBump ε z=scaledBump 1 (ε⁻¹ • z)/ε^2 := by
  have he : z/(ε:ℂ)=ε⁻¹ • z := by rw [Complex.real_smul,Complex.ofReal_inv,div_eq_mul_inv,mul_comm]
  unfold scaledBump
  rw [he]
  simp only [Complex.ofReal_one,div_one,one_pow,mul_one,div_div]

/-- The scaling equality is an equality of probability measures, not
only a covariance comparison. -/
theorem bump_scale_law {ε : ℝ} (hε : 0<ε) :
    (weight volume (scaledBump 1)).map (fun z : ℂ=>ε • z)=weight volume (scaledBump ε) := by
  let μ := weight volume (scaledBump 1)
  let ν := weight volume (scaledBump ε)
  letI : IsProbabilityMeasure μ := bump_probability one_pos
  letI : IsProbabilityMeasure ν := bump_probability hε
  have hm : Measurable fun z : ℂ=>ε • z := measurable_const_smul ε
  letI : IsProbabilityMeasure (μ.map (fun z : ℂ=>ε • z)) := inferInstance
  ext A hA
  let f : ℂ→ℝ := A.indicator (fun _=>1)
  have hf : Measurable f := measurable_const.indicator hA
  have he (P : Measure ℂ) : ∫ z,f z∂P=(P A).toReal := by
    change (∫ z,A.indicator (fun _ : ℂ => (1 : ℝ)) z∂P)=_
    rw [integral_indicator hA,setIntegral_const,smul_eq_mul,mul_one,measureReal_def]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1
  change ((μ.map (fun z : ℂ=>ε • z)) A).toReal=(ν A).toReal
  rw [←he (μ.map (fun z : ℂ=>ε • z)),←he ν,integral_map hm.aemeasurable hf.aestronglyMeasurable]
  change (∫ z,f (ε • z)∂μ)=∫ z,f z∂ν
  unfold μ ν weight
  rw [QuantumZipper.GoodSample.integral_withDensity_ofReal (scaledBump_smooth 1).continuous.measurable
    (scaledBump_nonneg one_pos),QuantumZipper.GoodSample.integral_withDensity_ofReal (scaledBump_smooth ε).continuous.measurable (scaledBump_nonneg hε)]
  let F (z : ℂ) := scaledBump 1 z*f (ε • z)
  have hsc : (fun z=>scaledBump ε z*f z)=fun z=>F (ε⁻¹ • z)/ε^2 := by
    funext z
    rw [bump_scale hε]
    dsimp only [F]
    rw [smul_smul,mul_inv_cancel₀ hε.ne',one_smul]
    ring
  rw [hsc,integral_div,Measure.integral_comp_inv_smul_of_nonneg (volume : Measure ℂ) F hε.le,
    Complex.finrank_real_complex,smul_eq_mul]
  change (∫ z,F z)=(ε^2*(∫ z,F z))/ε^2
  field_simp [hε.ne']

/-- The shared unit bump has its entire mass in the closed unit disk. -/
theorem unit_bump_ae : ∀ᵐ u∂weight volume (scaledBump 1),‖u‖≤1 := by
  apply (ae_iff.2 ?_)
  change weight volume (scaledBump 1) {u | ¬ ‖u‖≤1}=0
  unfold weight
  change (volume.withDensity (fun z=>ENNReal.ofReal (scaledBump 1 z))) {u : ℂ | ‖u‖≤1}ᶜ=0
  rw [withDensity_apply _ (measurableSet_le measurable_norm measurable_const).compl]
  rw [←lintegral_zero]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem ((measurableSet_le measurable_norm measurable_const).compl)] with u hu
  rw [scaledBump_zero one_pos (lt_of_not_ge hu),ENNReal.ofReal_zero]

end IGBlueprint.Lib.N76_1BumpScale

#print axioms IGBlueprint.Lib.N76_1BumpScale.bump_scale
#print axioms IGBlueprint.Lib.N76_1BumpScale.bump_scale_law
#print axioms IGBlueprint.Lib.N76_1BumpScale.unit_bump_ae
