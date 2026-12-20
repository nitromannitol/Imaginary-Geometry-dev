import IGBlueprint.Fields
import LQGMetric.Field.Measurable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Logic.Equiv.List

/-! A conditional characteristic identity proved separately on fixed tests
becomes simultaneous for all finite real combinations of the countable
observation tests. Only the rational coefficients enter the null set. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Complex
namespace IGBlueprint.Lib.N4_1

private theorem finite_character_continuous {U : Window} {ι : Type*} (J : Finset ι)
    (φ : ι → Test U) (μ : Measure (Fld U)) [IsFiniteMeasure μ] :
    Continuous (fun v : J → ℝ => ∫ T, cexp (I * ((∑ j : J, v j * T (φ j) : ℝ) : ℂ)) ∂μ) := by
  let f (v : J → ℝ) (T : Fld U) := cexp (I * ((∑ j : J, v j * T (φ j) : ℝ) : ℂ))
  have hm (v : J → ℝ) : Measurable (f v) := Complex.measurable_exp.comp (measurable_const.mul
    (Complex.measurable_ofReal.comp (Finset.measurable_sum _ fun j _ =>
      measurable_const.mul (LQGMetric.measurable_distOn_apply (φ j)))))
  have hc (T : Fld U) : Continuous (fun v => f v T) := by unfold f; fun_prop
  change Continuous (fun v => ∫ T, f v T ∂μ)
  rw [continuous_iff_seqContinuous]
  intro s v hs
  refine tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => (hm (s n)).aestronglyMeasurable) (integrable_const _)
    (fun n => Eventually.of_forall fun T => ?_) (Eventually.of_forall fun T => ((hc T).tendsto v).comp hs)
  unfold f
  rw [Complex.norm_exp_I_mul_ofReal]

/-- Countable rational identities hold simultaneously and extend to real
coefficients by continuity of the integrated characters and Gaussian form. -/
theorem ae_finite_gaussian_characters {S ι : Type*} [MeasurableSpace S] [Countable ι]
    {U : Window} (φ : ι → Test U) {ρ : Measure S}
    (ν : S → Measure (Fld U)) (hν : ∀ c, IsProbabilityMeasure (ν c))
    (m : S → ι → ℝ) (C : S → ι → ι → ℝ)
    (h : ∀ (J : Finset ι) (v : J → ℚ), ∀ᵐ c ∂ρ,
      (∫ T, cexp (I * ((∑ j : J, (v j : ℝ) * T (φ j) : ℝ) : ℂ)) ∂ν c) =
        charGaussian (∑ j : J, (v j : ℝ) * m c j)
          (∑ i : J, ∑ j : J, (v i : ℝ) * (v j : ℝ) * C c i j)) :
    ∀ᵐ c ∂ρ, ∀ (J : Finset ι) (v : J → ℝ),
      (∫ T, cexp (I * ((∑ j : J, v j * T (φ j) : ℝ) : ℂ)) ∂ν c) =
        charGaussian (∑ j : J, v j * m c j) (∑ i : J, ∑ j : J, v i * v j * C c i j) := by
  filter_upwards [ae_all_iff.2 fun J => ae_all_iff.2 fun v => h J v] with c hc
  intro J v
  haveI := hν c
  have hF := finite_character_continuous J φ (ν c)
  have hG : Continuous (fun v : J → ℝ => charGaussian (∑ j : J, v j * m c j)
      (∑ i : J, ∑ j : J, v i * v j * C c i j)) := by unfold charGaussian; fun_prop
  have hd : DenseRange (fun u : J → ℚ => fun j => (u j : ℝ)) :=
    DenseRange.piMap (fun _ => Rat.denseRange_cast)
  exact congrFun (hd.equalizer hF hG (funext (hc J))) v

end IGBlueprint.Lib.N4_1
