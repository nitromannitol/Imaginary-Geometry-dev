import IGBlueprint.Lib.N25_5BankKernel
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

/-! The conditional distribution kernel's countably many rational
characters identify scalar Gaussian laws and their second moments. This
argument is pathwise and requires no uniform integrability of a random
variance. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal
open IGBlueprint LQGMetric

namespace IGBlueprint.Lib.N25_5BankKernelMoment

/-- Rational characters of a probability measure determine the centered
Gaussian law, including its genuine square moment. -/
theorem sqMoment_of_rat_char {α : Type} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {X : α → ℝ} (hX : Measurable X) {v : ℝ} (hv : 0 ≤ v)
    (h : ∀ q : ℚ, (∫ x, cis ((q : ℝ)*X x) ∂μ) = charGaussian 0 ((q : ℝ)^2*v)) :
    Integrable (fun x => (X x)^2) μ ∧ (∫ x, (X x)^2 ∂μ) = v := by
  let ν : Measure ℝ := μ.map X
  haveI : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 inferInstance
  let w : ℝ≥0 := ⟨v,hv⟩
  have hrat (q : ℚ) : charFun ν (q : ℝ) = charFun (gaussianReal 0 w) (q : ℝ) := by
    rw [charFun_apply_real,integral_map hX.aemeasurable (by fun_prop),charFun_gaussianReal]
    simp_rw [← Complex.ofReal_mul]
    change (∫ x, cis ((q : ℝ)*X x) ∂μ) = _
    rw [h q,charGaussian]
    congr 1
    rw [show (w : ℂ) = (v : ℂ) from rfl]
    simp only [Complex.ofReal_zero,mul_zero,zero_sub,Complex.ofReal_mul,Complex.ofReal_pow]
    ring
  have hν : ν = gaussianReal 0 w := by
    apply Measure.ext_of_charFun
    exact Rat.denseRange_cast.equalizer continuous_charFun continuous_charFun (funext hrat)
  have hmem : MemLp id 2 ν := by rw [hν]; exact memLp_id_gaussianReal 2
  have hsq : Integrable (fun x : ℝ => x^2) ν := hmem.integrable_sq
  refine ⟨(integrable_map_measure (by fun_prop : AEStronglyMeasurable (fun x : ℝ => x^2) ν) hX.aemeasurable).1 hsq,?_⟩
  rw [← integral_map hX.aemeasurable (by fun_prop : AEStronglyMeasurable (fun x : ℝ => x^2) ν)]
  change (∫ y, y^2 ∂ν) = v
  rw [hν]
  have he := variance_of_integral_eq_zero (μ := gaussianReal 0 w) (X := fun x : ℝ => x)
    measurable_id.aemeasurable (integral_id_gaussianReal (μ := 0) (v := w))
  rw [variance_fun_id_gaussianReal] at he
  exact he.symm

end IGBlueprint.Lib.N25_5BankKernelMoment
