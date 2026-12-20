import IGBlueprint.Lib.N4_1ChartDrift
import IGBlueprint.Lib.N4_1ChartVelocity

/-! Cancellation at a regular time. Under the equivalent measure the
driver divided by √q has unit variance. The transformed drift contains
only the shared forces, with the square of the clock derivative factor. -/
set_option autoImplicit false
noncomputable section
open Metric
namespace IGBlueprint.Lib.N4_1

variable {ι : Type} [Fintype ι]

theorem matched_force_drift {q : ℝ} (hq : 0 < q) (b : ι → ℝ) (f : ℂ → ℂ)
    (w W : ℝ) (v V : ι → ℝ) (R a : ℝ)
    (ha : deriv f w = a) (hap : 0 < a) (hw : f w = W) (hv : ∀ i, f (v i) = V i)
    (hn : ∀ i, w ≠ v i) (hi : ∀ i, W ≠ V i) :
    a * Real.sqrt q * chartDrift q b f w (fun i => v i) R =
      (q / 2 - 3) * (deriv (deriv f) w).re +
      a * (∑ i, b i / (w - v i)) - a ^ 2 * (∑ i, b i / (W - V i)) + a * R := by
  have hn' : ∀ i, (w : ℂ) ≠ ↑(v i) := fun i => Complex.ofReal_injective.ne (hn i)
  have hi' : ∀ i, f w ≠ f (v i) := fun i => by
    rw [hw,hv]
    exact Complex.ofReal_injective.ne (hi i)
  rw [chartDrift_identity hq b f _ _ R a ha hap.ne' hn' hi',ha,hw]
  simp only [hv, Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re, Complex.re_sum,
    ← Complex.ofReal_sub, ← Complex.ofReal_pow, ← Complex.ofReal_div]
  rw [Finset.mul_sum, Finset.mul_sum, add_sub_assoc, ← Finset.sum_sub_distrib]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem chart_comp_cancel {q : ℝ} (hq : 0 < q) (b : ι → ℝ) (f : ℂ → ℂ)
    (w W : ℝ) (v V : ι → ℝ) (R a : ℝ)
    (ha : deriv f w = a) (hap : 0 < a) (hw : f w = W) (hv : ∀ i, f (v i) = V i)
    (hn : ∀ i, w ≠ v i) (hi : ∀ i, W ≠ V i)
    {r : ℝ} (hf : DifferentiableOn ℂ f (ball w r)) (hr : 0 < r) :
    (chartVelocity f w w).re / Real.sqrt q +
      a * (((∑ i, b i / (w - v i)) + R) / Real.sqrt q -
        chartDrift q b f w (fun i => v i) R) +
      Real.sqrt q * (deriv (deriv f) w).re / 2 =
      a ^ 2 * (∑ i, b i / (W - V i)) / Real.sqrt q := by
  have h := matched_force_drift hq b f w W v V R a ha hap hw hv hn hi
  have hne : deriv f w ≠ 0 := by rw [ha];exact Complex.ofReal_ne_zero.mpr hap.ne'
  rw [chartVelocity_driver hf hr hne,
    show (-3 : ℂ) = ((-3 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
  have hs := (Real.sqrt_pos.mpr hq).ne'
  field_simp
  linear_combination -2 * h + (deriv (deriv f) w).re * Real.sq_sqrt hq.le

end IGBlueprint.Lib.N4_1
