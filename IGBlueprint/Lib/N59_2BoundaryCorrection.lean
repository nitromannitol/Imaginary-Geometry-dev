import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.MetricSpace.Basic

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
namespace IGBlueprint.Lib.N59_2

/-- A vanishing uniform correction on the support of a family with bounded
L¹ mass contributes a vanishing literal read. -/
theorem boundary_correction_zero {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {a φ : ℕ → X → ℝ} {K : ℕ → Set X} {B : ℝ}
    (hB : 0≤B) (hφ : ∀ n, Integrable (φ n) μ)
    (hs : ∀ n, Function.support (φ n)⊆K n)
    (hm : ∀ n, (∫ x, |φ n x| ∂μ) ≤ B)
    (ha : ∀ n, Integrable (fun x => a n x*φ n x) μ)
    (hsmall : ∀ ε>0, ∀ᶠ n in atTop, ∀ x∈K n, |a n x|≤ε) :
    Tendsto (fun n => ∫ x,a n x*φ n x ∂μ) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := ε/(2*(B+1))
  have hδ : 0<δ := by dsimp [δ]; positivity
  filter_upwards [hsmall δ hδ] with n hn
  rw [Real.dist_eq,sub_zero]
  have hp (x : X) : |a n x*φ n x|≤δ*|φ n x| := by
    by_cases hx : x∈K n
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hn x hx) (abs_nonneg _)
    · have hz : φ n x=0 := by
        by_contra h
        exact hx (hs n h)
      simp [hz]
  have hi := integral_mono_of_nonneg (ae_of_all μ fun x => abs_nonneg _) ((hφ n).abs.const_mul δ)
    (ae_of_all μ hp)
  rw [integral_const_mul] at hi
  calc
    _ ≤ ∫ x,|a n x*φ n x| ∂μ := abs_integral_le_integral_abs
    _ ≤ δ*∫ x,|φ n x| ∂μ := hi
    _ ≤ δ*B := mul_le_mul_of_nonneg_left (hm n) hδ.le
    _ < ε := by
      dsimp [δ]
      have h : 0<2*(B+1) := by positivity
      rw [div_mul_eq_mul_div₀]
      apply (div_lt_iff₀ h).2
      nlinarith

end IGBlueprint.Lib.N59_2
