import Mathlib

/-! The one-set Mecke identity for a Poisson count, the first step towards the Mecke formula of the
bead process used in steps (5) and (6) of Lemma 76.5. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Nat

namespace IGBlueprint.N765

/-- `E[N g(N)] = r E[g(N+1)]` for a Poisson variable `N` of parameter `r`. -/
theorem poisson_stein (r : ℝ≥0) (g : ℕ → ℝ≥0∞) :
    ∫⁻ n, n * g n ∂poissonMeasure r = r * ∫⁻ n, g (n+1) ∂poissonMeasure r := by
  rw [lintegral_countable', lintegral_countable', ← ENNReal.tsum_mul_left,
    tsum_eq_zero_add' ENNReal.summable]
  simp only [Nat.cast_zero, zero_mul, zero_add]
  refine tsum_congr fun n => ?_
  have key : ((n+1 : ℕ) : ℝ≥0∞) * poissonMeasure r {n+1} = r * poissonMeasure r {n} := by
    rw [poissonMeasure_singleton, poissonMeasure_singleton,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul r.coe_nonneg]
    congr 1
    rw [Nat.factorial_succ]
    push_cast
    have h1 : ((n ! : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
    have h2 : (n : ℝ)+1 ≠ 0 := by positivity
    field_simp
    ring
  rw [mul_right_comm, key, mul_assoc, mul_comm (poissonMeasure r {n})]

end IGBlueprint.N765
