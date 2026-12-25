import Mathlib

/-!
# A1b, part A: the exponents

`q` is the logarithmic distance of two points, cut at `L = log (1/ε)`; `d ∈ {1, 2}` the dimension, `b < 2 d` the variance rate.
The bound of the truncated second moment beats `e^{(d-η) q}` by a power of `ε`.
-/

set_option autoImplicit false

namespace MoT.S03A1B

/-- The exponent of the truncated second moment with the gain `ε/|t-u| = e^{-(L-q)}`. -/
theorem exponent {b d : ℝ} (hb : 0 < b) (hd : 1 ≤ d) (hd2 : d ≤ 2) (hbd : b < 2 * d) :
    ∃ η > 0, η < d ∧ ∃ κ > 0, ∃ c > 0, ∀ L q : ℝ, 0 < L → 0 ≤ q → q ≤ L →
      -(L - q) + b * (q * L / (L + q)) + 2 * κ * b * L ≤ (d - η) * q - c * L := by
  set m := min ((2 * d - b) / 3) (1 / 6) with hm
  have hm0 : 0 < m := lt_min (by linarith) (by norm_num)
  have hm1 : m ≤ 1 / 6 := min_le_right _ _
  have hm2 : m ≤ (2 * d - b) / 3 := min_le_left _ _
  refine ⟨m / 4, by positivity, by linarith, m / (8 * b), by positivity, m / 2, by positivity, fun L q hL hq hqL => ?_⟩
  have hs : 0 < L + q := by linarith
  have e1 : 2 * (m / (8 * b)) * b * L = m / 4 * L := by field_simp; ring
  rw [e1]
  have key : m * L ≤ (L - q) + d * q - b * (q * L / (L + q)) := by
    have e2 : (L - q) + d * q - b * (q * L / (L + q)) =
        ((L - q) * (L - (d - 1) * q) + (2 * d - b) * (q * L)) / (L + q) := by
      field_simp; ring
    rw [e2, le_div_iff₀ hs]
    have h1 : 0 ≤ (L - q) * (L - (d - 1) * q) := by
      refine mul_nonneg (by linarith) ?_
      nlinarith
    rcases le_total (L / 2) q with h | h
    · have h3 : 3 * m * (q * L) ≤ (2 * d - b) * (q * L) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      nlinarith [mul_pos hm0 hL, mul_nonneg hm0.le hL.le, mul_le_mul_of_nonneg_left h (mul_pos hm0 hL).le]
    · have h2 : 0 ≤ (2 * d - b) * (q * L) := mul_nonneg (by linarith) (by positivity)
      have h4 : L / 2 * (L / 2) ≤ (L - q) * (L - (d - 1) * q) :=
        mul_le_mul (by linarith) (by nlinarith) (by linarith) (by linarith)
      have h5 : m * L * (L + q) ≤ 1 / 6 * L * (3 / 2 * L) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hm1 hL.le) (by linarith) hs.le (by positivity)
      nlinarith
  have : m / 4 * q ≤ m / 4 * L := mul_le_mul_of_nonneg_left hqL (by positivity)
  nlinarith

end MoT.S03A1B
