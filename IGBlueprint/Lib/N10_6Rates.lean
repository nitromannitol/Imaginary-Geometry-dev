import IGBlueprint.Lib.N10_6Data

/-!
# Node 10.6: one rate for the three errors
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N10_6

/-- Two polynomial errors are bounded by one, whose constant also dominates `B`. -/
theorem rates106 {A B D c a : ℝ} (hA : 0 < A) (hB : 0 < B) (hD : 0 < D)
    (hc : 0 < c) (ha : 0 < a) :
    ∃ C d : ℝ, 0 < C ∧ 0 < d ∧ B ≤ C ∧ ∀ R : ℝ, 2 ≤ R →
      0 ≤ D*R^(-a) ∧ A*R^(-c) + D*R^(-a) ≤ C*R^(-d) := by
  refine ⟨A + B + D, min c a, by positivity, lt_min hc ha, by linarith, fun R hR => ?_⟩
  have hR0 : (0 : ℝ) < R := by linarith
  have hR1 : (1 : ℝ) ≤ R := by linarith
  have h1 : R ^ (-c) ≤ R ^ (-(min c a)) :=
    Real.rpow_le_rpow_of_exponent_le hR1 (neg_le_neg (min_le_left c a))
  have h2 : R ^ (-a) ≤ R ^ (-(min c a)) :=
    Real.rpow_le_rpow_of_exponent_le hR1 (neg_le_neg (min_le_right c a))
  have h3 : 0 ≤ R ^ (-(min c a)) := Real.rpow_nonneg hR0.le _
  refine ⟨mul_nonneg hD.le (Real.rpow_nonneg hR0.le _), ?_⟩
  calc A * R ^ (-c) + D * R ^ (-a)
      ≤ A * R ^ (-(min c a)) + D * R ^ (-(min c a)) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 hA.le) (mul_le_mul_of_nonneg_left h2 hD.le)
    _ ≤ (A + B + D) * R ^ (-(min c a)) := by nlinarith [mul_nonneg hB.le h3]

end IGBlueprint.Lib.N10_6
