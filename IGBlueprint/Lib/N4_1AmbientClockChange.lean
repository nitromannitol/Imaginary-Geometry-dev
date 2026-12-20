import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! Deterministic change of capacity for the actual mixed Green-energy
clock. Arbitrary measurable test coefficients are permitted by monotone
change of variables. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
namespace IGBlueprint.Lib.N4_1

/-- Under the capacity speed (s'=d^2), an old-clock mixed
integral of (d cdot v(s)) becomes the image-clock integral
of (v / d(s^{-1})). -/
theorem ambient_clock_change {a b : ℝ} (hab : a ≤ b)
    {s d r : ℝ → ℝ} (hs : ContinuousOn s (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt s (d x ^ 2) x)
    (hpos : ∀ x ∈ Icc a b, 0 < d x)
    (hInv : ∀ x ∈ Icc a b, r (s x) = x) (v : ℝ → ℝ) :
    (∫ x in a..b, v (s x) * d x) = ∫ u in s a..s b, v u / d (r u) := by
  have h := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (a := a) (b := b)
    (f := s) (f' := fun x => d x^2) (g := fun u => v u / d (r u))
    (by rwa [uIcc_of_le hab])
    (by simpa only [min_eq_left hab,max_eq_right hab] using hd)
    (fun _ _ => sq_nonneg _)
  rw [← h]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le hab] at hx
  simp only [Function.comp_apply,hInv x hx]
  field_simp [(hpos x hx).ne']

end IGBlueprint.Lib.N4_1
