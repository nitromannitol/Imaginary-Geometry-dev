import IGBlueprint.Lib.N4_1AmbientClockBracket

/-! The squared test coefficient has the exact same energy in the
original and image capacities. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1

theorem ambient_clock_energy_read {σ : ℝ≥0} {a d r : ℝ → ℝ}
    (ha : StrictMono a) (ha0 : a 0 = 0)
    (hac : ContinuousOn a (Icc 0 (σ:ℝ)))
    (had : ∀ x ∈ Ioo 0 (σ:ℝ), HasDerivAt a (d x^2) x)
    (hd : ∀ x ∈ Icc 0 (σ:ℝ), 0 < d x)
    (hinv : Function.LeftInverse r a) (hr : Function.RightInverse r a)
    (p : ℝ → ℝ) :
    (∫ x in Ioo 0 (σ:ℝ), (p (a x)*d x)^2) =
      ∫ u in Ioo 0 (a σ), p u^2 := by
  have haσ : 0 ≤ a σ := by rw [← ha0]; exact ha.monotone σ.coe_nonneg
  have h := ambient_clock_change σ.coe_nonneg hac had hd (fun x _ => hinv x)
    (fun u => (p u)^2*d (r u))
  rw [ha0] at h
  have hleft : (∫ x in (0:ℝ)..(σ:ℝ), (p (a x))^2*d (r (a x))*d x) =
      ∫ x in (0:ℝ)..(σ:ℝ), (p (a x)*d x)^2 := by
    apply intervalIntegral.integral_congr
    intro x _
    change p (a x)^2*d (r (a x))*d x = (p (a x)*d x)^2
    rw [hinv]
    ring
  have hright : (∫ u in (0:ℝ)..a σ,p u^2*d (r u)/d (r u)) =
      ∫ u in (0:ℝ)..a σ,p u^2 := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le haσ] at hu
    have hru : r u ∈ Icc 0 (σ:ℝ) := by
      constructor
      · apply ha.le_iff_le.1
        rw [ha0,hr]
        exact hu.1
      · apply ha.le_iff_le.1
        rw [hr]
        exact hu.2
    change p u^2*d (r u)/d (r u) = p u^2
    rw [mul_div_cancel_right₀ _ (hd _ hru).ne']
  rw [hleft,hright,intervalIntegral.integral_of_le σ.coe_nonneg,
    intervalIntegral.integral_of_le haσ,integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo] at h
  exact h

end IGBlueprint.Lib.N4_1
