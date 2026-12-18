import IGBlueprint.Lib.N21_1PairCross

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Real NNReal

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.PathAC

/-- Coupled nonnegative reciprocal primitives admit a bound independent
of the initial width. The positive parts of the two cross coefficients
have product strictly below one. -/
theorem coupled_primitive_bound {a b p q c d M : ℝ} (hab : a ≤ b)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hc : 0 ≤ c) (hd : 0 ≤ d) (hcd : c*d < 1) (hM : 0 ≤ M)
    {A D f g X Y : ℝ → ℝ} (hA : IsPrim A f) (hD : IsPrim D g)
    (hA₀ : A a=0) (hD₀ : D a=0)
    (hfg : ∀ᵐ u ∂volume.restrict (Icc a b), 0 ≤ f u ∧ 0 ≤ g u ∧ X u*f u ≤ p ∧ Y u*g u ≤ q)
    (hX : ∀ u ∈ Icc a b, A u-M-c*D u ≤ X u)
    (hY : ∀ u ∈ Icc a b, D u-M-d*A u ≤ Y u) :
    let L := M+Real.sqrt (2*p*(b-a))
    let R := M+Real.sqrt (2*q*(b-a))
    A b ≤ (L+c*R)/(1-c*d) ∧ D b ≤ (R+d*L)/(1-c*d) := by
  have hAm (s t : ℝ) (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) : A s ≤ A t := by
    have hi : 0 ≤ ∫ u in s..t, f u := by
      apply intervalIntegral.integral_nonneg_of_ae_restrict hst
      have hh : ∀ᵐ u ∂volume.restrict (Icc s t), 0 ≤ f u ∧ 0 ≤ g u ∧ X u*f u ≤ p ∧ Y u*g u ≤ q :=
        ae_mono (Measure.restrict_mono (Icc_subset_Icc hs ht) le_rfl) hfg
      exact hh.mono fun u hu => hu.1
    rw [← hA.eq s t] at hi
    linarith
  have hDm (s t : ℝ) (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) : D s ≤ D t := by
    have hi : 0 ≤ ∫ u in s..t, g u := by
      apply intervalIntegral.integral_nonneg_of_ae_restrict hst
      have hh : ∀ᵐ u ∂volume.restrict (Icc s t), 0 ≤ f u ∧ 0 ≤ g u ∧ X u*f u ≤ p ∧ Y u*g u ≤ q :=
        ae_mono (Measure.restrict_mono (Icc_subset_Icc hs ht) le_rfl) hfg
      exact hh.mono fun u hu => hu.2.1
    rw [← hD.eq s t] at hi
    linarith
  have hAb : 0 ≤ A b := by rw [← hA₀]; exact hAm a b le_rfl hab le_rfl
  have hDb : 0 ≤ D b := by rw [← hD₀]; exact hDm a b le_rfl hab le_rfl
  have h1 : A b ≤ M+c*D b+Real.sqrt (2*p*(b-a)) := by
    apply primitive_growth_bound hab hp hA
    · rw [hA₀]; positivity
    · filter_upwards [hfg,ae_restrict_mem measurableSet_Icc] with u hu hum
      have hle := mul_le_mul_of_nonneg_left (hDm u b hum.1 hum.2 le_rfl) hc
      exact ⟨(by linarith [hX u hum]),hu.1,hu.2.2.1⟩
  have h2 : D b ≤ M+d*A b+Real.sqrt (2*q*(b-a)) := by
    apply primitive_growth_bound hab hq hD
    · rw [hD₀]; positivity
    · filter_upwards [hfg,ae_restrict_mem measurableSet_Icc] with u hu hum
      have hle := mul_le_mul_of_nonneg_left (hAm u b hum.1 hum.2 le_rfl) hd
      exact ⟨(by linarith [hY u hum]),hu.2.1,hu.2.2.2⟩
  dsimp only
  constructor
  · apply (le_div_iff₀ (sub_pos.2 hcd)).2
    linarith [mul_le_mul_of_nonneg_left h2 hc]
  · apply (le_div_iff₀ (sub_pos.2 hcd)).2
    linarith [mul_le_mul_of_nonneg_left h1 hd]

/-- In the actual two-gap equations the cross coefficients normalized by
the positive Bessel coefficients always satisfy the strict product bound,
even when one or both continuation weights are negative. -/
theorem radial_cross_product_lt_one {l r : ℝ} (hl : -2 < l) (hr : -2 < r) :
    max (l/(l+2)) 0 * max (r/(r+2)) 0 < 1 := by
  have hl' : l/(l+2) < 1 := (div_lt_iff₀ (by linarith)).2 (by linarith)
  have hr' : r/(r+2) < 1 := (div_lt_iff₀ (by linarith)).2 (by linarith)
  have h1 : max (l/(l+2)) 0 < 1 := max_lt hl' zero_lt_one
  have h2 : max (r/(r+2)) 0 ≤ 1 := (max_lt hr' zero_lt_one).le
  exact (mul_le_mul_of_nonneg_left h2 (le_max_right _ _)).trans_lt (by simpa using h1)

end IGBlueprint.Lib.N21_1Pair
