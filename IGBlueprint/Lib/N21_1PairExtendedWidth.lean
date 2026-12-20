import IGBlueprint.Lib.N21_1PairCross
import IGBlueprint.Lib.N21_1PairExtend

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Real NNReal

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.PathAC

/-- The extended width grows monotonically, with the same quadratic
lower bound as the actual small radial width. -/
theorem extended_width_growth {a b : ℝ} (hab : a ≤ b)
    {R x y d : ℝ → ℝ} (hR : ∀ h > 0, 1/h ≤ 2/h+R h)
    (hwidth : IsPrim (fun t => x t + y t) d)
    (hpos : ∀ᵐ t ∂volume.restrict (Icc a b), 0 < x t ∧ 0 < y t ∧
      d t = (2/x t+R (x t))+(2/y t+R (y t))) :
    (x a+y a)^2+8*(b-a) ≤ (x b+y b)^2 ∧ x a+y a ≤ x b+y b := by
  have hsq := hwidth.mul hwidth
  have hmin : (∫ t in a..b, (8:ℝ)) ≤
      ∫ t in a..b, d t*(x t+y t)+(x t+y t)*d t := by
    apply intervalIntegral.integral_mono_ae_restrict hab intervalIntegrable_const (hsq.int a b)
    filter_upwards [hpos] with t ⟨hx,hy,hd⟩
    have hmul : (x t+y t)*(1/x t+1/y t) = 4+(x t-y t)^2/(x t*y t) := by
      field_simp [hx.ne',hy.ne'] <;> ring
    have hlow : 4 ≤ (x t+y t)*(1/x t+1/y t) := by
      rw [hmul]
      exact le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (mul_nonneg hx.le hy.le))
    have hh := mul_le_mul_of_nonneg_left (add_le_add (hR _ hx) (hR _ hy)) (add_nonneg hx.le hy.le)
    rw [hd]
    nlinarith
  rw [intervalIntegral.integral_const,← hsq.eq a b] at hmin
  simp only [smul_eq_mul] at hmin
  have hi : 0 ≤ ∫ t in a..b, d t := by
    apply intervalIntegral.integral_nonneg_of_ae_restrict hab
    filter_upwards [hpos] with t ⟨hx,hy,hd⟩
    rw [hd]
    have h₁ := hR _ hx
    have h₂ := hR _ hy
    exact add_nonneg ((one_div_nonneg.2 hx.le).trans h₁) ((one_div_nonneg.2 hy.le).trans h₂)
  rw [← hwidth.eq a b] at hi
  constructor <;> nlinarith

/-- For a one-sided extended solution, the cumulative nonnegative
singular drift is controlled by the noise oscillation and by the bounded
regular drift on the same original-clock interval. -/
theorem bessel_crossing_bound {a b p M : ℝ} (hab : a ≤ b) (hp : 0 ≤ p)
    {A X N : ℝ → ℝ} (hA : IsPrim A (fun u => p / X u)) (hA0 : A a = 0)
    (hM : 0 ≤ M) (hN : ∀ u ∈ Icc a b, |N u| ≤ M)
    (hX0 : 0 ≤ X a) (hX : ∀ u ∈ Icc a b, X u = X a + N u + A u)
    (hpos : ∀ᵐ u ∂volume.restrict (Icc a b), 0 < X u) :
    A b ≤ M + Real.sqrt (2*p*(b-a)) := by
  apply primitive_growth_bound (X := X) (f := fun u => p / X u) hab hp hA (by rw [hA0]; exact hM)
  filter_upwards [hpos,ae_restrict_mem measurableSet_Icc] with u hu hui
  have hn := (abs_le.1 (hN u hui)).1
  refine ⟨?_,div_nonneg hp hu.le,?_⟩
  · linarith [hX u hui]
  · rw [div_eq_mul_inv, mul_comm p, ← mul_assoc, mul_inv_cancel₀ hu.ne',one_mul]

/-- The corrected larger gap cannot cross a fixed window in arbitrarily
small clocks when the common driving path has a uniform modulus of
continuity. This is the quantitative displacement bound used in
concatenating one-sided solutions. -/
theorem large_gap_displacement {a b p M C : ℝ} (hab : a ≤ b) (hp : 0 ≤ p)
    {A X N Y E : ℝ → ℝ} (hA : IsPrim A (fun u => p / X u)) (hA0 : A a = 0)
    (hM : 0 ≤ M) (hN : ∀ u ∈ Icc a b, |N u| ≤ M)
    (hX0 : 0 ≤ X a) (hX : ∀ u ∈ Icc a b, X u = X a + N u + A u)
    (hpos : ∀ᵐ u ∂volume.restrict (Icc a b), 0 < X u)
    (hY : Y b-Y a = E b+C*A b) (hE : |E b| ≤ M) :
    |Y b-Y a| ≤ M+|C| *(M+Real.sqrt (2*p*(b-a))) := by
  have ha : 0 ≤ A b := by
    have hi : 0 ≤ ∫ u in a..b, p/X u := by
      apply intervalIntegral.integral_nonneg_of_ae_restrict hab
      filter_upwards [hpos] with u hu
      exact div_nonneg hp hu.le
    rw [← hA.eq a b,hA0,sub_zero] at hi
    exact hi
  rw [hY]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg ha]
  exact add_le_add hE (mul_le_mul_of_nonneg_left
    (bessel_crossing_bound hab hp hA hA0 hM hN hX0 hX hpos) (abs_nonneg _))

end IGBlueprint.Lib.N21_1Pair
