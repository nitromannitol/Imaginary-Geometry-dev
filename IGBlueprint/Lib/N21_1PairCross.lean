import IGBlueprint.Lib.N21_1PairWidth
import IGBlueprint.Lib.GapContraction

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Real NNReal

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.PathAC IGBlueprint.Lib.StrongW

/-- A cumulative singular drift cannot grow faster than a square-root
increment once its primitive is larger than the driving oscillation bound.
The positive-part primitive argument includes all admissible contact times
and needs only almost-everywhere bounds on the integrand. -/
theorem primitive_growth_bound {a b M C : ℝ} (hab : a ≤ b) (hC : 0 ≤ C)
    {A f X : ℝ → ℝ} (hA : IsPrim A f) (hA₀ : A a ≤ M)
    (h : ∀ᵐ u ∂volume.restrict (Icc a b), A u - M ≤ X u ∧ 0 ≤ f u ∧ X u * f u ≤ C) :
    A b ≤ M + Real.sqrt (2*C*(b-a)) := by
  let D (t : ℝ) := A t-M
  let P (t : ℝ) := (D t+|D t|)/2
  have hD : IsPrim D f := by
    have hd := hA.sub (IsPrim.const M)
    simpa [D] using hd
  have hP : IsPrim P (fun t => (f t + sgnDens (D t) (f t))/2) := by
    have hp := (hD.add hD.abs).const_mul (1/2)
    apply IsPrim.congr hp
    · intro t; dsimp [P]; ring
    · intro t; unfold sgnDens; ring
  have hsq := hP.mul hP
  have hbI : (∫ u in a..b, ((f u+sgnDens (D u) (f u))/2 * P u +
        P u * ((f u+sgnDens (D u) (f u))/2))) ≤ ∫ u in a..b, (2*C) := by
    apply intervalIntegral.integral_mono_ae_restrict hab (hsq.int a b) intervalIntegrable_const
    filter_upwards [h] with u hu
    by_cases hpos : 0 < D u
    · have hsg : sgnDens (D u) (f u) = f u := by
        unfold sgnDens
        rw [abs_of_pos hpos, div_self hpos.ne', one_mul]
      have hpD : P u = D u := by dsimp [P]; rw [abs_of_pos hpos]; ring
      rw [hsg,hpD]
      have hl := (mul_le_mul_of_nonneg_right hu.1 hu.2.1).trans hu.2.2
      dsimp [D] at hl ⊢
      linarith
    · have hp0 : P u = 0 := by dsimp [P]; rw [abs_of_nonpos (le_of_not_gt hpos)]; ring
      rw [hp0]
      simp only [mul_zero, zero_mul, add_zero]
      positivity
  have ha : P a = 0 := by
    dsimp [P,D]
    rw [abs_of_nonpos (sub_nonpos.2 hA₀)]
    ring
  have hsqb : P b ^ 2 ≤ 2*C*(b-a) := by
    rw [← hsq.eq a b, ha, intervalIntegral.integral_const] at hbI
    simpa only [zero_mul, sub_zero, smul_eq_mul, mul_comm (b-a), pow_two] using hbI
  have hp0 (t : ℝ) : 0 ≤ P t := by dsimp [P]; linarith [neg_abs_le (D t)]
  have hDle (t : ℝ) : D t ≤ P t := by dsimp [P]; linarith [le_abs_self (D t)]
  have hPmax : P b ≤ Real.sqrt (2*C*(b-a)) := by
    have hnon : 0 ≤ 2*C*(b-a) := by positivity
    rw [← Real.sq_sqrt hnon] at hsqb
    exact le_of_sq_le_sq hsqb (Real.sqrt_nonneg _)
  dsimp [D] at hDle
  linarith [hDle b]

/-- The previous bound applies directly to the singular cotangent part of a
small radial gap, with sharp dependence on the square-root time interval. -/
theorem cot_primitive_growth_bound {a b M p : ℝ} (hab : a ≤ b) (hp : 0 ≤ p)
    {A f X : ℝ → ℝ} (hA : IsPrim A f) (hA₀ : A a ≤ M)
    (h : ∀ᵐ u ∂volume.restrict (Icc a b),
      A u - M ≤ X u ∧ X u ∈ Ioc 0 (π/2) ∧ f u = p * Real.cot (X u / 2)) :
    A b ≤ M + Real.sqrt (4*p*(b-a)) := by
  have hh : ∀ᵐ u ∂volume.restrict (Icc a b), A u-M ≤ X u ∧ 0 ≤ f u ∧ X u*f u ≤ 2*p := by
    filter_upwards [h] with u hu
    obtain ⟨hA, hx, hf⟩ := hu
    have hc : 0 ≤ Real.cot (X u / 2) := by
      have hu' := one_div_le_cot_half hx.1 hx.2
      exact (one_div_nonneg.2 hx.1.le).trans hu'
    have hu' := GapContraction.cot_le_inv (y := X u/2) (by linarith [hx.1]) (by linarith [hx.2,Real.pi_pos])
    have hxu : X u * Real.cot (X u/2) ≤ 2 := by
      have eq : X u * (1/(X u/2)) = 2 := by field_simp [hx.1.ne'] <;> ring
      exact (mul_le_mul_of_nonneg_left hu' hx.1.le).trans_eq eq
    refine ⟨hA, by rw [hf]; positivity, ?_⟩
    rw [hf, show X u * (p*Real.cot (X u/2)) = p*(X u*Real.cot (X u/2)) by ring]
    exact (mul_le_mul_of_nonneg_left hxu hp).trans_eq (by ring)
  have he := primitive_growth_bound hab (by positivity : 0 ≤ 2*p) hA hA₀ hh
  simpa only [show 2*(2*p) = 4*p by ring] using he

end IGBlueprint.Lib.N21_1Pair
