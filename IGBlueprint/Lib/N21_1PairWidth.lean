import IGBlueprint.Lib.N21_1Pair
import IGBlueprint.Lib.N21_1PairData

set_option autoImplicit false
noncomputable section

open MeasureTheory Set
open scoped Real NNReal

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.PathAC

/-- In the small-gap region the angular cotangent dominates the reciprocal gap. -/
theorem one_div_le_cot_half {x : ℝ} (hx0 : 0 < x) (hx : x ≤ π / 2) :
    1 / x ≤ Real.cot (x / 2) := by
  have hs0 : 0 < Real.sin (x / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hs : Real.sin (x / 2) ≤ x / 2 := Real.sin_le (by positivity)
  have hc : 1 / 2 ≤ Real.cos (x / 2) := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])
  rw [Real.cot_eq_cos_div_sin, div_le_div_iff₀ hx0 hs0, one_mul]
  exact hs.trans (by nlinarith [mul_le_mul_of_nonneg_right hc hx0.le])

/-- The deterministic drift of the squared width is at least eight while both gaps are small. -/
theorem width_density_lower {q μ l r x y : ℝ} (hx0 : 0 < x) (hy0 : 0 < y)
    (hx : x ≤ π / 2) (hy : y ≤ π / 2) :
    8 ≤ 2 * (x + y) * (twoDx q μ l r x y + twoDy q μ l r x y) := by
  have hsum : twoDx q μ l r x y + twoDy q μ l r x y = Real.cot (x / 2) + Real.cot (y / 2) := by
    unfold twoDx twoDy
    ring
  rw [hsum]
  have hmul : (x + y) * (1 / x + 1 / y) = 4 + (x - y) ^ 2 / (x * y) := by
    field_simp [hx0.ne', hy0.ne']
    ring
  have hlo : 4 ≤ (x + y) * (1 / x + 1 / y) := by
    rw [hmul]
    exact le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (mul_nonneg hx0.le hy0.le))
  have hcmp := mul_le_mul_of_nonneg_left
    (add_le_add (one_div_le_cot_half hx0 hx) (one_div_le_cot_half hy0 hy))
    (add_nonneg hx0.le hy0.le)
  linarith [hlo.trans hcmp]

/-- The squared width grows at rate at least eight on any interval on which the
two-gap equations hold and both gaps stay small almost everywhere. -/
theorem width_sq_growth {q μ l r a b : ℝ} {x y d : ℝ → ℝ} (hab : a ≤ b)
    (hwidth : IsPrim (fun t => x t + y t) d)
    (hsmall : ∀ᵐ t ∂volume.restrict (Icc a b),
      x t ∈ Ioc 0 (π / 2) ∧ y t ∈ Ioc 0 (π / 2) ∧
        d t = twoDx q μ l r (x t) (y t) + twoDy q μ l r (x t) (y t)) :
    (x a + y a) ^ 2 + 8 * (b - a) ≤ (x b + y b) ^ 2 := by
  have hsquare := hwidth.mul hwidth
  have hmin : (∫ t in a..b, (8 : ℝ)) ≤
      ∫ t in a..b, d t * (x t + y t) + (x t + y t) * d t := by
    apply intervalIntegral.integral_mono_ae_restrict hab intervalIntegrable_const
      (hsquare.int a b)
    filter_upwards [hsmall] with t ⟨hx, hy, hd⟩
    change 8 ≤ d t * (x t + y t) + (x t + y t) * d t
    rw [hd]
    linarith [width_density_lower (q := q) (μ := μ) (l := l) (r := r) hx.1 hy.1 hx.2 hy.2]
  rw [intervalIntegral.integral_const, ← hsquare.eq a b] at hmin
  simp only [smul_eq_mul] at hmin
  rw [pow_two, pow_two]
  linarith

/-- The width estimate applies to the first solution in the comparison on every interval
where its two gaps stay small. Only the sum is differentiated, so the common noise cancels. -/
theorem PairPaths.first_width_sq_growth {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} {q μ l r : ℝ}
    {M x₁ x₂ y₁ y₂ W₁ W₂ : ℝ≥0 → Ω → ℝ}
    (hp : PairPaths q μ l r P 𝓕 M x₁ x₂ y₁ y₂ W₁ W₂) (ω : Ω) {a b : ℝ≥0} (hab : a ≤ b)
    (hsmall : ∀ t ∈ Icc a b, x₁ t ω ≤ π / 2 ∧ y₁ t ω ≤ π / 2) :
    (x₁ a ω + y₁ a ω) ^ 2 + 8 * ((b : ℝ) - a) ≤ (x₁ b ω + y₁ b ω) ^ 2 := by
  let F (t : ℝ≥0) := x₁ t ω + y₁ t ω
  let g (v : ℝ) := twoDx q μ l r (StrongW.rp x₁ ω v) (StrongW.rp y₁ ω v) +
    twoDy q μ l r (StrongW.rp x₁ ω v) (StrongW.rp y₁ ω v)
  have hdx t ht := (hp.int ω t ht).1
  have hdy t ht := (hp.int ω t ht).2.2.1
  have hg (t : ℝ) (ht : 0 ≤ t) : IntervalIntegrable g volume 0 t := (hdx t ht).add (hdy t ht)
  have hF (t : ℝ≥0) : F t = F 0 + ∫ v in (0 : ℝ)..t, g v := by
    dsimp only [F, g]
    rw [intervalIntegral.integral_add (hdx t t.2) (hdy t t.2), hp.x₁_eq, hp.y₁_eq]
    ring
  have hprim := isPrim_stopPath hg hF b
  have hsmall' : ∀ᵐ t ∂volume.restrict (Icc (a : ℝ) b),
      x₁ (min t.toNNReal b) ω ∈ Ioc 0 (π / 2) ∧
        y₁ (min t.toNNReal b) ω ∈ Ioc 0 (π / 2) ∧
        cutAt b (posDens g) t =
          twoDx q μ l r (x₁ (min t.toNNReal b) ω) (y₁ (min t.toNNReal b) ω) +
          twoDy q μ l r (x₁ (min t.toNNReal b) ω) (y₁ (min t.toNNReal b) ω) := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae (hp.occ ω)] with t ht ho
    have ht0 : 0 < t := a.2.trans_lt ht.1
    have ht' : t.toNNReal ∈ Icc a b := by
      rw [mem_Icc, ← NNReal.coe_le_coe, ← NNReal.coe_le_coe, Real.coe_toNNReal _ ht0.le]
      exact ⟨ht.1.le, ht.2.le⟩
    have hn := hp.nonneg t.toNNReal ω
    have hpos := ho ht0
    rw [min_eq_left ht'.2, cutAt, if_pos ht.2, posDens, if_pos ht0]
    exact ⟨⟨lt_of_le_of_ne hn.1 hpos.1.symm, (hsmall _ ht').1⟩,
      ⟨lt_of_le_of_ne hn.2.2.1 hpos.2.2.1.symm, (hsmall _ ht').2⟩, rfl⟩
  have h := width_sq_growth (q := q) (μ := μ) (l := l) (r := r)
    (show (a : ℝ) ≤ b from hab) hprim hsmall'
  simpa only [Real.toNNReal_coe, min_eq_left hab, min_self] using h

end IGBlueprint.Lib.N21_1Pair
