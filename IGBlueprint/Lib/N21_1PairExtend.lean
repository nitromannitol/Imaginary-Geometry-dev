import IGBlueprint.Lib.N21_1Pair

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Real NNReal

namespace IGBlueprint.Lib.N21_1Pair

/-- Extend the bounded smooth part of the cotangent near zero to a globally
bounded Lipschitz remainder. The cutoff is chosen so that the extended
one-sided cotangent is everywhere at least the reciprocal gap. -/
theorem exists_extended_cot_remainder :
    ∃ R : ℝ → ℝ, LipschitzWith 51 R ∧ (∀ h, |R h| ≤ 5) ∧
      (∀ h ∈ Ioc 0 (1/10 : ℝ), 2/h+R h = Real.cot (h/2)) ∧
      ∀ h > 0, 1/h ≤ 2/h+R h := by
  have hc : LipschitzOnWith 1 cr (Ioc 0 π) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using abs_cr_sub_le hx hy
  obtain ⟨g,hg,he⟩ := hc.extend_real
  let g' (x : ℝ) := max (-5) (min (g x) 5)
  have hg' : LipschitzWith 1 g' := (hg.min_const 5).const_max (-5)
  have hg'b (x : ℝ) : |g' x| ≤ 5 := by
    rw [abs_le]
    exact ⟨le_max_left _ _,max_le (by norm_num) (min_le_right _ _)⟩
  have hg'e (x : ℝ) (hx : x ∈ Ioc 0 π) : g' x = cr x := by
    have hh := abs_le.1 (abs_cr_le hx)
    unfold g'
    rw [← he hx, min_eq_left hh.2,max_eq_right hh.1]
  let χ (x : ℝ) := max 0 (min (2-10*x) 1)
  have hχ : LipschitzWith 10 χ := by
    have ha : LipschitzWith 10 (fun x : ℝ => 2-10*x) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      rw [Real.dist_eq,Real.dist_eq,show 2-10*x-(2-10*y) = -10*(x-y) by ring,abs_mul]
      simp
    exact (ha.min_const 1).const_max 0
  have hχb (x : ℝ) : χ x ∈ Icc 0 1 :=
    ⟨le_max_left _ _,max_le zero_le_one (min_le_right _ _)⟩
  let R (x : ℝ) := χ x*g' x
  have hR : LipschitzWith 51 R := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq,Real.dist_eq]
    have hχ' := hχ.dist_le_mul x y
    have hg'' := hg'.dist_le_mul x y
    simp only [Real.dist_eq,NNReal.coe_one,one_mul] at hχ' hg''
    change |χ x*g' x-χ y*g' y| ≤ (51:ℝ)*|x-y|
    rw [show χ x*g' x-χ y*g' y = χ x*(g' x-g' y)+(χ x-χ y)*g' y by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (hχb x).1]
    have h1 := mul_le_mul (hχb x).2 hg'' (abs_nonneg _) zero_le_one
    have hχ'' : |χ x-χ y| ≤ 10*|x-y| := by simpa using hχ'
    have h3 := mul_le_mul hχ'' (hg'b y) (abs_nonneg _) (by positivity)
    linarith
  have hRb (x : ℝ) : |R x| ≤ 5 := by
    unfold R
    rw [abs_mul,abs_of_nonneg (hχb x).1]
    exact (mul_le_mul (hχb x).2 (hg'b x) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  refine ⟨R,hR,hRb,?_,?_⟩
  · intro h hh
    have heχ : χ h = 1 := by
      unfold χ
      rw [min_eq_right (by linarith [hh.2]),max_eq_right zero_le_one]
    have hg'' := hg'e h ⟨hh.1,by linarith [hh.2,Real.pi_gt_three]⟩
    unfold R
    rw [heχ,one_mul,hg'']
    exact (cot_half_eq h).symm
  · intro h hh
    by_cases hzero : χ h = 0
    · unfold R
      rw [hzero,zero_mul,add_zero]
      exact div_le_div_of_nonneg_right (by norm_num) hh.le
    · have hsmall : h < 1/5 := by
        by_contra hn
        apply hzero
        unfold χ
        have hnon : 2-10*h ≤ 0 := by linarith
        rw [min_eq_left (hnon.trans zero_le_one),max_eq_left hnon]
      have hrec : 5 ≤ 1/h := by
        rw [le_div_iff₀ hh]
        linarith
      have hb := (abs_le.1 (hRb h)).1
      rw [show 2/h = 1/h+1/h by ring]
      linarith

end IGBlueprint.Lib.N21_1Pair
