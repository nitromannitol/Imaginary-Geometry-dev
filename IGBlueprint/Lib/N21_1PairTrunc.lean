import IGBlueprint.Lib.N21_1PairExtend

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal Real

namespace IGBlueprint.Lib.N21_1Pair

/-- A reciprocal with its argument cut off below a positive width is
globally Lipschitz, with its natural inverse-square constant. -/
theorem lipschitz_trunc_inv {ε : ℝ} (hε : 0 < ε) :
    LipschitzWith (ε⁻¹ ^ 2).toNNReal (fun y : ℝ => (max ε y)⁻¹) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq,Real.dist_eq,Real.coe_toNNReal _ (sq_nonneg _)]
  let u := max ε x
  let v := max ε y
  have hu : 0 < u := hε.trans_le (le_max_left _ _)
  have hv : 0 < v := hε.trans_le (le_max_left _ _)
  have huv : |u-v| ≤ |x-y| := by
    have h := (LipschitzWith.id.const_max ε).dist_le_mul x y
    simpa only [Real.dist_eq,NNReal.coe_one,one_mul,id_eq,u,v] using h
  change |u⁻¹-v⁻¹| ≤ _
  rw [show u⁻¹-v⁻¹ = (v-u)/(u*v) by field_simp [hu.ne',hv.ne'] <;> ring,
    abs_div,abs_of_pos (mul_pos hu hv),abs_sub_comm v u]
  have hprod : ε*ε ≤ u*v := mul_le_mul (le_max_left _ _) (le_max_left _ _) hε.le hu.le
  calc
    _ ≤ |x-y|/(ε*ε) := (div_le_div_of_nonneg_right huv (mul_nonneg hu.le hv.le)).trans
      (div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos hε hε) hprod)
    _ = ε⁻¹^2*|x-y| := by rw [div_eq_mul_inv,mul_inv_rev,pow_two]; ring

/-- The extended cotangent becomes bounded Lipschitz when the reciprocal
is truncated below the lower end of a one-sided window. -/
theorem exists_trunc_extended_cot {R : ℝ → ℝ} (hR : LipschitzWith 51 R)
    (hRb : ∀ h, |R h| ≤ 5) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ → ℝ, LipschitzWith (2*(ε⁻¹^2).toNNReal+51) c ∧
      (∀ y, |c y| ≤ 2/ε+5) ∧ ∀ y ≥ ε, c y = 2/y+R y := by
  let c (y : ℝ) := 2*(max ε y)⁻¹+R y
  have hc : LipschitzWith (2*(ε⁻¹^2).toNNReal+51) c := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq,Real.dist_eq,NNReal.coe_add, NNReal.coe_mul,
      Real.coe_toNNReal _ (sq_nonneg _)]
    have hi := (lipschitz_trunc_inv hε).dist_le_mul x y
    rw [Real.dist_eq,Real.dist_eq,Real.coe_toNNReal _ (sq_nonneg _)] at hi
    have hr := hR.dist_le_mul x y
    simp only [Real.dist_eq] at hr
    change |2*(max ε x)⁻¹+R x-(2*(max ε y)⁻¹+R y)| ≤ _
    rw [show 2*(max ε x)⁻¹+R x-(2*(max ε y)⁻¹+R y) =
      2*((max ε x)⁻¹-(max ε y)⁻¹)+(R x-R y) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_two]
    norm_num at hi hr ⊢
    nlinarith
  refine ⟨c,hc,fun y => ?_,fun y hy => ?_⟩
  · unfold c
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_two,abs_of_nonneg (inv_nonneg.2 (hε.le.trans (le_max_left _ _)))]
    have hi := inv_anti₀ hε (le_max_left ε y)
    rw [div_eq_mul_inv]
    linarith [hRb y]
  · simp [c,max_eq_right hy,div_eq_mul_inv]

end IGBlueprint.Lib.N21_1Pair
