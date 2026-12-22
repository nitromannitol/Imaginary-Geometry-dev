import IGBlueprint.Lib.N35_2FinPow

/-!
# Node 47.2, no full fusion: the generator inequality

`fc y = 2 / y - cot (y / 2)` is increasing on `(0, 2π)` and at most `y / 4`. For gaps `z ≤ x j ≤ x` with weights whose
sums over the gaps up to a level are at least `-2 + ε` and whose total is at least `q / 2 - 2`, the generator of
`-log x + A exp (β L) x ^ (-β)` is at most a constant, when `exp (β L)` dominates `(x - z) ^ β`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal Real ENNReal

namespace IGBlueprint.Lib.N47_2Fin

open IGBlueprint.Lib.N35_2Fin

/-- The regular part of the cotangent. -/
def fc (y : ℝ) : ℝ := 2 / y - Real.cot (y / 2)

theorem fc_mono {z x : ℝ} (hz : 0 < z) (hzx : z ≤ x) (hx : x < 2 * π) : fc z ≤ fc x := by
  have hsin : ∀ y ∈ Ioo (0 : ℝ) (2 * π), 0 < Real.sin (y / 2) := fun y hy =>
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hy.1]) (by linarith [hy.2])
  have hd : ∀ y ∈ Ioo (0 : ℝ) (2 * π), HasDerivAt fc (-2 / y ^ 2 + 1 / (2 * Real.sin (y / 2) ^ 2)) y := by
    intro y hy
    have h0 : y ≠ 0 := hy.1.ne'
    have h1 := (hsin y hy).ne'
    have e : fc = fun y => 2 * y⁻¹ - Real.cos (y / 2) / Real.sin (y / 2) := by
      funext y; simp only [fc, Real.cot_eq_cos_div_sin, div_eq_mul_inv]
    rw [e]
    have a1 : HasDerivAt (fun y : ℝ => y / 2) (1 / 2) y := (hasDerivAt_id' y).div_const 2
    refine (((hasDerivAt_inv h0).const_mul 2).sub (a1.cos.div a1.sin h1)).congr_deriv ?_
    have h2 := Real.sin_sq_add_cos_sq (y / 2)
    field_simp
    linear_combination (y ^ 2) * h2
  refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 (2 * π)) (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
    (fun y hy => ?_) (fun y hy => ?_) ⟨hz, hzx.trans_lt hx⟩ ⟨hz.trans_le hzx, hx⟩ hzx
  · rw [interior_Ioo] at hy; exact (hd y hy).differentiableAt.differentiableWithinAt
  · rw [interior_Ioo] at hy
    rw [(hd y hy).deriv]
    have h1 := hsin y hy
    have h2 : Real.sin (y / 2) ≤ y / 2 := Real.sin_le (by linarith [hy.1])
    have h3 : 2 / y ^ 2 ≤ 1 / (2 * Real.sin (y / 2) ^ 2) := by
      rw [div_le_div_iff₀ (pow_pos hy.1 2) (by positivity)]
      nlinarith
    rw [neg_div]; linarith

theorem fc_nonneg {y : ℝ} (hy : 0 < y) (hy' : y ≤ π) : 0 ≤ fc y := by
  unfold fc; linarith [cot_le_inv hy hy']

theorem fc_le {y : ℝ} (hy : 0 < y) (hy' : y ≤ π) : fc y ≤ y / 4 := by
  have h1 : 0 < Real.sin (y / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have h2 : Real.sin (y / 2) ≤ y / 2 := Real.sin_le (by linarith)
  have h3 := Real.one_sub_sq_div_two_le_cos (x := y / 2)
  have h0 : 0 ≤ Real.cos (y / 2) := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have h4 : Real.cos (y / 2) / (y / 2) ≤ Real.cos (y / 2) / Real.sin (y / 2) := div_le_div_of_nonneg_left h0 h1 h2
  have h5 : (1 - (y / 2) ^ 2 / 2) / (y / 2) ≤ Real.cos (y / 2) / (y / 2) := div_le_div_of_nonneg_right h3 (by linarith)
  have h6 : (1 - (y / 2) ^ 2 / 2) / (y / 2) = 2 / y - y / 4 := by field_simp; ring
  unfold fc
  rw [Real.cot_eq_cos_div_sin]
  linarith

/-- The difference of two cotangents. -/
theorem cot_diff {z x : ℝ} (hz : 0 < z) (hzx : z ≤ x) (hx : x < 2 * π) :
    Real.cot (x / 2) - Real.cot (z / 2) ≤ -(2 / (x * z)) * (x - z) := by
  have h := fc_mono hz hzx hx
  have hx0 : 0 < x := hz.trans_le hzx
  have e : -(2 / (x * z)) * (x - z) = 2 / x - 2 / z := by field_simp; ring
  rw [e]
  unfold fc at h
  linarith

section Gen

variable {ι : Type*} [Fintype ι] {ρ x : ι → ℝ} {ε X z q : ℝ}

/-- The error constant. -/
def Cg (ρ : ι → ℝ) : ℝ := (1 + ∑ j, |ρ j| / 2) / 4

theorem Cg_nonneg (ρ : ι → ℝ) : 0 ≤ Cg ρ :=
  div_nonneg (add_nonneg zero_le_one (Finset.sum_nonneg fun j _ => by positivity)) (by norm_num)

/-- **The drift is at least the drift of the total weight**, up to the ratio of the extreme gaps. -/
theorem drift_ge (hX : X ∈ Ioc 0 π) (hz : 0 < z) (hzx : ∀ j, x j ∈ Icc z X) (hzX : z ≤ X)
    (hlow : ∀ y : ℝ, -2 + ε ≤ ∑ j, if x j ≤ y then ρ j else 0) :
    2 / X ^ 2 + (∑ j, ρ j) / X ^ 2 - (2 - ε) * (X / z - 1) / X ^ 2 - Cg ρ ≤
      (Real.cot (X / 2) + ∑ j, ρ j / 2 * Real.cot (x j / 2)) / X := by
  have hX0 := hX.1
  have hxj : ∀ j, 0 < x j := fun j => hz.trans_le (hzx j).1
  have hM : 0 ≤ X / z - 1 := by rw [sub_nonneg, one_le_div hz]; exact hzX
  have h1 := layer (θ := -2 + ε) (ρ := ρ) (Δ := fun j => X / x j - 1) hM
    (fun j => ⟨by rw [sub_nonneg, one_le_div (hxj j)]; exact (hzx j).2,
      sub_le_sub_right (div_le_div_of_nonneg_left hX0.le hz (hzx j).1) _⟩) fun u => by
      rcases le_or_gt u 0 with hu | hu
      · refine (hlow X).trans_eq (Finset.sum_congr rfl fun j _ => ?_)
        rw [ite_eq_left (hzx j).2, ite_eq_left]
        refine hu.trans ?_
        rw [sub_nonneg, one_le_div (hxj j)]; exact (hzx j).2
      · refine (hlow (X / (1 + u))).trans_eq (Finset.sum_congr rfl fun j _ => if_congr ?_ rfl rfl)
        rw [le_sub_iff_add_le, le_div_iff₀ (hxj j), le_div_iff₀ (by linarith)]
        constructor <;> intro h <;> linarith
  have h2 : ∀ j, |fc (x j)| ≤ X / 4 := fun j => by
    have hj : x j ≤ π := (hzx j).2.trans hX.2
    rw [abs_of_nonneg (fc_nonneg (hxj j) hj)]
    exact (fc_mono (hxj j) (hzx j).2 (hX.2.trans_lt (by linarith [Real.pi_pos]))).trans (fc_le hX0 hX.2)
  have h3 : ∑ j, ρ j / 2 * fc (x j) ≤ (∑ j, |ρ j| / 2) * (X / 4) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => (le_abs_self _).trans ?_
    rw [abs_mul, abs_div, abs_two]
    exact mul_le_mul_of_nonneg_left (h2 j) (by positivity)
  have h4 := fc_le hX0 hX.2
  have e1 : ∑ j, ρ j / 2 * Real.cot (x j / 2) = ∑ j, ρ j / x j - ∑ j, ρ j / 2 * fc (x j) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold fc; field_simp [(hxj j).ne']; ring
  have e2 : ∑ j, ρ j / x j = (∑ j, ρ j + ∑ j, ρ j * (X / x j - 1)) / X := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := (hxj j).ne'
    field_simp; ring
  have e3 : Real.cot (X / 2) = 2 / X - fc X := by unfold fc; ring
  have h5 : 2 / X + (∑ j, ρ j + (-2 + ε) * (X / z - 1)) / X - (1 + ∑ j, |ρ j| / 2) * (X / 4) ≤
      Real.cot (X / 2) + ∑ j, ρ j / 2 * Real.cot (x j / 2) := by
    rw [e1, e2, e3]
    have := div_le_div_of_nonneg_right (add_le_add_right h1 (∑ j, ρ j)) hX0.le
    linarith
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right h5 hX0.le)
  unfold Cg
  field_simp
  ring

/-- **The generator inequality.** `V` is `exp (β L) X ^ (-β)`. -/
theorem gen_ineq (hε : 0 < ε) (htot : q / 2 - 2 ≤ ∑ j, ρ j) (hX : X ∈ Ioc 0 π) (hz : 0 < z)
    (hzx : ∀ j, x j ∈ Icc z X) (hzX : z ≤ X) (hlow : ∀ y : ℝ, -2 + ε ≤ ∑ j, if x j ≤ y then ρ j else 0)
    (hsm : Cg ρ * X ^ 2 ≤ 1 / 2) {V β A d v : ℝ} (hβ : 0 < β) (hβq : β * q ≤ 1) (hA : 0 ≤ A) (hV0 : 0 ≤ V)
    (hV : (X - z) / X ≤ d * V) (hAd : 2 * d ≤ A * β * min 1 ε) (hd : v = Real.cot (X / 2) + ∑ j, ρ j / 2 * Real.cot (x j / 2)) :
    -(v / X) + q / 2 * (X ^ 2)⁻¹ + A * V * (-β * v / X + q / 2 * (β * (β + 1)) * (X ^ 2)⁻¹ - 2 * β / (X * z)) ≤ Cg ρ := by
  have hX0 := hX.1
  have hX2 : 0 < X ^ 2 := pow_pos hX0 2
  set W := X / z - 1 with hW
  have hW0 : 0 ≤ W := by rw [hW, sub_nonneg, one_le_div hz]; exact hzX
  have h1 := drift_ge hX hz hzx hzX hlow
  rw [← hd, ← hW] at h1
  have h2 : q / 2 * (X ^ 2)⁻¹ ≤ 2 / X ^ 2 + (∑ j, ρ j) / X ^ 2 := by
    rw [← add_div, ← div_eq_mul_inv]; exact div_le_div_of_nonneg_right (by linarith) hX2.le
  have h3 : -(v / X) + q / 2 * (X ^ 2)⁻¹ ≤ (2 - ε) * W / X ^ 2 + Cg ρ := by linarith
  have e1 : 2 * β / (X * z) = 2 * β * (1 + W) / X ^ 2 := by rw [hW]; field_simp; ring
  have h4 : -β * v / X + q / 2 * (β * (β + 1)) * (X ^ 2)⁻¹ - 2 * β / (X * z) ≤ -(β * (1 + ε * W) / X ^ 2) := by
    rw [e1]
    have k1 := mul_le_mul_of_nonneg_left h3 hβ.le
    have k2 : β * (β * q / 2 + Cg ρ * X ^ 2) / X ^ 2 ≤ β * 1 / X ^ 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hβ.le) hX2.le
    have k3 : -β * v / X + q / 2 * (β * (β + 1)) * (X ^ 2)⁻¹ =
        β * (-(v / X) + q / 2 * (X ^ 2)⁻¹) + β * (β * q / 2) / X ^ 2 := by field_simp; ring
    have k4 : β * (β * q / 2 + Cg ρ * X ^ 2) / X ^ 2 = β * (β * q / 2) / X ^ 2 + β * Cg ρ := by field_simp
    have k5 : β * ((2 - ε) * W / X ^ 2 + Cg ρ) + β * 1 / X ^ 2 - β * Cg ρ - 2 * β * (1 + W) / X ^ 2 =
        -(β * (1 + ε * W) / X ^ 2) := by field_simp; ring
    rw [k3]; linarith
  have h5 := mul_le_mul_of_nonneg_left h4 (mul_nonneg hA hV0)
  have hm : min 1 ε * (1 + W) ≤ 1 + ε * W := by
    have a1 := min_le_left 1 ε
    have a2 := mul_le_mul_of_nonneg_right (min_le_right 1 ε) hW0
    linarith
  have h6 : (2 - ε) * W ≤ A * V * (β * (1 + ε * W)) := by
    have b0 : (X - z) / X * (1 + W) = W := by rw [hW]; field_simp; ring
    have b1 : W ≤ d * V * (1 + W) := by
      calc W = (X - z) / X * (1 + W) := b0.symm
        _ ≤ _ := mul_le_mul_of_nonneg_right hV (by linarith)
    have b2 : 2 * d * (V * (1 + W)) ≤ A * β * min 1 ε * (V * (1 + W)) :=
      mul_le_mul_of_nonneg_right hAd (mul_nonneg hV0 (by linarith))
    have b3 : A * V * β * (min 1 ε * (1 + W)) ≤ A * V * β * (1 + ε * W) :=
      mul_le_mul_of_nonneg_left hm (mul_nonneg (mul_nonneg hA hV0) hβ.le)
    have b4 := mul_nonneg hε.le hW0
    nlinarith
  have h7 := div_le_div_of_nonneg_right h6 hX2.le
  have e2 : A * V * -(β * (1 + ε * W) / X ^ 2) = -(A * V * (β * (1 + ε * W)) / X ^ 2) := by ring
  rw [e2] at h5
  linarith

end Gen

end IGBlueprint.Lib.N47_2Fin
