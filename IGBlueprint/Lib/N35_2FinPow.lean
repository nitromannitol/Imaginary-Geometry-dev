import IGBlueprint.Lib.N35_2FinGap

/-!
# Node 35.2: the calculus of the power of the projected gap

Below the collision threshold the power `Y^β` of `Y = S + ½ Σ ρ_j (S - G_j)` is a supermartingale
up to an error read from the distances `D = S - G`:
* `layer`: a weighted sum of heights is bounded below by the sums over the upper level sets;
* `gen_le`: the generator of `Y^β` is at most a constant times `D^β/S²` for small `S`;
* `decay_sq`: `D` decays at rate at least `1/S²`;
* `int_pow_le`: hence `∫ D^β/S² ≤ D₀^β/β`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N35_2Fin

open IGBlueprint IGBlueprint.Lib

/-! ### Layers -/

theorem integral_ite_le {M d : ℝ} (hd : d ∈ Icc 0 M) (c : ℝ) :
    ∫ u in (0 : ℝ)..M, (if u ≤ d then c else 0) = c * d ∧
      IntervalIntegrable (fun u : ℝ => if u ≤ d then c else 0) volume 0 M := by
  have e : (fun u : ℝ => if u ≤ d then c else 0) = (Iic d).indicator fun _ => c := by
    funext u; simp [indicator]
  have hi : IntervalIntegrable (fun u : ℝ => if u ≤ d then c else 0) volume 0 M := by
    rw [e, intervalIntegrable_iff_integrableOn_Ioc_of_le (hd.1.trans hd.2)]
    exact (integrableOn_const (by simp)).indicator measurableSet_Iic
  refine ⟨?_, hi⟩
  rw [e, intervalIntegral.integral_of_le (hd.1.trans hd.2), setIntegral_indicator measurableSet_Iic,
    Ioc_inter_Iic, min_eq_right hd.2, setIntegral_const]
  simp [hd.1, mul_comm]

/-- **Layers.** -/
theorem layer {ι : Type*} [Fintype ι] {ρ Δ : ι → ℝ} {M θ : ℝ} (hM : 0 ≤ M)
    (hΔ : ∀ j, Δ j ∈ Icc 0 M) (h : ∀ u : ℝ, θ ≤ ∑ j, if u ≤ Δ j then ρ j else 0) :
    θ * M ≤ ∑ j, ρ j * Δ j := by
  have h1 := intervalIntegral.integral_mono_on hM (intervalIntegrable_const (c := θ))
    (IntervalIntegrable.sum Finset.univ fun j _ => (integral_ite_le (hΔ j) (ρ j)).2)
    fun u _ => (h u).trans_eq (by simp)
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
  have h2 : ∫ u in (0 : ℝ)..M, (∑ j, fun u : ℝ => if u ≤ Δ j then ρ j else 0) u =
      ∑ j, ρ j * Δ j := by
    simp only [Finset.sum_apply]
    rw [intervalIntegral.integral_finsetSum fun j _ => (integral_ite_le (hΔ j) (ρ j)).2]
    exact Finset.sum_congr rfl fun j _ => (integral_ite_le (hΔ j) (ρ j)).1
  linarith

/-! ### The cotangent near zero -/

theorem cot_le_inv {x : ℝ} (hx : 0 < x) (hx' : x ≤ π) : Real.cot (x / 2) ≤ 2 / x := by
  have h1 : 0 < Real.sin (x / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rcases hx'.lt_or_eq with hlt | rfl
  · have h2 : 0 < Real.cos (x / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have h3 := Real.lt_tan (show 0 < x / 2 by linarith) (by linarith)
    rw [Real.tan_eq_sin_div_cos, lt_div_iff₀ h2] at h3
    rw [Real.cot_eq_cos_div_sin, div_le_div_iff₀ h1 hx]
    linarith
  · rw [Real.cot_eq_cos_div_sin, Real.cos_pi_div_two, zero_div]
    positivity

theorem cot_nonneg {x : ℝ} (hx : 0 < x) (hx' : x ≤ π) : 0 ≤ Real.cot (x / 2) := by
  rw [Real.cot_eq_cos_div_sin]
  exact div_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩)
    (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos]))

/-- The cotangents spread at least like the inverse square. -/
theorem cot_sub_ge {x z : ℝ} (hz : 0 < z) (hzx : z ≤ x) (hx : x ≤ π) :
    (x - z) / x ^ 2 ≤ Real.cot (z / 2) - Real.cot (x / 2) := by
  have hx0 := hz.trans_le hzx
  have s1 : 0 < Real.sin (z / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have s2 : 0 < Real.sin (x / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have e : Real.cot (z / 2) - Real.cot (x / 2) =
      Real.sin ((x - z) / 2) / (Real.sin (z / 2) * Real.sin (x / 2)) := by
    rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, show (x - z) / 2 = x / 2 - z / 2 by ring,
      Real.sin_sub]
    field_simp
  have h1 : (x - z) / π ≤ Real.sin ((x - z) / 2) := by
    have := Real.mul_le_sin (x := (x - z) / 2) (by linarith) (by linarith)
    calc (x - z) / π = 2 / π * ((x - z) / 2) := by ring
      _ ≤ _ := this
  have h2 : Real.sin (z / 2) * Real.sin (x / 2) ≤ x ^ 2 / 4 := by
    have a1 := Real.sin_le (show 0 ≤ z / 2 by linarith)
    have a2 := Real.sin_le (show 0 ≤ x / 2 by linarith)
    nlinarith
  rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
  have h3 : (x - z) / 4 ≤ (x - z) / π :=
    div_le_div_of_nonneg_left (by linarith) Real.pi_pos Real.pi_le_four
  calc (x - z) * (Real.sin (z / 2) * Real.sin (x / 2)) ≤ (x - z) * (x ^ 2 / 4) :=
        mul_le_mul_of_nonneg_left h2 (by linarith)
    _ = (x - z) / 4 * x ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (h3.trans h1) (by positivity)

/-! ### The generator of the power -/

/-- **The generator of `Y^β`** below the collision threshold. -/
theorem gen_le {q μ a₀ R β δ y₀ : ℝ} (hq : 0 < q) (ha₀ : 0 ≤ a₀) (hR : 0 ≤ R) (hβ : β ∈ Ioo 0 1)
    (hδ : 0 < δ) (hy₀ : y₀ ≤ π) (hsm : 2 * a₀ + (1 + R) * (q * |μ|) * y₀ ≤ q * (1 - β) / 2)
    {S Y D : ℝ} (hS : S ∈ Ioc 0 y₀) (hD : D ∈ Icc 0 S) (hY : δ * S ≤ Y) (hYS : |Y - S| ≤ R * D) :
    β * Y ^ (β - 1) * (-(q * μ) + a₀ * Real.cot (S / 2)) +
      Real.sqrt q ^ 2 / 2 * (β * (β - 1) * Y ^ (β - 2)) ≤
      2 * β * δ ^ (β - 2) * R * a₀ * (D ^ β / S ^ 2) := by
  have hS0 := hS.1
  have hY0 : 0 < Y := (mul_pos hδ hS0).trans_le hY
  have hSπ : S ≤ π := hS.2.trans hy₀
  have hc1 := cot_le_inv hS0 hSπ
  have hc0 := cot_nonneg hS0 hSπ
  set c := Real.cot (S / 2)
  have hμ : 0 ≤ q * |μ| := by positivity
  have hμ' : |-(q * μ)| = q * |μ| := by rw [abs_neg, abs_mul, abs_of_pos hq]
  have e1 : Y ^ (β - 1) = Y ^ (β - 2) * Y := by
    rw [← Real.rpow_add_one hY0.ne']; congr 1; ring
  rw [e1, Real.sq_sqrt hq.le]
  -- the bracket
  have hbr : Y * (-(q * μ) + a₀ * c) - q * (1 - β) / 2 ≤ 2 * R * a₀ * D / S := by
    have b1 : S * (a₀ * c) ≤ 2 * a₀ := by
      have : S * c ≤ 2 := by
        calc S * c ≤ S * (2 / S) := mul_le_mul_of_nonneg_left hc1 hS0.le
          _ = 2 := by field_simp
      nlinarith
    have b2 : S * (-(q * μ)) ≤ y₀ * (q * |μ|) := by
      calc S * (-(q * μ)) ≤ S * |-(q * μ)| := mul_le_mul_of_nonneg_left (le_abs_self _) hS0.le
        _ ≤ _ := by rw [hμ']; exact mul_le_mul_of_nonneg_right hS.2 hμ
    have b3 : (Y - S) * (-(q * μ) + a₀ * c) ≤ R * D * (q * |μ| + a₀ * (2 / S)) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      refine mul_le_mul hYS ?_ (abs_nonneg _) (mul_nonneg hR hD.1)
      refine (abs_add_le _ _).trans (add_le_add hμ'.le ?_)
      rw [abs_of_nonneg (mul_nonneg ha₀ hc0)]
      exact mul_le_mul_of_nonneg_left hc1 ha₀
    have b4 : R * D * (q * |μ|) ≤ R * (q * |μ|) * y₀ := by
      have : D ≤ y₀ := hD.2.trans hS.2
      have : R * (q * |μ|) * D ≤ R * (q * |μ|) * y₀ :=
        mul_le_mul_of_nonneg_left this (mul_nonneg hR hμ)
      linarith
    have b5 : 2 * R * a₀ * D / S = R * D * (a₀ * (2 / S)) := by ring
    rw [b5]
    nlinarith
  have hp : 0 < Y ^ (β - 2) := Real.rpow_pos_of_pos hY0 _
  have hE0 : 0 ≤ 2 * R * a₀ * D / S :=
    div_nonneg (mul_nonneg (by positivity) hD.1) hS0.le
  have hYp : Y ^ (β - 2) ≤ δ ^ (β - 2) * S ^ (β - 2) := by
    rw [← Real.mul_rpow hδ.le hS0.le]
    exact Real.rpow_le_rpow_of_nonpos (mul_pos hδ hS0) hY (by linarith [hβ.2])
  have hDS : S ^ (β - 2) * (D / S) ≤ D ^ β / S ^ 2 := by
    rcases hD.1.eq_or_lt with h0 | h0
    · rw [← h0, zero_div, mul_zero, Real.zero_rpow hβ.1.ne', zero_div]
    have e2 : S ^ (β - 2) * (D / S) = S ^ (β - 1) * D / S ^ 2 := by
      rw [show β - 1 = (β - 2) + 1 by ring, Real.rpow_add_one hS0.ne']
      field_simp
    rw [e2]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    calc S ^ (β - 1) * D ≤ D ^ (β - 1) * D := mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_nonpos h0 hD.2 (by linarith [hβ.2])) hD.1
      _ = D ^ β := by rw [← Real.rpow_add_one h0.ne']; congr 1; ring
  calc β * (Y ^ (β - 2) * Y) * (-(q * μ) + a₀ * c) + q / 2 * (β * (β - 1) * Y ^ (β - 2))
      = β * Y ^ (β - 2) * (Y * (-(q * μ) + a₀ * c) - q * (1 - β) / 2) := by ring
    _ ≤ β * Y ^ (β - 2) * (2 * R * a₀ * D / S) :=
        mul_le_mul_of_nonneg_left hbr (mul_pos hβ.1 hp).le
    _ ≤ β * (δ ^ (β - 2) * S ^ (β - 2)) * (2 * R * a₀ * D / S) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hYp hβ.1.le) hE0
    _ = 2 * β * δ ^ (β - 2) * R * a₀ * (S ^ (β - 2) * (D / S)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hDS (by
        have := Real.rpow_pos_of_pos hδ (β - 2)
        have := hβ.1
        positivity)

end IGBlueprint.Lib.N35_2Fin
