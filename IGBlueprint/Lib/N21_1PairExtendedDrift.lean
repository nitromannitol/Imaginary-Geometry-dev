import IGBlueprint.Lib.N21_1Pair

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Real NNReal

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.StrongW

variable (q μ l r : ℝ)

/-- The drift density of `x = W - V₁`. -/
def extendedDx (R : ℝ → ℝ) (x y : ℝ) : ℝ := q * μ + (1 + r / 2) * (2/x+R x) - l / 2 * (2/y+R y)

/-- The drift density of `y = V₀ - W`. -/
def extendedDy (R : ℝ → ℝ) (x y : ℝ) : ℝ := -(q * μ) + (1 + l / 2) * (2/y+R y) - r / 2 * (2/x+R x)

/-- The drift density of `W`. -/
def extendedDW (R : ℝ → ℝ) (x y : ℝ) : ℝ := q * μ - l / 2 * (2/y+R y) + r / 2 * (2/x+R x)

/-- The constant of the pair bounds. -/
def extendedK : ℝ := |q * μ| + 51 * (|1 + r / 2| + |1 + l / 2| + |l / 2| + |r / 2|) + 10

theorem extendedK_nonneg : 0 ≤ extendedK q μ l r := by unfold extendedK; positivity

/-- The density of the mean width. -/
def extendedσ (R : ℝ → ℝ) (x₁ x₂ y₁ y₂ : ℝ) : ℝ :=
  (extendedDx q μ l r R x₁ y₁ + extendedDx q μ l r R x₂ y₂) / 2 + (extendedDy q μ l r R x₁ y₁ + extendedDy q μ l r R x₂ y₂) / 2

/-- The drift density of the mean gap `(x₁ + x₂)/2`. -/
def extendedμ (R : ℝ → ℝ) (x₁ x₂ y₁ y₂ : ℝ) : ℝ := (extendedDx q μ l r R x₁ y₁ + extendedDx q μ l r R x₂ y₂) / 2


variable {q μ l r} {R : ℝ → ℝ}

theorem extendedDx_sub (x₁ x₂ y₁ y₂ : ℝ) (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0) (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0) :
    extendedDx q μ l r R x₁ y₁ - extendedDx q μ l r R x₂ y₂ =
      -(2 + r) * (1 / (x₁ * x₂)) * (x₁ - x₂) + l * (1 / (y₁ * y₂)) * (y₁ - y₂) +
      ((1 + r / 2) * (R x₁ - R x₂) - l / 2 * (R y₁ - R y₂)) := by
  unfold extendedDx
  field_simp; ring

theorem extendedDy_sub (x₁ x₂ y₁ y₂ : ℝ) (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0) (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0) :
    extendedDy q μ l r R x₁ y₁ - extendedDy q μ l r R x₂ y₂ =
      -(2 + l) * (1 / (y₁ * y₂)) * (y₁ - y₂) + r * (1 / (x₁ * x₂)) * (x₁ - x₂) +
      ((1 + l / 2) * (R y₁ - R y₂) - r / 2 * (R x₁ - R x₂)) := by
  unfold extendedDy
  field_simp; ring

theorem extendedDW_sub (x₁ x₂ y₁ y₂ : ℝ) (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0) (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0) :
    extendedDW q μ l r R x₁ y₁ - extendedDW q μ l r R x₂ y₂ =
      -r * (1 / (x₁ * x₂)) * (x₁ - x₂) + l * (1 / (y₁ * y₂)) * (y₁ - y₂) +
      (r / 2 * (R x₁ - R x₂) - l / 2 * (R y₁ - R y₂)) := by
  unfold extendedDW
  field_simp; ring

theorem extendedσ_eq (x₁ x₂ y₁ y₂ : ℝ) (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0) (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0) :
    extendedσ q μ l r R x₁ x₂ y₁ y₂ = 2 * ((x₁ + x₂) / 2) * (1 / (x₁ * x₂)) +
      2 * ((y₁ + y₂) / 2) * (1 / (y₁ * y₂)) + (R x₁ + R x₂ + R y₁ + R y₂) / 2 := by
  unfold extendedσ extendedDx extendedDy
  field_simp; ring

theorem extendedμ_eq (x₁ x₂ y₁ y₂ : ℝ) (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0) (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0) :
    extendedμ q μ l r R x₁ x₂ y₁ y₂ = (2 + r) * ((x₁ + x₂) / 2) * (1 / (x₁ * x₂)) -
      l * ((y₁ + y₂) / 2) * (1 / (y₁ * y₂)) +
      (q * μ + ((1 + r / 2) * (R x₁ + R x₂) - l / 2 * (R y₁ + R y₂)) / 2) := by
  unfold extendedμ extendedDx
  field_simp; ring


/-- The comparison generator inequalities for globally extended drifts. -/
theorem cond_extended_pair (w : Wts r l) (hRb : ∀ x, |R x| ≤ 5) (hRlip : LipschitzWith 51 R) : ∃ δ' : ℝ, 0 < δ' ∧
    ∀ x₁ x₂ y₁ y₂ W₁ W₂ : ℝ, 0 < x₁ → 0 < x₂ → 0 < y₁ → 0 < y₂ →
      |x₁ - x₂| + |y₁ - y₂| ≤ δ' * pS x₁ x₂ y₁ y₂ →
      w.Cond (extendedK q μ l r) (pS x₁ x₂ y₁ y₂) (extendedσ q μ l r R x₁ x₂ y₁ y₂) ((x₁ + x₂) / 2)
        (extendedμ q μ l r R x₁ x₂ y₁ y₂) |x₁ - x₂| |y₁ - y₂| |W₁ - W₂|
        (sgnDens (x₁ - x₂) (extendedDx q μ l r R x₁ y₁ - extendedDx q μ l r R x₂ y₂))
        (sgnDens (y₁ - y₂) (extendedDy q μ l r R x₁ y₁ - extendedDy q μ l r R x₂ y₂))
        (sgnDens (W₁ - W₂) (extendedDW q μ l r R x₁ y₁ - extendedDW q μ l r R x₂ y₂))
        (1 / (x₁ * x₂)) (1 / (y₁ * y₂)) := by
  obtain ⟨δ', hδ', hR⟩ := R_close w.hδ
  refine ⟨δ', hδ', fun x₁ x₂ y₁ y₂ W₁ W₂ hx₁ hx₂ hy₁ hy₂ hsep => ?_⟩
  have px₁ := hx₁; have px₂ := hx₂; have py₁ := hy₁; have py₂ := hy₂
  have hK := extendedK_nonneg q μ l r
  set X := (x₁ + x₂) / 2 with hXd
  set Y := (y₁ + y₂) / 2 with hYd
  set S := pS x₁ x₂ y₁ y₂ with hSd
  have hSXY : S = X + Y := rfl
  set h := 1 / (x₁ * x₂) with hhd
  set k := 1 / (y₁ * y₂) with hkd
  have hX : 0 < X := by positivity
  have hY : 0 < Y := by positivity
  have hS : 0 < S := by rw [hSXY]; positivity
  have hh : 0 ≤ h := by positivity
  have hk : 0 ≤ k := by positivity
  have hu0 : 0 ≤ X / S := by positivity
  have hu1 : X / S ≤ 1 := by rw [div_le_one hS, hSXY]; linarith
  set u := X / S with hud
  have hXu : X = u * S := by rw [hud]; field_simp
  have hYu : Y = (1 - u) * S := by rw [hud]; field_simp; rw [hSXY]; ring
  set H := u * h + (1 - u) * k with hHd
  have hHg : 4 / S ^ 2 ≤ H := Wts.H_ge px₁ px₂ py₁ py₂
  have hH : 0 < H := lt_of_lt_of_le (by positivity) hHg
  -- the remainders
  have c1 : |R x₁-R x₂| ≤ 51*|x₁-x₂| := by simpa only [Real.dist_eq,NNReal.coe_ofNat] using hRlip.dist_le_mul x₁ x₂
  have c2 : |R y₁-R y₂| ≤ 51*|y₁-y₂| := by simpa only [Real.dist_eq,NNReal.coe_ofNat] using hRlip.dist_le_mul y₁ y₂
  have b1 := hRb x₁; have b2 := hRb x₂
  have b3 := hRb y₁; have b4 := hRb y₂
  have hLz := abs_nonneg (W₁ - W₂)
  have hLx := abs_nonneg (x₁ - x₂)
  have hLy := abs_nonneg (y₁ - y₂)
  have hrem : ∀ a b : ℝ, 51*(|a| + |b|) ≤ extendedK q μ l r →
      |a * (R x₁ - R x₂) - b * (R y₁ - R y₂)| ≤
        extendedK q μ l r * (|x₁ - x₂| + |y₁ - y₂| + |W₁ - W₂|) := by
    intro a b hab
    calc |a * (R x₁ - R x₂) - b * (R y₁ - R y₂)|
        ≤ |a| * |R x₁ - R x₂| + |b| * |R y₁ - R y₂| := by
          rw [← abs_mul, ← abs_mul]; exact abs_sub _ _
      _ ≤ |a| * (51*|x₁ - x₂|) + |b| * (51*|y₁ - y₂|) :=
          add_le_add (mul_le_mul_of_nonneg_left c1 (abs_nonneg _))
            (mul_le_mul_of_nonneg_left c2 (abs_nonneg _))
      _ ≤ (51*(|a| + |b|)) * (|x₁ - x₂| + |y₁ - y₂| + |W₁ - W₂|) := by
          nlinarith [abs_nonneg a, abs_nonneg b]
      _ ≤ _ := mul_le_mul_of_nonneg_right hab (by positivity)
  have hk1 : 51*(|1 + r / 2| + |l / 2|) ≤ extendedK q μ l r := by
    unfold extendedK; linarith [abs_nonneg (q * μ), abs_nonneg (1 + l / 2), abs_nonneg (r / 2),
      abs_nonneg (1 + r / 2), abs_nonneg (l / 2)]
  have hk2 : 51*(|1 + l / 2| + |r / 2|) ≤ extendedK q μ l r := by
    unfold extendedK; linarith [abs_nonneg (q * μ), abs_nonneg (1 + l / 2), abs_nonneg (r / 2),
      abs_nonneg (1 + r / 2), abs_nonneg (l / 2)]
  have hk3 : 51*(|r / 2| + |l / 2|) ≤ extendedK q μ l r := by
    unfold extendedK; linarith [abs_nonneg (q * μ), abs_nonneg (1 + l / 2), abs_nonneg (r / 2),
      abs_nonneg (1 + r / 2), abs_nonneg (l / 2)]
  refine ⟨hS, ⟨hu0, hu1⟩, hh, hk, hLx, hLy, hLz, hHg, hR x₁ x₂ y₁ y₂ px₁ px₂ py₁ py₂ hsep,
    ?_, ?_, ?_, ?_, ?_⟩
  · -- `|Δx|`
    rw [extendedDx_sub x₁ x₂ y₁ y₂ px₁.ne' px₂.ne' py₁.ne' py₂.ne', ← hhd, ← hkd]
    refine (sd_split _ (-(2 + r) * h) _ _).trans ?_
    have hb : |l * k * (y₁ - y₂)| ≤ |l| * k * |y₁ - y₂| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hk]
    have := hrem (1 + r / 2) (l / 2) hk1
    linarith
  · -- `|Δy|`
    rw [extendedDy_sub x₁ x₂ y₁ y₂ px₁.ne' px₂.ne' py₁.ne' py₂.ne', ← hhd, ← hkd]
    refine (sd_split _ (-(2 + l) * k) _ _).trans ?_
    have hb : |r * h * (x₁ - x₂)| ≤ |r| * h * |x₁ - x₂| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hh]
    have e : |(1 + l / 2) * (R y₁ - R y₂) - r / 2 * (R x₁ - R x₂)| =
        |r / 2 * (R x₁ - R x₂) - (1 + l / 2) * (R y₁ - R y₂)| := abs_sub_comm _ _
    have := hrem (r / 2) (1 + l / 2) (by linarith [hk2])
    linarith
  · -- `|ΔW|`
    rw [extendedDW_sub x₁ x₂ y₁ y₂ px₁.ne' px₂.ne' py₁.ne' py₂.ne', ← hhd, ← hkd, sd_add, sd_add]
    have h1 := sd_le_abs (W₁ - W₂) (-r * h * (x₁ - x₂))
    have h2 := sd_le_abs (W₁ - W₂) (l * k * (y₁ - y₂))
    have h3 := sd_le_abs (W₁ - W₂) (r / 2 * (R x₁ - R x₂) - l / 2 * (R y₁ - R y₂))
    have e1 : |-r * h * (x₁ - x₂)| = |r| * h * |x₁ - x₂| := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hh]
    have e2 : |l * k * (y₁ - y₂)| = |l| * k * |y₁ - y₂| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hk]
    have := hrem (r / 2) (l / 2) (by linarith [hk3])
    linarith
  · -- the width
    rw [extendedσ_eq x₁ x₂ y₁ y₂ px₁.ne' px₂.ne' py₁.ne' py₂.ne', ← hhd, ← hkd]
    have e : 2 * X * h + 2 * Y * k = 2 * S * (u * h + (1 - u) * k) := by
      rw [hXu, hYu]; ring
    rw [← hXd, ← hYd, e, add_sub_cancel_left, abs_div, abs_two]
    have h20 := abs_add4_le b1 b2 b3 b4
    have hq0 := abs_nonneg (q * μ)
    have h5 : 0 ≤ 51 * (|1 + r / 2| + |1 + l / 2| + |l / 2| + |r / 2|) := by positivity
    unfold extendedK
    linarith
  · -- the drift of the mean gap
    rw [extendedσ_eq x₁ x₂ y₁ y₂ px₁.ne' px₂.ne' py₁.ne' py₂.ne',
      extendedμ_eq x₁ x₂ y₁ y₂ px₁.ne' px₂.ne' py₁.ne' py₂.ne', ← hXd, ← hYd, ← hhd, ← hkd]
    set Eμ := q * μ + ((1 + r / 2) * (R x₁ + R x₂) - l / 2 * (R y₁ + R y₂)) / 2 with hEμ
    set Eσ := (R x₁ + R x₂ + R y₁ + R y₂) / 2 with hEσ
    have hmain : ((2 + r) * X * h - l * Y * k + Eμ - u * (2 * X * h + 2 * Y * k + Eσ)) / S -
        H * J r l u (u * h / H) = (Eμ - u * Eσ) / S := by
      unfold J
      rw [hXu, hYu]
      field_simp
      ring
    rw [hmain, abs_div, abs_of_pos hS]
    refine div_le_div_of_nonneg_right ?_ hS.le
    have hx10 : |R x₁ + R x₂| ≤ 10 := by
      rw [abs_le] at b1 b2 ⊢; constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]
    have hy10 : |R y₁ + R y₂| ≤ 10 := by
      rw [abs_le] at b3 b4 ⊢; constructor <;> linarith [b3.1, b3.2, b4.1, b4.2]
    have hc := abs_comb_le (a := 1 + r / 2) (b := l / 2) hx10 hy10
    have hEμb : |Eμ| ≤ |q * μ| + (|1 + r / 2| + |l / 2|) * 10 := by
      rw [hEμ]
      refine (abs_add_le _ _).trans ?_
      rw [abs_div, abs_two]
      have h0 : 0 ≤ (|1 + r / 2| + |l / 2|) * 10 := by positivity
      linarith
    have hEσb : |Eσ| ≤ 10 := by
      rw [hEσ, abs_div, abs_two]
      have := abs_add4_le b1 b2 b3 b4
      linarith
    have hu : |u * Eσ| ≤ 10 := by
      rw [abs_mul, abs_of_nonneg hu0]
      calc u * |Eσ| ≤ 1 * 10 :=
            mul_le_mul hu1 hEσb (abs_nonneg _) zero_le_one
        _ = 10 := one_mul _
    have hs := abs_sub Eμ (u * Eσ)
    have hK' : |q * μ| + (|1 + r / 2| + |l / 2|) * 10 + 10 ≤ extendedK q μ l r := by
      unfold extendedK
      have := abs_nonneg (1 + l / 2); have := abs_nonneg (r / 2)
      have := abs_nonneg (1 + r / 2); have := abs_nonneg (l / 2)
      linarith
    linarith

end IGBlueprint.Lib.N21_1Pair
