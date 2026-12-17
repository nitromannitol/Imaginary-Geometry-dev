import IGBlueprint.Lib.StrongSup

set_option autoImplicit false
noncomputable section

open Set Real

/-! # Node 21.1, item (B): the pair conditions of answer 021-strong, section 1

At the two-sided start `⟨w, [(w, l, 0), (w, r, 1)]⟩` write `x = W - V₁` and `y = V₀ - W`. The
radial equations give, before killing,
`x' = qμ + (1 + r/2) cot (x/2) - (l/2) cot (y/2) + √q B'`,
`y' = -qμ + (1 + l/2) cot (y/2) - (r/2) cot (x/2) - √q B'`,
`W' = qμ - (l/2) cot (y/2) + (r/2) cot (x/2) + √q B'`
(the densities `twoDx`, `twoDy`, `twoDW` below). Near the start, both gaps are in `(0, π]`, and
there
`cot (h/2) = 2/h + cr h` with a bounded, `1`-Lipschitz remainder `cr`.

For two solutions driven by the same Brownian motion, the differences have finite variation, and
`cond_pair` checks the pointwise bounds `Wts.Cond` of the comparison supermartingale
(`PairData`, file `StrongSup`) for the weights `Wts r l`: the mark of the gap `x` has weight `r`,
the names of the answer interchanged. -/

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.StrongW

/-! ### The cotangent remainder -/

/-- The remainder `cot (h/2) - 2/h`. -/
def cr (h : ℝ) : ℝ := cot (h / 2) - 2 / h

theorem cot_half_eq (h : ℝ) : cot (h / 2) = 2 / h + cr h := by unfold cr; ring

theorem hasDerivAt_cr {h : ℝ} (h0 : 0 < h) (hπ : h < 2 * π) :
    HasDerivAt cr (-(1 / (2 * sin (h / 2) ^ 2)) + 2 / h ^ 2) h := by
  have hs : sin (h / 2) ≠ 0 := (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  have hc : HasDerivAt (fun x : ℝ => cos (x / 2)) (-sin (h / 2) * (1 / 2)) h :=
    ((hasDerivAt_id' h).div_const 2).cos
  have hsn : HasDerivAt (fun x : ℝ => sin (x / 2)) (cos (h / 2) * (1 / 2)) h :=
    ((hasDerivAt_id' h).div_const 2).sin
  have hq := hc.div hsn hs
  have hinv : HasDerivAt (fun x : ℝ => 2 / x) (-(2 / h ^ 2)) h := by
    have := (hasDerivAt_inv h0.ne').const_mul 2
    simpa [div_eq_mul_inv] using this
  have hfun : cr = fun x => cos (x / 2) / sin (x / 2) - 2 / x := by
    funext x; unfold cr; rw [cot_eq_cos_div_sin]
  rw [hfun]
  refine (hq.sub hinv).congr_deriv ?_
  have hsc := sin_sq_add_cos_sq (h / 2)
  have hs2 : sin (h / 2) ^ 2 ≠ 0 := pow_ne_zero 2 hs
  field_simp
  linear_combination (-h ^ 2) * hsc

theorem abs_deriv_cr_le {h : ℝ} (h0 : 0 < h) (hπ : h ≤ π) :
    |-(1 / (2 * sin (h / 2) ^ 2)) + 2 / h ^ 2| ≤ 1 := by
  set s := sin (h / 2) with hsd
  have hs1 : h / π ≤ s := by
    have := mul_le_sin (x := h / 2) (by linarith) (by linarith)
    have e : 2 / π * (h / 2) = h / π := by field_simp
    linarith
  have hπ0 := pi_pos
  have hsp : 0 < s := lt_of_lt_of_le (by positivity) hs1
  have hs2 : s ≤ h / 2 := sin_le (by linarith)
  have hs3 : h / 2 - (h / 2) ^ 3 / 6 ≤ s := sin_ge_sub_cube (by linarith)
  have hπ4 : π ≤ 4 := pi_le_four
  -- `4 s² ≤ h²` and `h² - 4 s² ≤ h⁴ / 12`
  have hA : 4 * s ^ 2 ≤ h ^ 2 := by nlinarith
  have hB : h ^ 2 - 4 * s ^ 2 ≤ h ^ 4 / 12 := by nlinarith
  have hC : h ^ 2 ≤ π ^ 2 * s ^ 2 := by
    have : h ≤ π * s := by rw [div_le_iff₀ hπ0] at hs1; linarith
    nlinarith
  have e : -(1 / (2 * s ^ 2)) + 2 / h ^ 2 = (4 * s ^ 2 - h ^ 2) / (2 * s ^ 2 * h ^ 2) := by
    field_simp; ring
  rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * s ^ 2 * h ^ 2),
    div_le_one (by positivity), abs_of_nonpos (by linarith)]
  have h2 : h ^ 4 / 12 ≤ 2 * s ^ 2 * h ^ 2 := by
    have e4 : h ^ 4 = h ^ 2 * h ^ 2 := by ring
    have hπ2 : π ^ 2 ≤ 16 := by nlinarith [pi_pos]
    have hC' : h ^ 2 ≤ 16 * s ^ 2 := le_trans hC (by nlinarith [sq_nonneg s])
    have := mul_le_mul_of_nonneg_right hC' (sq_nonneg h)
    have e5 : 16 * s ^ 2 * h ^ 2 = 16 * (s ^ 2 * h ^ 2) := by ring
    have e6 : 2 * s ^ 2 * h ^ 2 = 2 * (s ^ 2 * h ^ 2) := by ring
    rw [e4, e6]; rw [e5] at this
    have : 0 ≤ s ^ 2 * h ^ 2 := by positivity
    linarith
  linarith

/-- `cr` is `1`-Lipschitz on `(0, π]`. -/
theorem abs_cr_sub_le {a b : ℝ} (ha : a ∈ Ioc 0 π) (hb : b ∈ Ioc 0 π) :
    |cr a - cr b| ≤ |a - b| := by
  have hd : ∀ x ∈ Ioc 0 π, HasDerivWithinAt cr (-(1 / (2 * sin (x / 2) ^ 2)) + 2 / x ^ 2)
      (Ioc 0 π) x := fun x hx =>
    (hasDerivAt_cr hx.1 (by linarith [hx.2, pi_pos])).hasDerivWithinAt
  have := (convex_Ioc (0 : ℝ) π).norm_image_sub_le_of_norm_hasDerivWithin_le hd
    (fun x hx => by rw [Real.norm_eq_abs]; exact abs_deriv_cr_le hx.1 hx.2) hb ha
  simpa [Real.norm_eq_abs] using this

theorem cr_pi : cr π = -(2 / π) := by
  unfold cr; rw [cot_eq_cos_div_sin, cos_pi_div_two]; ring

/-- `cr` is bounded by `5` on `(0, π]`. -/
theorem abs_cr_le {a : ℝ} (ha : a ∈ Ioc 0 π) : |cr a| ≤ 5 := by
  have h1 := abs_cr_sub_le ha ⟨pi_pos, le_rfl⟩
  rw [cr_pi] at h1
  have hπ := pi_pos
  have hπ4 := pi_le_four
  have h2 : |a - π| ≤ π := by
    rw [abs_of_nonpos (by linarith [ha.2])]; linarith [ha.1]
  have h3 : |(2 / π : ℝ)| ≤ 1 := by
    rw [abs_of_pos (by positivity), div_le_one hπ]; linarith [pi_gt_three]
  have := abs_sub_abs_le_abs_sub (cr a) (-(2 / π))
  rw [abs_neg] at this
  linarith

/-! ### The pair densities -/

variable (q μ l r : ℝ)

/-- The drift density of `x = W - V₁`. -/
def twoDx (x y : ℝ) : ℝ := q * μ + (1 + r / 2) * cot (x / 2) - l / 2 * cot (y / 2)

/-- The drift density of `y = V₀ - W`. -/
def twoDy (x y : ℝ) : ℝ := -(q * μ) + (1 + l / 2) * cot (y / 2) - r / 2 * cot (x / 2)

/-- The drift density of `W`. -/
def twoDW (x y : ℝ) : ℝ := q * μ - l / 2 * cot (y / 2) + r / 2 * cot (x / 2)

/-- The constant of the pair bounds. -/
def K₀ : ℝ := |q * μ| + 10 * (|1 + r / 2| + |1 + l / 2| + |l / 2| + |r / 2|) + 10

theorem K₀_nonneg : 0 ≤ K₀ q μ l r := by unfold K₀; positivity

/-- The mean width. -/
def pS (x₁ x₂ y₁ y₂ : ℝ) : ℝ := (x₁ + x₂) / 2 + (y₁ + y₂) / 2

/-- The density of the mean width. -/
def pσ (x₁ x₂ y₁ y₂ : ℝ) : ℝ :=
  (twoDx q μ l r x₁ y₁ + twoDx q μ l r x₂ y₂) / 2 + (twoDy q μ l r x₁ y₁ + twoDy q μ l r x₂ y₂) / 2

/-- The drift density of the mean gap `(x₁ + x₂)/2`. -/
def pμ (x₁ x₂ y₁ y₂ : ℝ) : ℝ := (twoDx q μ l r x₁ y₁ + twoDx q μ l r x₂ y₂) / 2

/-- The density of `|Δx|`, `|Δy|` or `|ΔW|` (the sign of the difference times its density). -/
def sgnDens (Δ dΔ : ℝ) : ℝ := Δ / |Δ| * dΔ

theorem sd_self_mul (Δ c : ℝ) : sgnDens Δ (c * Δ) = c * |Δ| := by
  unfold sgnDens
  rcases eq_or_ne Δ 0 with h | h
  · simp [h]
  · have : |Δ| ≠ 0 := abs_ne_zero.2 h
    field_simp
    rw [sq_abs]

theorem abs_sign_le (Δ : ℝ) : abs (Δ / |Δ|) ≤ 1 := by
  rcases eq_or_ne Δ 0 with h | h
  · simp [h]
  · rw [abs_div, abs_abs, div_self (abs_ne_zero.2 h)]

theorem sd_le_abs (Δ c : ℝ) : sgnDens Δ c ≤ |c| := by
  unfold sgnDens
  calc Δ / |Δ| * c ≤ abs (Δ / |Δ| * c) := le_abs_self _
    _ = abs (Δ / |Δ|) * |c| := abs_mul _ _
    _ ≤ 1 * |c| := mul_le_mul_of_nonneg_right (abs_sign_le Δ) (abs_nonneg c)
    _ = |c| := one_mul _

theorem sd_add (Δ a b : ℝ) : sgnDens Δ (a + b) = sgnDens Δ a + sgnDens Δ b := by
  unfold sgnDens; ring

/-- `sgnDens Δ (a + b + e) ≤ a' + |b| + |e|` when `sgnDens Δ a = a'`. -/
theorem sd_split (Δ c b e : ℝ) : sgnDens Δ (c * Δ + b + e) ≤ c * |Δ| + |b| + |e| := by
  rw [sd_add, sd_add, sd_self_mul]
  linarith [sd_le_abs Δ b, sd_le_abs Δ e]

variable {q μ l r}

section Pointwise

variable {x₁ x₂ y₁ y₂ : ℝ}

theorem dx_sub (x₁ x₂ y₁ y₂ : ℝ) (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0) (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0) :
    twoDx q μ l r x₁ y₁ - twoDx q μ l r x₂ y₂ =
      -(2 + r) * (1 / (x₁ * x₂)) * (x₁ - x₂) + l * (1 / (y₁ * y₂)) * (y₁ - y₂) +
      ((1 + r / 2) * (cr x₁ - cr x₂) - l / 2 * (cr y₁ - cr y₂)) := by
  unfold twoDx; rw [cot_half_eq, cot_half_eq, cot_half_eq, cot_half_eq]
  field_simp; ring

theorem dy_sub (x₁ x₂ y₁ y₂ : ℝ) (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0) (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0) :
    twoDy q μ l r x₁ y₁ - twoDy q μ l r x₂ y₂ =
      -(2 + l) * (1 / (y₁ * y₂)) * (y₁ - y₂) + r * (1 / (x₁ * x₂)) * (x₁ - x₂) +
      ((1 + l / 2) * (cr y₁ - cr y₂) - r / 2 * (cr x₁ - cr x₂)) := by
  unfold twoDy; rw [cot_half_eq, cot_half_eq, cot_half_eq, cot_half_eq]
  field_simp; ring

theorem dW_sub (x₁ x₂ y₁ y₂ : ℝ) (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0) (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0) :
    twoDW q μ l r x₁ y₁ - twoDW q μ l r x₂ y₂ =
      -r * (1 / (x₁ * x₂)) * (x₁ - x₂) + l * (1 / (y₁ * y₂)) * (y₁ - y₂) +
      (r / 2 * (cr x₁ - cr x₂) - l / 2 * (cr y₁ - cr y₂)) := by
  unfold twoDW; rw [cot_half_eq, cot_half_eq, cot_half_eq, cot_half_eq]
  field_simp; ring

theorem pσ_eq (x₁ x₂ y₁ y₂ : ℝ) (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0) (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0) :
    pσ q μ l r x₁ x₂ y₁ y₂ = 2 * ((x₁ + x₂) / 2) * (1 / (x₁ * x₂)) +
      2 * ((y₁ + y₂) / 2) * (1 / (y₁ * y₂)) + (cr x₁ + cr x₂ + cr y₁ + cr y₂) / 2 := by
  unfold pσ twoDx twoDy; rw [cot_half_eq, cot_half_eq, cot_half_eq, cot_half_eq]
  field_simp; ring

theorem pμ_eq (x₁ x₂ y₁ y₂ : ℝ) (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0) (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0) :
    pμ q μ l r x₁ x₂ y₁ y₂ = (2 + r) * ((x₁ + x₂) / 2) * (1 / (x₁ * x₂)) -
      l * ((y₁ + y₂) / 2) * (1 / (y₁ * y₂)) +
      (q * μ + ((1 + r / 2) * (cr x₁ + cr x₂) - l / 2 * (cr y₁ + cr y₂)) / 2) := by
  unfold pμ twoDx; rw [cot_half_eq, cot_half_eq, cot_half_eq, cot_half_eq]
  field_simp; ring

end Pointwise

/-- Four remainders bounded by `5`. -/
theorem abs_add4_le {a b c d : ℝ} (ha : |a| ≤ 5) (hb : |b| ≤ 5) (hc : |c| ≤ 5) (hd : |d| ≤ 5) :
    |a + b + c + d| ≤ 20 := by
  rw [abs_le] at *
  constructor <;> linarith [ha.1, ha.2, hb.1, hb.2, hc.1, hc.2, hd.1, hd.2]

/-- A combination of two pairs of remainders. -/
theorem abs_comb_le {a b A B : ℝ} (hA : |A| ≤ 10) (hB : |B| ≤ 10) :
    |a * A - b * B| ≤ (|a| + |b|) * 10 := by
  have h1 : |a * A| ≤ |a| * 10 := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hA (abs_nonneg a)
  have h2 : |b * B| ≤ |b| * 10 := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hB (abs_nonneg b)
  have := abs_sub (a * A) (b * B)
  linarith

/-- **The pair conditions.** For two solutions at gaps in `(0, π]` that are relatively close,
the bounds `Wts.Cond` of the comparison supermartingale hold, with the constant `K₀ q μ l r`. -/
theorem cond_pair (w : Wts r l) : ∃ δ' : ℝ, 0 < δ' ∧
    ∀ x₁ x₂ y₁ y₂ W₁ W₂ : ℝ, x₁ ∈ Ioc 0 π → x₂ ∈ Ioc 0 π → y₁ ∈ Ioc 0 π → y₂ ∈ Ioc 0 π →
      |x₁ - x₂| + |y₁ - y₂| ≤ δ' * pS x₁ x₂ y₁ y₂ →
      w.Cond (K₀ q μ l r) (pS x₁ x₂ y₁ y₂) (pσ q μ l r x₁ x₂ y₁ y₂) ((x₁ + x₂) / 2)
        (pμ q μ l r x₁ x₂ y₁ y₂) |x₁ - x₂| |y₁ - y₂| |W₁ - W₂|
        (sgnDens (x₁ - x₂) (twoDx q μ l r x₁ y₁ - twoDx q μ l r x₂ y₂))
        (sgnDens (y₁ - y₂) (twoDy q μ l r x₁ y₁ - twoDy q μ l r x₂ y₂))
        (sgnDens (W₁ - W₂) (twoDW q μ l r x₁ y₁ - twoDW q μ l r x₂ y₂))
        (1 / (x₁ * x₂)) (1 / (y₁ * y₂)) := by
  obtain ⟨δ', hδ', hR⟩ := R_close w.hδ
  refine ⟨δ', hδ', fun x₁ x₂ y₁ y₂ W₁ W₂ hx₁ hx₂ hy₁ hy₂ hsep => ?_⟩
  have px₁ := hx₁.1; have px₂ := hx₂.1; have py₁ := hy₁.1; have py₂ := hy₂.1
  have hK := K₀_nonneg q μ l r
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
  have c1 := abs_cr_sub_le hx₁ hx₂
  have c2 := abs_cr_sub_le hy₁ hy₂
  have b1 := abs_cr_le hx₁; have b2 := abs_cr_le hx₂
  have b3 := abs_cr_le hy₁; have b4 := abs_cr_le hy₂
  have hLz := abs_nonneg (W₁ - W₂)
  have hLx := abs_nonneg (x₁ - x₂)
  have hLy := abs_nonneg (y₁ - y₂)
  have hrem : ∀ a b : ℝ, |a| + |b| ≤ K₀ q μ l r →
      |a * (cr x₁ - cr x₂) - b * (cr y₁ - cr y₂)| ≤
        K₀ q μ l r * (|x₁ - x₂| + |y₁ - y₂| + |W₁ - W₂|) := by
    intro a b hab
    calc |a * (cr x₁ - cr x₂) - b * (cr y₁ - cr y₂)|
        ≤ |a| * |cr x₁ - cr x₂| + |b| * |cr y₁ - cr y₂| := by
          rw [← abs_mul, ← abs_mul]; exact abs_sub _ _
      _ ≤ |a| * |x₁ - x₂| + |b| * |y₁ - y₂| :=
          add_le_add (mul_le_mul_of_nonneg_left c1 (abs_nonneg _))
            (mul_le_mul_of_nonneg_left c2 (abs_nonneg _))
      _ ≤ (|a| + |b|) * (|x₁ - x₂| + |y₁ - y₂| + |W₁ - W₂|) := by
          nlinarith [abs_nonneg a, abs_nonneg b]
      _ ≤ _ := mul_le_mul_of_nonneg_right hab (by positivity)
  have hk1 : |1 + r / 2| + |l / 2| ≤ K₀ q μ l r := by
    unfold K₀; linarith [abs_nonneg (q * μ), abs_nonneg (1 + l / 2), abs_nonneg (r / 2),
      abs_nonneg (1 + r / 2), abs_nonneg (l / 2)]
  have hk2 : |1 + l / 2| + |r / 2| ≤ K₀ q μ l r := by
    unfold K₀; linarith [abs_nonneg (q * μ), abs_nonneg (1 + l / 2), abs_nonneg (r / 2),
      abs_nonneg (1 + r / 2), abs_nonneg (l / 2)]
  have hk3 : |r / 2| + |l / 2| ≤ K₀ q μ l r := by
    unfold K₀; linarith [abs_nonneg (q * μ), abs_nonneg (1 + l / 2), abs_nonneg (r / 2),
      abs_nonneg (1 + r / 2), abs_nonneg (l / 2)]
  refine ⟨hS, ⟨hu0, hu1⟩, hh, hk, hLx, hLy, hLz, hHg, hR x₁ x₂ y₁ y₂ px₁ px₂ py₁ py₂ hsep,
    ?_, ?_, ?_, ?_, ?_⟩
  · -- `|Δx|`
    rw [dx_sub x₁ x₂ y₁ y₂ px₁.ne' px₂.ne' py₁.ne' py₂.ne', ← hhd, ← hkd]
    refine (sd_split _ (-(2 + r) * h) _ _).trans ?_
    have hb : |l * k * (y₁ - y₂)| ≤ |l| * k * |y₁ - y₂| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hk]
    have := hrem (1 + r / 2) (l / 2) hk1
    linarith
  · -- `|Δy|`
    rw [dy_sub x₁ x₂ y₁ y₂ px₁.ne' px₂.ne' py₁.ne' py₂.ne', ← hhd, ← hkd]
    refine (sd_split _ (-(2 + l) * k) _ _).trans ?_
    have hb : |r * h * (x₁ - x₂)| ≤ |r| * h * |x₁ - x₂| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hh]
    have e : |(1 + l / 2) * (cr y₁ - cr y₂) - r / 2 * (cr x₁ - cr x₂)| =
        |r / 2 * (cr x₁ - cr x₂) - (1 + l / 2) * (cr y₁ - cr y₂)| := abs_sub_comm _ _
    have := hrem (r / 2) (1 + l / 2) (by linarith [hk2])
    linarith
  · -- `|ΔW|`
    rw [dW_sub x₁ x₂ y₁ y₂ px₁.ne' px₂.ne' py₁.ne' py₂.ne', ← hhd, ← hkd, sd_add, sd_add]
    have h1 := sd_le_abs (W₁ - W₂) (-r * h * (x₁ - x₂))
    have h2 := sd_le_abs (W₁ - W₂) (l * k * (y₁ - y₂))
    have h3 := sd_le_abs (W₁ - W₂) (r / 2 * (cr x₁ - cr x₂) - l / 2 * (cr y₁ - cr y₂))
    have e1 : |-r * h * (x₁ - x₂)| = |r| * h * |x₁ - x₂| := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hh]
    have e2 : |l * k * (y₁ - y₂)| = |l| * k * |y₁ - y₂| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hk]
    have := hrem (r / 2) (l / 2) (by linarith [hk3])
    linarith
  · -- the width
    rw [pσ_eq x₁ x₂ y₁ y₂ px₁.ne' px₂.ne' py₁.ne' py₂.ne', ← hhd, ← hkd]
    have e : 2 * X * h + 2 * Y * k = 2 * S * (u * h + (1 - u) * k) := by
      rw [hXu, hYu]; ring
    rw [← hXd, ← hYd, e, add_sub_cancel_left, abs_div, abs_two]
    have h20 := abs_add4_le b1 b2 b3 b4
    have hq0 := abs_nonneg (q * μ)
    have h5 : 0 ≤ 10 * (|1 + r / 2| + |1 + l / 2| + |l / 2| + |r / 2|) := by positivity
    unfold K₀
    linarith
  · -- the drift of the mean gap
    rw [pσ_eq x₁ x₂ y₁ y₂ px₁.ne' px₂.ne' py₁.ne' py₂.ne',
      pμ_eq x₁ x₂ y₁ y₂ px₁.ne' px₂.ne' py₁.ne' py₂.ne', ← hXd, ← hYd, ← hhd, ← hkd]
    set Eμ := q * μ + ((1 + r / 2) * (cr x₁ + cr x₂) - l / 2 * (cr y₁ + cr y₂)) / 2 with hEμ
    set Eσ := (cr x₁ + cr x₂ + cr y₁ + cr y₂) / 2 with hEσ
    have hmain : ((2 + r) * X * h - l * Y * k + Eμ - u * (2 * X * h + 2 * Y * k + Eσ)) / S -
        H * J r l u (u * h / H) = (Eμ - u * Eσ) / S := by
      unfold J
      rw [hXu, hYu]
      field_simp
      ring
    rw [hmain, abs_div, abs_of_pos hS]
    refine div_le_div_of_nonneg_right ?_ hS.le
    have hx10 : |cr x₁ + cr x₂| ≤ 10 := by
      rw [abs_le] at b1 b2 ⊢; constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]
    have hy10 : |cr y₁ + cr y₂| ≤ 10 := by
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
    have hK' : |q * μ| + (|1 + r / 2| + |l / 2|) * 10 + 10 ≤ K₀ q μ l r := by
      unfold K₀
      have := abs_nonneg (1 + l / 2); have := abs_nonneg (r / 2)
      have := abs_nonneg (1 + r / 2); have := abs_nonneg (l / 2)
      linarith
    linarith

end IGBlueprint.Lib.N21_1Pair
