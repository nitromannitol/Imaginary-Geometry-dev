import IGBlueprint.Lib.N21_1Pair
import IGBlueprint.Radial

set_option autoImplicit false
noncomputable section

open Set Real MeasureTheory
open scoped NNReal ENNReal

/-! # Node 21.1, item (B): the gap equations at the two-sided start

For `a = ⟨w, [(w, l, 0), (w, r, 1)]⟩` (`twoWord w l r`) and a solution `R` of the radial
equations driven by `B`, put `x = W - V₁` and `y = V₀ - W`. Then the gaps of `a` are `y` and
`2π - x`. Before killing (answer 021-strong, section 1, with the names `l, r` interchanged):

* `x t = √q B t + ∫₀ᵗ twoDx (x, y)`, `y t = -√q B t + ∫₀ᵗ twoDy (x, y)`,
  `W t = w + √q B t + ∫₀ᵗ twoDW (x, y)` (`gapX_eq`, `gapY_eq`, `drive_eq`);
* for two solutions driven by the same `B`, the Brownian term cancels in the differences
  (`gapX_sub`, `gapY_sub`, `drive_sub`), which therefore have finite variation, with the
  densities whose signed absolute values `cond_pair` bounds.

`intervalIntegrable_cot_gap` gives the needed integrability of `cot (X/2)` from
`noCollisionTime`. -/

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint

/-! ### Integrability of the cotangent -/

theorem cot_half_turn_sub (θ : ℝ) : cot ((2 * π - θ) / 2) = -cot (θ / 2) := by
  have e : (2 * π - θ) / 2 = π - θ / 2 := by ring
  rw [e, cot_eq_cos_div_sin, cot_eq_cos_div_sin, cos_pi_sub, sin_pi_sub, neg_div]

/-- `|cot (θ/2)| ≤ 2/θ + 2/(2π - θ) + 5` on `(0, 2π)`. -/
theorem abs_cot_half_gap_le {θ : ℝ} (hθ : θ ∈ Ioo 0 (2 * π)) :
    |cot (θ / 2)| ≤ 2 * θ⁻¹ + 2 * (2 * π - θ)⁻¹ + 5 := by
  have h0 := hθ.1; have h1 := hθ.2
  have i1 : 0 ≤ 2 * θ⁻¹ := by positivity
  have h2 : 0 < 2 * π - θ := by linarith
  have i2 : 0 ≤ 2 * (2 * π - θ)⁻¹ := by positivity
  rcases le_total θ π with h | h
  · rw [cot_half_eq]
    have hc := abs_cr_le ⟨h0, h⟩
    have e : 2 / θ = 2 * θ⁻¹ := div_eq_mul_inv _ _
    calc |2 / θ + cr θ| ≤ |2 / θ| + |cr θ| := abs_add_le _ _
      _ ≤ 2 * θ⁻¹ + 5 := by rw [abs_of_nonneg (by positivity), e]; linarith
      _ ≤ _ := by linarith
  · have hθ' : 2 * π - θ ∈ Ioc 0 π := ⟨by linarith, by linarith⟩
    have e1 : θ = 2 * π - (2 * π - θ) := by ring
    have e2 : cot (θ / 2) = -cot ((2 * π - θ) / 2) := by
      conv_lhs => rw [e1]
      rw [cot_half_turn_sub]
    rw [e2, abs_neg, cot_half_eq]
    have hc := abs_cr_le hθ'
    have e : 2 / (2 * π - θ) = 2 * (2 * π - θ)⁻¹ := div_eq_mul_inv _ _
    calc |2 / (2 * π - θ) + cr (2 * π - θ)| ≤ |2 / (2 * π - θ)| + |cr (2 * π - θ)| :=
          abs_add_le _ _
      _ ≤ 2 * (2 * π - θ)⁻¹ + 5 := by
          rw [abs_of_nonneg (by have := hθ'.1; positivity), e]; linarith
      _ ≤ _ := by linarith

theorem measurable_cot_fun : Measurable cot := by
  have : cot = fun x => cos x / sin x := funext fun x => cot_eq_cos_div_sin x
  rw [this]; exact measurable_cos.div measurable_sin

/-- **`cot (X/2)` is integrable before a collision time.** -/
theorem intervalIntegrable_cot_gap {X : Angle} (hX : Continuous X) {t : ℝ≥0}
    (hn : noCollisionTime X t) :
    IntervalIntegrable (fun u : ℝ => cot (X u.toNNReal / 2)) volume 0 t := by
  obtain ⟨hae, hi1, hi2⟩ := hn
  have hg : IntervalIntegrable (fun u : ℝ => 2 * (X u.toNNReal)⁻¹ +
      2 * (2 * π - X u.toNNReal)⁻¹ + 5) volume 0 t :=
    ((hi1.const_mul 2).add (hi2.const_mul 2)).add intervalIntegrable_const
  refine hg.mono_fun ?_ ?_
  · exact (measurable_cot_fun.comp ((hX.comp continuous_real_toNNReal).measurable.div_const 2))
      |>.aestronglyMeasurable
  · rw [uIoc_of_le (NNReal.coe_nonneg t)]
    have hae' := ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hae
    filter_upwards [hae'] with u hu
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    refine (abs_cot_half_gap_le hu).trans (le_abs_self _)

/-! ### The two-sided word -/

/-- The two-sided start: the driver at `w`, a force of weight `l` just above it (cut gap `0`)
and a force of weight `r` just below it (cut gap `2π`). -/
def twoWord (w l r : ℝ) : CircleWord := ⟨w, [(w, l, 0), (w, r, 1)]⟩

variable {w l r q μ : ℝ}

/-- The index of the force above the driver. -/
def i₀ (w l r : ℝ) : (twoWord w l r).Idx := ⟨0, by show 0 < 2; norm_num⟩

/-- The index of the force below the driver. -/
def i₁ (w l r : ℝ) : (twoWord w l r).Idx := ⟨1, by show 1 < 2; norm_num⟩

theorem sum_twoWord (f : (twoWord w l r).Idx → ℝ) :
    ∑ i, f i = f (i₀ w l r) + f (i₁ w l r) := Fin.sum_univ_two f

/-- `x = W - V₁`. -/
def gx (R : Radial) : Angle := fun t => R.W t - R.V 1 t

/-- `y = V₀ - W`. -/
def gy (R : Radial) : Angle := fun t => R.V 0 t - R.W t

theorem gap_i₀ (R : Radial) : R.gap (twoWord w l r) (i₀ w l r) = gy R := by
  funext t
  simp [Radial.gap, gy, CircleWord.offset, CircleWord.turns, twoWord, i₀]

theorem gap_i₁ (R : Radial) : R.gap (twoWord w l r) (i₁ w l r) = fun t => 2 * π - gx R t := by
  funext t
  simp [Radial.gap, gx, CircleWord.offset, CircleWord.turns, twoWord, i₁]
  ring

section Eq

variable {R : Radial} {B : Angle}

theorem cot_gx_eq (R : Radial) (u : ℝ≥0) :
    cot (gx R u / 2) = -cot (R.gap (twoWord w l r) (i₁ w l r) u / 2) := by
  rw [gap_i₁, cot_half_turn_sub, neg_neg]

variable (hs : R.solves q μ (twoWord w l r) B) {t : ℝ≥0} (ht : (t : ℝ≥0∞) ≤ R.life)
include hs ht

theorem int_x : IntervalIntegrable (fun u : ℝ => cot (gx R u.toNNReal / 2)) volume 0 t := by
  have hc : Continuous (R.gap (twoWord w l r) (i₁ w l r)) :=
    ((hs.1.2.1 _).add continuous_const).sub hs.1.1
  have h := (intervalIntegrable_cot_gap hc ((hs.2 t ht).2.2.1 (i₁ w l r)).1).neg
  have e : (fun u : ℝ => cot (gx R u.toNNReal / 2)) =
      fun u => -cot (R.gap (twoWord w l r) (i₁ w l r) u.toNNReal / 2) :=
    funext fun u => cot_gx_eq R u.toNNReal
  rw [e]; exact h

theorem int_y : IntervalIntegrable (fun u : ℝ => cot (gy R u.toNNReal / 2)) volume 0 t := by
  have hc : Continuous (R.gap (twoWord w l r) (i₀ w l r)) :=
    ((hs.1.2.1 _).add continuous_const).sub hs.1.1
  have h := intervalIntegrable_cot_gap hc ((hs.2 t ht).2.2.1 (i₀ w l r)).1
  rwa [gap_i₀] at h

/-- The integral of `cot (x/2)`. -/
def Cx (R : Radial) (t : ℝ≥0) : ℝ := ∫ u in (0 : ℝ)..t, cot (gx R u.toNNReal / 2)

/-- The integral of `cot (y/2)`. -/
def Cy (R : Radial) (t : ℝ≥0) : ℝ := ∫ u in (0 : ℝ)..t, cot (gy R u.toNNReal / 2)

theorem V₁_eq : R.V 1 t = w - Cx R t := by
  have h := ((hs.2 t ht).2.2.1 (i₁ w l r)).2
  have e : cotInt (R.gap (twoWord w l r) (i₁ w l r)) t = -Cx R t := by
    unfold cotInt Cx
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun u _ => (cot_gx_eq R u.toNNReal).symm ▸ by ring
  rw [e] at h
  change R.V 1 t = (twoWord w l r).v (i₁ w l r) + -Cx R t at h
  rw [h]; simp [CircleWord.v, twoWord, i₁]; ring

theorem V₀_eq : R.V 0 t = w + Cy R t := by
  have h := ((hs.2 t ht).2.2.1 (i₀ w l r)).2
  have e : cotInt (R.gap (twoWord w l r) (i₀ w l r)) t = Cy R t := by
    unfold cotInt Cy; rw [gap_i₀]
  rw [e] at h
  change R.V 0 t = (twoWord w l r).v (i₀ w l r) + Cy R t at h
  rw [h]; simp [CircleWord.v, twoWord, i₀]

theorem drive_value_eq :
    R.W t = w + Real.sqrt q * B t + q * μ * t - (l * Cy R t - r * Cx R t) / 2 := by
  have h := (hs.2 t ht).2.2.2
  rw [sum_twoWord] at h
  have e0 : cotInt (R.gap (twoWord w l r) (i₀ w l r)) t = Cy R t := by
    unfold cotInt Cy; rw [gap_i₀]
  have e1 : cotInt (R.gap (twoWord w l r) (i₁ w l r)) t = -Cx R t := by
    unfold cotInt Cx
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun u _ => (cot_gx_eq R u.toNNReal).symm ▸ by ring
  rw [e0, e1] at h
  rw [h]
  simp only [CircleWord.ρ, twoWord, i₀, i₁]
  change w + Real.sqrt q * B t + q * μ * t - (l * Cy R t + r * -Cx R t) / 2 = _
  ring

theorem integral_dx : ∫ u in (0 : ℝ)..t, twoDx q μ l r (gx R u.toNNReal) (gy R u.toNNReal) =
    q * μ * t + (1 + r / 2) * Cx R t - l / 2 * Cy R t := by
  have hx := int_x hs ht; have hy := int_y hs ht
  unfold twoDx Cx Cy
  rw [intervalIntegral.integral_sub (intervalIntegrable_const.add (hx.const_mul _))
    (hy.const_mul _), intervalIntegral.integral_add intervalIntegrable_const (hx.const_mul _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  simp; ring

theorem integral_dy : ∫ u in (0 : ℝ)..t, twoDy q μ l r (gx R u.toNNReal) (gy R u.toNNReal) =
    -(q * μ * t) + (1 + l / 2) * Cy R t - r / 2 * Cx R t := by
  have hx := int_x hs ht; have hy := int_y hs ht
  unfold twoDy Cx Cy
  rw [intervalIntegral.integral_sub (intervalIntegrable_const.add (hy.const_mul _))
    (hx.const_mul _), intervalIntegral.integral_add intervalIntegrable_const (hy.const_mul _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  simp; ring

theorem integral_dW : ∫ u in (0 : ℝ)..t, twoDW q μ l r (gx R u.toNNReal) (gy R u.toNNReal) =
    q * μ * t - l / 2 * Cy R t + r / 2 * Cx R t := by
  have hx := int_x hs ht; have hy := int_y hs ht
  unfold twoDW Cx Cy
  rw [intervalIntegral.integral_add (intervalIntegrable_const.sub (hy.const_mul _))
    (hx.const_mul _), intervalIntegral.integral_sub intervalIntegrable_const (hy.const_mul _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  simp; ring

/-- **The equation of `x = W - V₁`.** -/
theorem gapX_eq : gx R t = Real.sqrt q * B t +
    ∫ u in (0 : ℝ)..t, twoDx q μ l r (gx R u.toNNReal) (gy R u.toNNReal) := by
  rw [integral_dx hs ht]
  change R.W t - R.V 1 t = _
  rw [drive_value_eq hs ht, V₁_eq hs ht]; ring

/-- **The equation of `y = V₀ - W`.** -/
theorem gapY_eq : gy R t = -(Real.sqrt q * B t) +
    ∫ u in (0 : ℝ)..t, twoDy q μ l r (gx R u.toNNReal) (gy R u.toNNReal) := by
  rw [integral_dy hs ht]
  change R.V 0 t - R.W t = _
  rw [drive_value_eq hs ht, V₀_eq hs ht]; ring

/-- **The equation of the driver.** -/
theorem drive_eq : R.W t = w + Real.sqrt q * B t +
    ∫ u in (0 : ℝ)..t, twoDW q μ l r (gx R u.toNNReal) (gy R u.toNNReal) := by
  rw [integral_dW hs ht, drive_value_eq hs ht]; ring

theorem int_dx : IntervalIntegrable (fun u : ℝ => twoDx q μ l r (gx R u.toNNReal) (gy R u.toNNReal))
    volume 0 t := by
  unfold twoDx
  exact (intervalIntegrable_const.add ((int_x hs ht).const_mul _)).sub
    ((int_y hs ht).const_mul _)

theorem int_dy : IntervalIntegrable (fun u : ℝ => twoDy q μ l r (gx R u.toNNReal) (gy R u.toNNReal))
    volume 0 t := by
  unfold twoDy
  exact (intervalIntegrable_const.add ((int_y hs ht).const_mul _)).sub
    ((int_x hs ht).const_mul _)

theorem int_dW : IntervalIntegrable (fun u : ℝ => twoDW q μ l r (gx R u.toNNReal) (gy R u.toNNReal))
    volume 0 t := by
  unfold twoDW
  exact (intervalIntegrable_const.sub ((int_y hs ht).const_mul _)).add
    ((int_x hs ht).const_mul _)

end Eq

/-! ### Two solutions driven by the same Brownian path -/

section Pair

variable {R₁ R₂ : Radial} {B : Angle}
  (hs₁ : R₁.solves q μ (twoWord w l r) B) (hs₂ : R₂.solves q μ (twoWord w l r) B)
  {t : ℝ≥0} (ht₁ : (t : ℝ≥0∞) ≤ R₁.life) (ht₂ : (t : ℝ≥0∞) ≤ R₂.life)
include hs₁ hs₂ ht₁ ht₂

/-- **The Brownian term cancels in `Δx`.** -/
theorem gapX_sub : gx R₁ t - gx R₂ t = ∫ u in (0 : ℝ)..t,
    (twoDx q μ l r (gx R₁ u.toNNReal) (gy R₁ u.toNNReal) -
      twoDx q μ l r (gx R₂ u.toNNReal) (gy R₂ u.toNNReal)) := by
  rw [intervalIntegral.integral_sub (int_dx hs₁ ht₁) (int_dx hs₂ ht₂), gapX_eq hs₁ ht₁,
    gapX_eq hs₂ ht₂]
  ring

/-- **The Brownian term cancels in `Δy`.** -/
theorem gapY_sub : gy R₁ t - gy R₂ t = ∫ u in (0 : ℝ)..t,
    (twoDy q μ l r (gx R₁ u.toNNReal) (gy R₁ u.toNNReal) -
      twoDy q μ l r (gx R₂ u.toNNReal) (gy R₂ u.toNNReal)) := by
  rw [intervalIntegral.integral_sub (int_dy hs₁ ht₁) (int_dy hs₂ ht₂), gapY_eq hs₁ ht₁,
    gapY_eq hs₂ ht₂]
  ring

/-- **The Brownian term cancels in `ΔW`.** -/
theorem drive_sub : R₁.W t - R₂.W t = ∫ u in (0 : ℝ)..t,
    (twoDW q μ l r (gx R₁ u.toNNReal) (gy R₁ u.toNNReal) -
      twoDW q μ l r (gx R₂ u.toNNReal) (gy R₂ u.toNNReal)) := by
  rw [intervalIntegral.integral_sub (int_dW hs₁ ht₁) (int_dW hs₂ ht₂), drive_eq hs₁ ht₁,
    drive_eq hs₂ ht₂]
  ring

end Pair

end IGBlueprint.Lib.N21_1Pair
