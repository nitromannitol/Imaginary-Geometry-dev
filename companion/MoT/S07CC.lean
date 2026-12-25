import MoT.S07CB

/-!
# 7.3, part C: the step of `log ‖fl‖` at a point
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace MoT.S07C.Cell

variable {γ r : ℝ} {W β ζ : ℝ → ℝ} {a b o M δ : ℝ}

/-- The algebra of the step: `d = e - γ q`, `X = x⁻¹`. -/
theorem step_alg (L γ q Δ rI : ℝ) (e X : ℂ) :
    L + γ * q * X.re + (γ ^ 2 * q ^ 2 / 2 + 2 * Δ) * (X ^ 2).re - rI * X.re =
      (L - ((e - ((γ * q : ℝ) : ℂ)) * X).re + ((e - ((γ * q : ℝ) : ℂ)) ^ 2 * X ^ 2).re / 2) +
      ((e - ((rI : ℝ) : ℂ) + ((2 * Δ : ℝ) : ℂ) * X) * X).re -
      ((e ^ 2 - ((2 * γ * q : ℝ) : ℂ) * e) * X ^ 2).re / 2 := by
  have r1 : ((e - ((γ * q : ℝ) : ℂ)) * X).re = (e * X).re - γ * q * X.re := by
    rw [sub_mul, Complex.sub_re, Complex.re_ofReal_mul]
  have r2 : ((e - ((γ * q : ℝ) : ℂ)) ^ 2 * X ^ 2).re = ((e ^ 2 - ((2 * γ * q : ℝ) : ℂ) * e) * X ^ 2).re +
      γ ^ 2 * q ^ 2 * (X ^ 2).re := by
    rw [← Complex.re_ofReal_mul, ← Complex.add_re]
    congr 1; push_cast; ring
  have r3 : ((e - ((rI : ℝ) : ℂ) + ((2 * Δ : ℝ) : ℂ) * X) * X).re =
      (e * X).re - rI * X.re + 2 * Δ * (X ^ 2).re := by
    rw [← Complex.re_ofReal_mul, ← Complex.re_ofReal_mul, ← Complex.sub_re, ← Complex.add_re]
    congr 1; ring
  rw [r1, r2, r3]; ring

/-- The quadratic error. -/
theorem quad (c : Cell γ r W β ζ a b o M) (hδ : 0 < δ) {e : ℂ}
    (he : ‖e‖ ≤ (2 * δ⁻¹ + |r|) * wt ζ a b) :
    ‖e ^ 2 - ((2 * γ * (β b - β a) : ℝ) : ℂ) * e‖ ≤
      ((2 * δ⁻¹ + |r|) ^ 2 * (1 + M) + 2 * |γ| * (2 * δ⁻¹ + |r|) * (1 + M)) * err β ζ a b o := by
  have hκ : 0 < δ⁻¹ := inv_pos.2 hδ
  have hw0 := c.w0
  have a3 := mul_le_mul_of_nonneg_left c.w_sq (sq_nonneg (2 * δ⁻¹ + |r|))
  have a4 := mul_le_mul_of_nonneg_left c.w_q (by positivity : 0 ≤ 2 * |γ| * (2 * δ⁻¹ + |r|))
  generalize hK : 2 * δ⁻¹ + |r| = K at *
  have hK0 : 0 ≤ K := by rw [← hK]; positivity
  have a1 : ‖e ^ 2‖ ≤ K ^ 2 * wt ζ a b ^ 2 := by rw [norm_pow, ← mul_pow]; gcongr
  have a2 : ‖((2 * γ * (β b - β a) : ℝ) : ℂ) * e‖ ≤ 2 * |γ| * K * (wt ζ a b * |β b - β a|) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (zero_lt_two' ℝ)]
    calc 2 * |γ| * |β b - β a| * ‖e‖ ≤ 2 * |γ| * |β b - β a| * (K * wt ζ a b) := by gcongr
      _ = _ := by ring
  calc _ ≤ _ := norm_sub_le _ _
    _ ≤ _ := add_le_add (a1.trans a3) (a2.trans a4)
    _ = _ := by ring

theorem cube_add {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) : (u + v) ^ 3 ≤ 4 * (u ^ 3 + v ^ 3) := by
  nlinarith [mul_nonneg (add_nonneg hu hv) (sq_nonneg (u - v))]

/-- The cubic error. -/
theorem cubic (c : Cell γ r W β ζ a b o M) (hδ : 0 < δ) {d : ℂ}
    (hd : ‖d‖ ≤ |γ| * |β b - β a| + (2 * δ⁻¹ + |r|) * wt ζ a b) :
    ‖d‖ ^ 3 / δ ^ 3 ≤
      (δ⁻¹) ^ 3 * (4 * (|γ| ^ 3 + (2 * δ⁻¹ + |r|) ^ 3 * (M * (1 + M)))) * err β ζ a b o := by
  have hκ : 0 < δ⁻¹ := inv_pos.2 hδ
  have hw0 := c.w0
  have hK0 : 0 ≤ 2 * δ⁻¹ + |r| := by positivity
  have a5 := mul_le_mul_of_nonneg_left c.q3_le (by positivity : 0 ≤ |γ| ^ 3)
  have a6 := mul_le_mul_of_nonneg_left c.w_cu (by positivity : 0 ≤ (2 * δ⁻¹ + |r|) ^ 3)
  generalize 2 * δ⁻¹ + |r| = K at *
  have a2 : ‖d‖ ^ 3 ≤ (|γ| * |β b - β a| + K * wt ζ a b) ^ 3 := by gcongr
  have a4 := cube_add (u := |γ| * |β b - β a|) (v := K * wt ζ a b) (by positivity) (by positivity)
  rw [mul_pow, mul_pow] at a4
  have a7 : ‖d‖ ^ 3 ≤ (4 * (|γ| ^ 3 + K ^ 3 * (M * (1 + M)))) * err β ζ a b o := by linarith
  have a8 := mul_le_mul_of_nonneg_left a7 (by positivity : 0 ≤ (δ⁻¹) ^ 3)
  calc _ = (δ⁻¹) ^ 3 * ‖d‖ ^ 3 := by rw [div_eq_mul_inv, inv_pow]; ring
    _ ≤ _ := a8.trans (le_of_eq (by ring))

theorem abs_three {A B D x y t : ℝ} (hx : |x| ≤ A) (hy : |y| ≤ B) (ht : |t| ≤ D) :
    |x + y - t / 2| ≤ A + B + D := by
  rw [abs_le] at *
  constructor <;> linarith [abs_nonneg t]

/-- **The step of `log ‖fl‖` at a point.** -/
theorem step (c : Cell γ r W β ζ a b o M) (hδ : 0 < δ) (z : ℂ) :
    |Real.log ‖fl W δ b z‖ - Real.log ‖fl W δ a z‖ + γ * (β b - β a) * ((fl W δ a z)⁻¹).re +
        (γ ^ 2 * (β b - β a) ^ 2 / 2 + 2 * (b - a)) * (((fl W δ a z)⁻¹) ^ 2).re -
        r * (∫ x in a..b, ζ x) * ((fl W δ a z)⁻¹).re| ≤ CZ γ r δ M * err β ζ a b o := by
  have hκ : 0 < δ⁻¹ := inv_pos.2 hδ
  have hκ' : ‖(fl W δ a z)⁻¹‖ ≤ δ⁻¹ := fl_inv c.contW hδ a z
  have hsq : ‖((fl W δ a z)⁻¹) ^ 2‖ ≤ (δ⁻¹) ^ 2 := by rw [norm_pow]; gcongr
  have hel := c.ee_le hδ z (s := b) ⟨c.ab, le_rfl⟩
  have hde := d_eq (γ := γ) (β := β) (W := W) (a := a) (b := b) (δ := δ) (z := z)
  have hb : fl W δ b z = fl W δ a z + (ee γ W β δ a b z - ((γ * (β b - β a) : ℝ) : ℂ)) := by
    rw [← hde]; ring
  have hT := log_taylor hδ (fl_im c.contW hδ a z) (hb ▸ fl_im c.contW hδ b z)
  rw [← hb] at hT
  have hT' := hT.trans (c.cubic hδ (hde ▸ c.d_le hδ z))
  have h1 := re_mul_le _ _ (c.ee_end hδ z) hκ'
    (mul_nonneg (mul_nonneg zero_le_two (LL0 (γ := γ) (r := r) hδ)) c.wm0)
  have hM := c.M0
  have h2 := re_mul_le _ _ (c.quad hδ hel) hsq (mul_nonneg (by positivity) c.err0)
  rw [step_alg _ _ _ _ _ (ee γ W β δ a b z)]
  refine (abs_three hT' h1 h2).trans ?_
  have h3 := mul_le_mul_of_nonneg_left c.wm_le
    (mul_nonneg (mul_nonneg zero_le_two (LL0 (γ := γ) (r := r) hδ)) hκ.le)
  rw [CZ]
  linarith

/-- The crude bound of the step. -/
theorem step_lip (c : Cell γ r W β ζ a b o M) (hδ : 0 < δ) (z : ℂ) :
    |Real.log ‖fl W δ b z‖ - Real.log ‖fl W δ a z‖| ≤
      δ⁻¹ * (|γ| + 2 * δ⁻¹ + |r|) * (|β b - β a| + wt ζ a b) := by
  have h := log_lip hδ (fl_im c.contW hδ a z) (d := fl W δ b z - fl W δ a z)
    (by rw [add_sub_cancel]; exact fl_im c.contW hδ b z)
  rw [add_sub_cancel] at h
  have hκ : 0 < δ⁻¹ := inv_pos.2 hδ
  have h1 := c.d_le hδ z
  have h2 : 0 ≤ (2 * δ⁻¹ + |r|) * |β b - β a| := by positivity
  have h3 : 0 ≤ |γ| * wt ζ a b := mul_nonneg (abs_nonneg _) c.w0
  refine h.trans ?_
  rw [div_eq_inv_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) hκ.le

end MoT.S07C.Cell
