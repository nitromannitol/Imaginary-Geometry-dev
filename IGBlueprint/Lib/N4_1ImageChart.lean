import IGBlueprint.Lib.N4_1ImageEnds
import IGBlueprint.Lib.N4_1WallLimits

/-!
# Node 4.1, the law of the image: the real chart of one path

`RChart` lists the facts about the transition maps of an `ImageChart` that the Itô calculus and
the transport of the marks use: real functions of a real time and a real position, with bounds
that only depend on `K` and the position of the wall. `ImageChart.real` proves them.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_1Image
open IGBlueprint IGBlueprint.Lib.N4_1 IGBlueprint.Lib.N4_1Parts

/-- A moving real chart `g` with driver `w` on the moving interval `[Lo, Up]`; `W` is the image
driver and `s` the image clock. -/
structure RChart (T K M : ℝ) (w W s Lo Up : ℝ → ℝ) (g d h j v : ℝ → ℝ → ℝ) : Prop where
  one : 1 ≤ K
  M0 : 0 ≤ M
  T0 : 0 ≤ T
  TK : T ≤ K
  cw : Continuous w
  cW : Continuous W
  cs : Continuous s
  s0 : s 0 = 0
  ds : ∀ t ∈ Ioo 0 T, HasDerivAt s (d t (w t) ^ 2) t
  cL : Continuous Lo
  cU : Continuous Up
  dL : ∀ t ∈ Ioo 0 T, HasDerivAt Lo (2 / (Lo t - w t)) t
  dU : ∀ t ∈ Ioo 0 T, HasDerivAt Up (2 / (Up t - w t)) t
  gL : ∀ t ∈ Icc 0 T, K⁻¹ ≤ w t - Lo t
  gU : ∀ t ∈ Icc 0 T, K⁻¹ ≤ Up t - w t
  jet : Jet T {p | Lo p.1 < p.2 ∧ p.2 < Up p.1} M g d h j v
  bd : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc (Lo t) (Up t), K⁻¹ ≤ d t x ∧ d t x ≤ K ∧ |h t x| ≤ K ∧ |x| ≤ K
  drv : ∀ t ∈ Icc 0 T, g t (w t) = W (s t)
  slope : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc (Lo t) (Up t), ∀ y ∈ Icc (Lo t) (Up t), x ≤ y →
    K⁻¹ * (y - x) ≤ g t y - g t x ∧ g t y - g t x ≤ K * (y - x)
  voff : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc (Lo t) (Up t), x ≠ w t →
    v t x = 2 * d t (w t) ^ 2 / (g t x - g t (w t)) - 2 * d t x / (x - w t)
  vdiag : ∀ t ∈ Icc 0 T, v t (w t) = -3 * h t (w t)

/-- The velocity of a real chart is bounded in terms of two derivatives. -/
theorem velocity_bound {K lo up w : ℝ} (hK : 1 ≤ K) {g d h : ℝ → ℝ}
    (hw : w ∈ Icc lo up) (hg : ∀ x ∈ Icc lo up, HasDerivAt g (d x) x)
    (hd : ∀ x ∈ Icc lo up, HasDerivAt d (h x) x)
    (hb : ∀ x ∈ Icc lo up, K⁻¹ ≤ d x ∧ d x ≤ K ∧ |h x| ≤ K)
    (hs : ∀ x ∈ Icc lo up, ∀ y ∈ Icc lo up, x ≤ y →
      K⁻¹ * (y - x) ≤ g y - g x ∧ g y - g x ≤ K * (y - x))
    {x : ℝ} (hx : x ∈ Icc lo up) (hne : x ≠ w) :
    |2 * d w ^ 2 / (g x - g w) - 2 * d x / (x - w)| ≤ 6 * K ^ 3 := by
  have hK0 : 0 < K := by linarith
  have hKi : 0 < K⁻¹ := inv_pos.2 hK0
  have habs : ∀ y ∈ Icc lo up, |d y| ≤ K := fun y hy =>
    abs_le.2 ⟨by linarith [(hb y hy).1], (hb y hy).2.1⟩
  have hgabs : ∀ y ∈ Icc lo up, |g y - g w| ≤ K * |y - w| ∧ K⁻¹ * |y - w| ≤ |g y - g w| := by
    intro y hy
    rcases le_total w y with hwy | hwy
    · obtain ⟨h1, h2⟩ := hs w hw y hy hwy
      have : 0 ≤ K⁻¹ * (y - w) := mul_nonneg hKi.le (by linarith)
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith : (0:ℝ) ≤ y - w)]
      exact ⟨h2, h1⟩
    · obtain ⟨h1, h2⟩ := hs y hy w hw hwy
      have : 0 ≤ K⁻¹ * (w - y) := mul_nonneg hKi.le (by linarith)
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith : y - w ≤ 0)]
      exact ⟨by linarith, by linarith⟩
  have hseg : uIcc w x ⊆ Icc lo up := uIcc_subset_Icc hw hx
  have hdb : ∀ y ∈ uIcc w x, |d y - d w| ≤ K * |y - w| := by
    intro y hy
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Icc lo up) (f := d) (f' := h)
      (C := K) (fun z hz => (hd z hz).hasDerivWithinAt) (fun z hz => (hb z hz).2.2)
      (convex_Icc _ _) hw (hseg hy)
    simpa [Real.norm_eq_abs] using this
  -- the numerator vanishes to second order
  set n : ℝ → ℝ := fun y => d w ^ 2 * (y - w) - d y * (g y - g w) with hn
  have hn' : ∀ y ∈ uIcc w x, HasDerivWithinAt n
      (d w ^ 2 - (h y * (g y - g w) + d y * d y)) (uIcc w x) y := by
    intro y hy
    have h1 := ((hasDerivAt_id' y).sub_const w).const_mul (d w ^ 2)
    have h2 := (hd y (hseg hy)).mul ((hg y (hseg hy)).sub_const (g w))
    refine ((h1.sub h2).congr_deriv ?_).hasDerivWithinAt
    ring
  have hnb : ∀ y ∈ uIcc w x, ‖d w ^ 2 - (h y * (g y - g w) + d y * d y)‖ ≤ 3 * K ^ 2 * |x - w| := by
    intro y hy
    have hyx : |y - w| ≤ |x - w| := abs_sub_left_of_mem_uIcc hy
    have e : d w ^ 2 - (h y * (g y - g w) + d y * d y) =
        -((d y - d w) * (d y + d w)) - h y * (g y - g w) := by ring
    rw [Real.norm_eq_abs, e]
    have h1 : |(d y - d w) * (d y + d w)| ≤ K * |x - w| * (2 * K) := by
      rw [abs_mul]
      refine mul_le_mul ((hdb y hy).trans (mul_le_mul_of_nonneg_left hyx hK0.le)) ?_
        (abs_nonneg _) (by positivity)
      calc |d y + d w| ≤ |d y| + |d w| := abs_add_le _ _
        _ ≤ K + K := add_le_add (habs y (hseg hy)) (habs w hw)
        _ = 2 * K := by ring
    have h2 : |h y * (g y - g w)| ≤ K * (K * |x - w|) := by
      rw [abs_mul]
      exact mul_le_mul (hb y (hseg hy)).2.2 (((hgabs y (hseg hy)).1).trans
        (mul_le_mul_of_nonneg_left hyx hK0.le)) (abs_nonneg _) hK0.le
    calc _ ≤ |-((d y - d w) * (d y + d w))| + |h y * (g y - g w)| := abs_sub _ _
      _ ≤ K * |x - w| * (2 * K) + K * (K * |x - w|) := by rw [abs_neg]; exact add_le_add h1 h2
      _ = 3 * K ^ 2 * |x - w| := by ring
  have hnx : |n x| ≤ 3 * K ^ 2 * |x - w| * |x - w| := by
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hn' hnb (convex_uIcc _ _)
      left_mem_uIcc right_mem_uIcc
    have hn0 : n w = 0 := by simp [hn]
    rw [hn0, sub_zero] at this
    simpa [Real.norm_eq_abs] using this
  have hxw : 0 < |x - w| := abs_pos.2 (sub_ne_zero.2 hne)
  have hgx := (hgabs x hx).2
  have hgp : 0 < |g x - g w| := lt_of_lt_of_le (mul_pos hKi hxw) hgx
  have e : 2 * d w ^ 2 / (g x - g w) - 2 * d x / (x - w) =
      2 * n x / ((g x - g w) * (x - w)) := by
    have h1 := abs_pos.1 hxw
    have h2 := abs_pos.1 hgp
    simp only [hn]
    field_simp
  rw [e, abs_div, abs_mul, abs_mul, abs_two, div_le_iff₀ (mul_pos hgp hxw)]
  calc 2 * |n x| ≤ 2 * (3 * K ^ 2 * |x - w| * |x - w|) := by linarith
    _ = 6 * K ^ 3 * ((K⁻¹ * |x - w|) * |x - w|) := by
      field_simp
      ring
    _ ≤ 6 * K ^ 3 * (|g x - g w| * |x - w|) := by gcongr

end IGBlueprint.Lib.N4_1Image
