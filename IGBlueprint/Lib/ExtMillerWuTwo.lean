import IGBlueprint.Lib.ExtMillerWuEst

/-!
# Miller–Wu, boundary dimension: two-point expectations
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open InteractingSLE.MartChar.RealFlow
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtMillerWu

variable {κ ρ : ℝ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {B T V : ℝ≥0 → Ω → ℝ} {δ : ℝ} {N : ℝ≥0} {x y : ℝ} {τ σ : Ω → ℝ≥0}

omit mΩ in
/-- At a capped hitting time below the cap, the level is reached. -/
theorem one_le_of_hit {Y : ℝ≥0 → Ω → ℝ} (hc : ∀ ω, Continuous fun t => Y t ω) {T : ℝ≥0} {ω : Ω}
    (h : Semimart.hitTime Y T ω < T) : 1 ≤ |Y (Semimart.hitTime Y T ω) ω| := by
  have h1 := Semimart.coe_hitTime Y T ω
  have h2 : MathFin.exitTime Y 1 ω ≤ ((Semimart.hitTime Y T ω : ℝ≥0) : WithTop ℝ≥0) := by
    rcases min_choice (MathFin.exitTime Y 1 ω) (T : WithTop ℝ≥0) with h3 | h3
    · rw [h1, h3]
    · rw [h3] at h1
      exact absurd (WithTop.coe_le_coe.1 h1.ge) (not_le.2 h)
  obtain ⟨s, hs, hY⟩ := (MathFin.exitTime_le_iff hc 1 _ ω).1 h2
  rcases hs.2.lt_or_eq with h4 | h4
  · exact absurd (Semimart.abs_lt_of_lt_hitTime hc h4) (not_lt.2 (by exact_mod_cast hY))
  · rw [← h4]; exact_mod_cast hY

/-- The first time the derivative ratio at `y` reaches `Q`, capped by `τ`. -/
def hq (T V : ℝ≥0 → Ω → ℝ) (δ y Q : ℝ) (N : ℝ≥0) (τ : Ω → ℝ≥0) (ω : Ω) : ℝ≥0 :=
  min (Semimart.hitTime (fun t ω => qq (dr T V ω) (rd T ω) δ y t / Q) N ω) (τ ω)

theorem Sys.qq_adapted (h : Sys κ ρ P 𝓕 B T V) (hδ : 0 < δ) (hx : 0 < x) (t : ℝ≥0) :
    Measurable[𝓕 t] fun ω => qq (dr T V ω) (rd T ω) δ x t := by
  have := h.UU_adapted hδ ⟨1, 0, 0, -1, 0, 0, 0⟩ x (x + 1) t
  simpa only [(h.pth _).UU_Q hδ hx (by linarith : x < x + 1) t.coe_nonneg, Real.rpow_one] using this

theorem Sys.qq_cont (h : Sys κ ρ P 𝓕 B T V) (hδ : 0 < δ) (hx : 0 < x) (ω : Ω) :
    Continuous fun t : ℝ≥0 => qq (dr T V ω) (rd T ω) δ x t := by
  have := h.UU_cont hδ ⟨1, 0, 0, -1, 0, 0, 0⟩ x (x + 1) ω
  simpa only [(h.pth _).UU_Q hδ hx (by linarith : x < x + 1) (NNReal.coe_nonneg _),
    Real.rpow_one] using this

theorem Sys.hq_st (h : Sys κ ρ P 𝓕 B T V) (hδ : 0 < δ) (hx : 0 < x)
    (hτ : IsStoppingTime 𝓕 fun ω => (τ ω : WithTop ℝ≥0)) (Q : ℝ) :
    IsStoppingTime 𝓕 fun ω => (hq T V δ x Q N τ ω : WithTop ℝ≥0) := by
  have h1 := Semimart.isStoppingTime_hitTime (𝓕 := 𝓕)
    (Y := fun t ω => qq (dr T V ω) (rd T ω) δ x t / Q)
    (fun t => (h.qq_adapted hδ hx t).div_const Q) (fun ω => (h.qq_cont hδ hx ω).div_const Q) N
  exact h1.min hτ

theorem Sys.hq_le (h : Sys κ ρ P 𝓕 B T V) (hδ : 0 < δ) (hx : 0 < x) {Q : ℝ} (hQ : x⁻¹ ≤ Q)
    (ω : Ω) : qq (dr T V ω) (rd T ω) δ x (hq T V δ x Q N τ ω) ≤ Q := by
  have hQ0 : 0 < Q := (inv_pos.2 hx).trans_le hQ
  set Y : ℝ≥0 → Ω → ℝ := fun t ω => qq (dr T V ω) (rd T ω) δ x t / Q with hY
  have hYc : ∀ ω, Continuous fun t => Y t ω := fun ω => (h.qq_cont hδ hx ω).div_const Q
  have hlt : ∀ t : ℝ≥0, t < hq T V δ x Q N τ ω → Y t ω ≤ 1 := fun t ht =>
    (le_abs_self _).trans (Semimart.abs_lt_of_lt_hitTime hYc (lt_of_lt_of_le ht (min_le_left _ _))).le
  have key : Y (hq T V δ x Q N τ ω) ω ≤ 1 := by
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ hq T V δ x Q N τ ω) with h0 | h0
    · rw [← h0]
      show qq (dr T V ω) (rd T ω) δ x ((0 : ℝ≥0) : ℝ) / Q ≤ 1
      rw [NNReal.coe_zero, qq0, div_le_one hQ0]; exact hQ
    · have hcl : IsClosed {t : ℝ≥0 | Y t ω ≤ 1} := isClosed_le (hYc ω) continuous_const
      have hsub : Iio (hq T V δ x Q N τ ω) ⊆ {t : ℝ≥0 | Y t ω ≤ 1} := fun t ht => hlt t ht
      have hne : (Iio (hq T V δ x Q N τ ω)).Nonempty := ⟨0, h0⟩
      have := hcl.closure_subset_iff.2 hsub
      rw [closure_Iio' hne] at this
      exact this (mem_Iic.2 le_rfl)
  rwa [hY, div_le_one hQ0] at key

theorem Sys.hq_ge (h : Sys κ ρ P 𝓕 B T V) (hδ : 0 < δ) (hx : 0 < x) {Q : ℝ} (hQ0 : 0 < Q)
    (hτN : ∀ ω, τ ω ≤ N) {ω : Ω} (hq' : Q ≤ qq (dr T V ω) (rd T ω) δ x (τ ω)) :
    Q ≤ qq (dr T V ω) (rd T ω) δ x (hq T V δ x Q N τ ω) := by
  set Y : ℝ≥0 → Ω → ℝ := fun t ω => qq (dr T V ω) (rd T ω) δ x t / Q with hY
  have hYc : ∀ ω, Continuous fun t => Y t ω := fun ω => (h.qq_cont hδ hx ω).div_const Q
  rcases le_or_gt (τ ω) (Semimart.hitTime Y N ω) with h1 | h1
  · have : hq T V δ x Q N τ ω = τ ω := min_eq_right h1
    rw [this]; exact hq'
  · have h2 : hq T V δ x Q N τ ω = Semimart.hitTime Y N ω := min_eq_left h1.le
    have h3 := one_le_of_hit hYc (h1.trans_le (hτN ω))
    rw [h2]
    have h4 : 0 ≤ Y (Semimart.hitTime Y N ω) ω := div_nonneg (qq_pos _ _ _ _ hx).le hQ0.le
    rw [abs_of_nonneg h4] at h3
    exact (one_le_div hQ0).1 h3

section det

variable {w T V : ℝ → ℝ} {t s : ℝ}

/-- `g(y) - g(x)` decreases in time. -/
theorem dd_anti (hw : Continuous w) (hδ : 0 < δ) (hxy : x < y) {r : ℝ} (hrs : r ≤ s) :
    dd w δ x y s ≤ dd w δ x y r := by
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) (sub_pos.2 hxy).le
  have hc := cont_inv2 hw hδ x y
  rw [Id, Id, ← intervalIntegral.integral_add_adjacent_intervals (ii_of_cont hc 0 r)
    (ii_of_cont hc r s)]
  refine le_add_of_nonneg_right (intervalIntegral.integral_nonneg hrs fun u _ => ?_)
  exact div_nonneg zero_le_two (mul_pos (fl_pos w hδ _ _) (fl_pos w hδ _ _)).le

/-- **State at the approach of the left point**: at `qq x = 1/(8 r)` the two shell distances are
comparable, and `b/D ≤ 8/ψ`. -/
theorem Reg.at_left (hp : Pth w T V) (hδ : 0 < δ) (hx : 0 < x) (h : Reg w δ x t)
    (hs : s ∈ Icc 0 t) {r : ℝ} (hr : 0 < r) (hq : qq w T δ x s ≤ 1 / (8 * r)) :
    dd w δ x (x + 2 * r) s ≤ 4 * dd w δ x (x + r) s ∧
    (qq w T δ x s = 1 / (8 * r) → fl w δ x s / dd w δ x (x + r) s ≤ 8 * (ps w T δ x s)⁻¹) := by
  have h2 : x < x + 2 * r := by linarith
  have h1 : x < x + r := by linarith
  have hg := h.grow_left hp hδ hx h2 hs (by
    have := mul_le_mul_of_nonneg_left hq (show 0 ≤ 2 * r by positivity)
    have e : 2 * r * (1 / (8 * r)) = 1 / 4 := by field_simp; norm_num
    rw [e] at this
    simpa using this)
  have hD2 := h.dd_le hp.wc hδ h2 hs
  have hD1 := h.le_dd hp.wc hδ h1 hs
  have hgx := gp_pos w δ x s
  have e2 : x + 2 * r - x = 2 * r := by ring
  have e1 : x + r - x = r := by ring
  rw [e2] at hD2
  rw [e1] at hD1
  refine ⟨by nlinarith, fun hq' => ?_⟩
  have hc := cc_pos w T δ s hx
  have hb := fl_pos w hδ x s
  have hDp := dd_pos w δ s h1
  have hcg : cc w T δ x s = 8 * r * gp w δ x s := by
    rw [qq, div_eq_div_iff hc.ne' (by positivity)] at hq'; linarith
  rw [ps, inv_div, div_le_iff₀ hDp, ← mul_div_assoc, div_mul_eq_mul_div, le_div_iff₀ hc]
  have : cc w T δ x s ≤ 8 * dd w δ x (x + r) s := by rw [hcg]; linarith
  nlinarith

/-- **State at the approach of the right point**: at `qq y = 1/(8 (y - x))`, `b/D ≤ 16/ψ_y`. -/
theorem Reg.at_right (hp : Pth w T V) (hδ : 0 < δ) (hx : 0 < x) (hxy : x < y) (h : Reg w δ x t)
    (hs : s ∈ Icc 0 t) (hq : qq w T δ y s = 1 / (8 * (y - x))) :
    fl w δ x s / dd w δ x y s ≤ 16 * (ps w T δ y s)⁻¹ := by
  have hr := sub_pos.2 hxy
  have hy := hx.trans hxy
  have hg := h.grow_right hp hδ hx hxy hs (by
    rw [hq]; apply le_of_eq; field_simp)
  have hD1 := h.le_dd hp.wc hδ hxy hs
  have hgx := gp_pos w δ x s
  have hc := cc_pos w T δ s hy
  have hb := fl_pos w hδ x s
  have hA := fl_pos w hδ y s
  have hbA := h.fl_lt hp.wc hδ hxy hs
  have hDp := dd_pos w δ s hxy
  have hcg : cc w T δ y s = 8 * (y - x) * gp w δ y s := by
    rw [qq, div_eq_div_iff hc.ne' (by positivity)] at hq; linarith
  rw [ps, inv_div, div_le_iff₀ hDp, ← mul_div_assoc, div_mul_eq_mul_div, le_div_iff₀ hc]
  have : cc w T δ y s ≤ 16 * dd w δ x y s := by
    rw [hcg]
    have := mul_le_mul_of_nonneg_left hg (show 0 ≤ 8 * (y - x) by positivity)
    linarith
  calc fl w δ x s * cc w T δ y s ≤ fl w δ y s * (16 * dd w δ x y s) :=
        mul_le_mul hbA.le this hc.le hA.le
    _ = _ := by ring

end det

end IGBlueprint.Lib.ExtMillerWu
